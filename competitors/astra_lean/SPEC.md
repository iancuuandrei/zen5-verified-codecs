# AS64 • a six-plane LZ block format for Zen 5

AS64 stores one control byte and one low distance byte per match. A set of
64 controls fits in a ZMM register. An independent stream supplies the high
bytes only for distances beyond 256. Two separate streams extend literal
and match lengths. The sixth stream holds all literal bytes in output order.

The goal is high single-threaded decode throughput on workloads with local
repetition, interspersed literal runs and occasional long matches. The Lean
implementation defines the wire semantics and provides an executable oracle.
Throughput against misa77 and zstd remains to be measured with native decoders.

## 1. Frame grammar

All integers are unsigned. Words are 16-bit little-endian. Sizes and byte
positions below count bytes, starting at zero. No alignment, implicit padding,
external dictionary or checksum is present. A decoder consumes exactly one frame.

| Offset | Width | Value |
|---|---:|---|
| 0 | 4 | ASCII `AS64` = `41 53 36 34` hex |
| 4 | variable | Zero or more data blocks |
| after blocks | 4 | `00 00 00 00` and immediate EOF |

Each block begins with the following fields.

| Offset | Width | Value |
|---|---:|---|
| 0 | 2 | N, bytes the block must produce, 1 through 65,535 |
| 2 | 2 | P, bytes stored after this header, 1 through N |
| 4 | P | Raw bytes if P = N, compressed payload if P < N |

An empty frame is exactly `41 53 36 34 00 00 00 00`. N = 0 is legal only
in the end marker. A truncated header or payload, missing marker, nonzero P
with zero N, P > N or trailing data invalidates the frame. The first output
byte of each block starts a fresh history. Smaller interior blocks are legal.
A reader can index blocks by advancing 4 + P and adding N to its output cursor.

The reference encoder takes successive 65,535-byte pieces with a possibly
shorter final piece. It selects raw on ties. For an input of B bytes its
frame uses at most B + 4 × ceil(B / 65,535) + 8 bytes.

## 2. Compressed payload

The following offsets are relative to the byte after the four-byte block header.

| Offset | Size | Meaning |
|---|---:|---|
| 0 | 2 | C, number of commands |
| 2 | 2 | H, number of high distance bytes |
| 4 | 2 | X, literal length extension bytes |
| 6 | 2 | Y, match length extension bytes |
| 8 | C | Control bytes |
| 8 + C | C | Low distance bytes |
| 8 + 2C | H | High distance bytes, in flagged command order |
| 8 + 2C + H | X | Literal length extensions in command order |
| 8 + 2C + H + X | Y | Match length extensions in command order |
| F = 8 + 2C + H + X + Y | P − F | Literal bytes, including final literals |

Compute F with at least 32 bits and reject F > P before forming plane pointers.
Every valid compressed block has 1 ≤ C ≤ floor((N − 1) / 4), H ≤ C and
X,Y ≤ 3C. These follow from the command rules and can be checked early.
A zero-command block could only emit its literal plane, which cannot reach
N when P < N. Every first match needs at least one preceding literal.

### One command

For command i take T = control[i] and lo = low[i]. Bits are numbered from
the least significant bit.

| Bits in T | Value | Meaning |
|---|---:|---|
| 2..0 | a = T & 7 | Inline literal count, escape 7 |
| 6..3 | b = (T >> 3) & 15 | Inline match length minus 4, escape 15 |
| 7 | f = T >> 7 | Consume one high distance byte when set |

For a field v with escape E and its own extension cursor, use this algorithm.

```text
length(v, E, cursor)
    if v < E      return v
    x = read_byte(cursor)
    if x < 255    return E + x
    return E + 255 + read_le16(cursor)
```

All reads advance **only the named plane** and must fit there. Escape zero
excess is encoded explicitly as a zero byte. The first three-byte excesses
occur at literal count 262 and match length 274.

```text
L = length(a, 7, literal_extensions)
M = 4 + length(b, 15, match_extensions)
hi = read_byte(high) if f else 0
reject if f and hi == 0
D = 1 + lo + 256 * hi
```

Distances 1 through 256 cost just a low byte. The biased representation
makes zero low with no high mean distance 1. Compute D, L, M and their
sums in at least 32 bits. A malformed low/high pair FF/FF means 65,536
and must fail the history check.

### Output semantics and rejection

Start each block with an empty output. Apply all C commands in order.

1. Require at least L remaining literal bytes and `out.size + L + M ≤ N`.
2. Append exactly L bytes from the literal plane, advancing its cursor.
3. Require `1 ≤ D ≤ out.size` using this new size.
4. Repeat M times, appending `out[out.size − D]`. Recompute the index
   against the growing output on each step.

After the final command, H, X and Y must be exhausted exactly. Append the
remaining literal bytes only if their count equals `N − out.size`. No
dummy final command is emitted. Any failed requirement returns an error.
Structural checks cannot detect a change that yields another valid frame.
Applications requiring integrity or a total output quota must supply those
at the container boundary. The reference decoder materializes the output.

### Worked overlap

The following frame decodes to sixteen copies of ASCII A. Spaces and lines
are for readability.

```text
41 53 36 34                magic
10 00 0b 00                N = 16, P = 11
01 00 00 00 00 00 00 00    C = 1, H = X = Y = 0
59                         one literal, match length 4 + 11
00                         distance 1
41                         literal A
00 00 00 00                end
```

Fifteen successive reads all see A, including fourteen reads from within
this same match. The full frame takes 23 bytes including framing. Its
compressed block body saves five bytes over a raw body.

## 3. Encoder policy

The format permits any valid parse. The reference encoder hashes four
consecutive bytes with a multiplicative 32-bit hash, indexes every start
position in the block and checks up to twelve earlier candidates per bucket.
It compares against the original input even after crossing the match start.
A match must be at least four bytes. Its score is length minus two fixed
bytes, the high-byte cost and the match extension cost. The first equal
score wins, favoring a nearer position. For lengths below 64 a one-byte
lookahead can defer to a match with higher gain. This local score omits
possible changes to the literal extension cost. Selection of the final
payload always compares the complete sizes, directory included.

## 4. Native AVX-512 decode plan

### Decode metadata 64 commands at a time

Carry independent cursors for the three sparse planes. Read consecutive
controls and lows with masked tail loads. With x86 intrinsics, the following
core extracts the two fields and builds an ordered list of exceptional lanes.
Here live has its low r bits set for 1 ≤ r ≤ 64, with a special case for
r = 64 to avoid a shift by 64. The array lane contains 0 through 63.
Check H has at least popcount(farMask) bytes before the expand load.

```c
__m512i t = _mm512_maskz_loadu_epi8(live, controls);
__m512i l = _mm512_and_si512(t, _mm512_set1_epi8(7));
__m512i m = _mm512_gf2p8affine_epi64_epi8(
    t, _mm512_set1_epi64(0x0810204000000000LL), 0);
__mmask64 farMask = _mm512_movepi8_mask(t);
__mmask64 lEsc = _mm512_cmpeq_epi8_mask(l, _mm512_set1_epi8(7));
__mmask64 mEsc = _mm512_cmpeq_epi8_mask(m, _mm512_set1_epi8(15));
__mmask64 exceptional = (lEsc | mEsc) & live;
/* Bounds check before this memory operand. */
__m512i hi = _mm512_maskz_expandloadu_epi8(farMask, highCursor);
_mm512_mask_compressstoreu_epi8(ids, exceptional, _mm512_loadu_si512(lane));
```

* **GFNI** performs the byte-local binary linear map taking input bits
  3, 4, 5, 6 into output bits 0, 1, 2, 3. The other bits become zero.
  The affine immediate is zero. A shift of 16-bit lanes by three followed
  by a per-byte mask of 15 is a second implementation to time.
* **VPEXPANDB** restores high bytes from the dense H stream, filling other
  lanes with zeros. Reject any flagged zero and advance by popcount(farMask).
  Widen before combining high and low and adding one.
* **VPCOMPRESSB** packs exceptional lane IDs in increasing order. Iterate
  only popcount(exceptional) IDs, advancing X and Y separately, including
  both on a dual escape. For batches with one-byte excesses, another option
  is to expand each stream with its escape mask. Inspect the next popcount
  bytes within bounds first. A 255 requires parsing that stream from its
  original cursor, since extra words change all following positions.
* Widen lengths before adding excess, and add four to every live match.
  A single command can represent the remainder of an entire block. For
  16-lane 32-bit groups compute exclusive sums of L and of L+M to get
  literal and destination positions. Carry group totals across the batch.
  Check bounds before storing. Metadata for the next group is independent
  of the current output copies. Overlapping matches still run in command
  order. For very small C a scalar control path avoids vector setup.

### Copy bytes without padding

Write the literals before reading a match seed. Use exact masked tails and
never take a load from a future output byte. For D ≥ 64, copy in increasing
address order with 64-byte loads followed by stores, then an exact tail.
A nonoverlapping shorter match can use one masked load and store.

For D < 64 and M > D, precompute `index[D][j] = j % D` for lanes 0..63.
Use a masked load of just D bytes from the existing history and **VPERMB**
to form one 64-byte tile. The same tile can be reused by advancing a whole
number of periods at each step.

```c
__m512i seed = _mm512_maskz_loadu_epi8(low_mask(D), dst - D);
__m512i tile = _mm512_permutexvar_epi8(_mm512_loadu_si512(index[D]), seed);
unsigned step = 64 - (64 % D);   /* table this beside index[D] */
while (M > 64) {
    _mm512_storeu_si512(dst, tile);
    dst += step;
    M -= step;
}
_mm512_mask_storeu_epi8(dst, low_mask(M), tile);
```

Here low_mask(64) is all ones. The full stores stay within the match.
Overwriting part of a previous store is safe because step is a multiple of D.
At D = 3 advance by 63, so each store starts at the same phase. Advancing
by 64 with an unchanged tile would corrupt the second tile. D = 1 can use
a broadcast. D = 16 can repeat a 128-bit seed. For D near 33, benchmark
a rotating tile against overlapping stores to reduce write amplification.

A native instruction probe on the target checked 16,384 control batches
(all 256 starting bytes and all 64 tail lengths) and 524,288 copies
(distances 1..512, lengths 1..1,024) against scalar semantics. Disassembly
confirmed VGF2P8AFFINEQB, VPEXPANDB, VPCOMPRESSB and VPERMB. These tests
cover the proposed operations. The Lean proofs cover the reference codec.

### Performance hypothesis

The common path has two dense metadata streams, no entropy state machine,
no per-bit input cursor, and no length parsing for L ≤ 6 and M ≤ 18.
Sparse high bytes and compact length excesses keep short matches economical.
Periodic runs need only one history seed per match. Raw blocks have a
direct copy path. The most likely costs are serial short matches, heavily
populated escape masks, a large literal fraction, block resets and the
absence of entropy coding on skewed literals.

For a head-to-head result, time a native implementation on the same core
and files as misa77 and zstd. Verify each decode, preallocate equal-sized
destinations, exclude I/O and allocations, and report compressed bytes
alongside median single-thread output bytes per second. Separate raw,
short-distance, text/code and mixed inputs. Include all framing and
validation costs. The fixture sizes alone establish no speed advantage.

## 5. Lean implementation and checks

Use Lean 4.37.1 from the project root. Only Init and the local modules are
imported. No native codec, package download or SIMD support is needed for
the reference build. The following PowerShell session keeps temporary data
under the project on D.

```powershell
New-Item -ItemType Directory -Force .tmp | Out-Null
$env:TEMP = $env:TMP = (Join-Path $PWD '.tmp')
$env:LAKE_HOME = Join-Path $PWD '.lakehome'
$env:XDG_CACHE_HOME = Join-Path $PWD '.cache'
lake build
lake env lean Audit.lean
lake exe check
lake exe vectors
lake exe check encode vectors/code.bin .tmp/code.zpk
lake exe check decode .tmp/code.zpk .tmp/code.bin
```

| Module | Proof or executable responsibility |
|---|---|
| `Astra/Stream.lean` | Field inversions, command legality, growing-window copy, replay of arbitrary command histories |
| `Astra/Parse.lean` | Search and certified parse. `stretch_copy` proves that comparing original bytes agrees with appending output, including overlap |
| `Astra/Block.lean` | Plane layout, count bounds, compressed-path inverses, raw choice and successful output length |
| `Astra.lean` | Frame reader/writer, prefix invariant, public `encode`, `decode`, `decode_encode_roundtrip` |
| `Audit.lean` | Kernel dependency reports for seven results |
| `Check.lean` | File interface, malformed inputs, maximum command count, substitutions and mixed-size tests |
| `Vectors.lean` | Generates `golden_vectors.json` and binary pairs in `vectors/`, then verifies the files from disk |

`compressed_stream_roundtrip` passes the actual serialized payload through
the compressed parser for every certified log, with no compression threshold.
`compressed_block_roundtrip` connects it to the real selector when the
candidate is smaller. `overlapping_match_roundtrip` constructs a strictly
smaller payload for every valid nonempty seed, distance D and length
D + k + 18 fitting the block. `overlap_witness` uses kernel reduction to
verify the actual parser and selector on the sixteen-A example.
`decodeBlock_size` covers arbitrary payloads that return success.

The manifest records file names, byte counts, zero-based block positions,
plane counts, and fixed-width lowercase FNV-1a/64 fingerprints for fixture
identification. Fingerprints are outside the wire format. The code sample
comes from `Astra/Stream.lean` with line endings normalized to LF.
The random sample is xorshift32 with seed 0x9182ae71, shifts 13 left,
17 right and 5 left, emitting the updated low byte. The generator verifies
the intended raw/compressed sequence and the single-match boundary cases.
