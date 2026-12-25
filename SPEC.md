# ZenPack v1 (`ZPK1`) format specification

ZPK1 is a byte-aligned LZ77 block format for fast single-threaded decoding with AVX-512 VBMI
(Zen 4, Zen 5). Three properties matter most:

- **Separated fixed-stride streams.** Token `i` is at `toks[i]` and its offset is at `offs[2*i]`, so
  finding the next sequence never waits on parsing the previous one.
- **One framing for everything.** Blocks and the four streams inside a block use the same 8-byte
  chunk header. Fast mode (raw streams) and dense mode (entropy-coded streams) differ only in a mode
  byte per stream.
- **An entropy coder made for registers.** 64 interleaved byte-renormalised rANS states with an
  8-bit model. All lookup tables fit in 12 ZMM registers and there are no gathers.

The normative definition is the executable Lean function `ZenPack.decode`. This document describes
it in prose. If the two disagree, the Lean code wins. `lean/ZenPack/Proof.lean` proves

```lean
theorem decode_encode_roundtrip (input : ByteArray) : decode (encode input) = .ok input
```

with no hypotheses on `input`.

**Reading order for auditors:** `Format.lean` (96 lines), the decoder half of `Rans.lean`, the decoder
half of `Codec.lean`, then the `#check` lines in `Audit.lean`. Nothing in `Proof.lean` needs to be
trusted, because the Lean kernel checks it.

## 1. Conventions

- All integers are unsigned and little-endian. `uN` is an N-bit integer.
- `a[i..j)` is the half-open byte range.
- **MUST reject** means that decoding fails. Only accept/reject is normative; which error is reported
  is not.
- A decoder MUST accept a file if and only if no rule below rejects it. This strictness is what allows
  bit-for-bit differential testing on malformed input.

| Constant    | Value  | Meaning                                                |
|-------------|--------|--------------------------------------------------------|
| `BLOCK_MAX` | 262144 | Maximum uncompressed size of any chunk (256 KiB)       |
| `TAIL_MIN`  | 64     | Minimum number of literals after the last LZ sequence  |
| `LANES`     | 64     | Interleaved rANS states                                |
| `MAX_DIST`  | 65536  | Maximum match distance                                 |

## 2. File layout

| Offset | Size | Field         | Value                                             |
|-------:|-----:|---------------|---------------------------------------------------|
| 0      | 4    | `magic`       | `5A 50 4B 31` (`"ZPK1"`)                          |
| 4      | 1    | `version`     | 1                                                 |
| 5      | 1    | `block_log`   | 18                                                |
| 6      | 2    | `reserved`    | 0                                                 |
| 8      | 8    | `orig_size`   | u64, uncompressed size modulo 2^64                |
| 16     | 4    | `block_count` | u32, number of blocks modulo 2^32                 |
| 20     | …    | blocks        | `block_count` chunks, back to back, up to the end |

- Decoders MUST reject any other value in bytes 0–7.
- Blocks are independent: matches never cross a block boundary.
- The file ends exactly at the end of the last block. Trailing bytes are parsed as another chunk, so
  they lead to rejection.
- MUST reject if the number of blocks or the sum of their sizes differs from the header.
- The reference encoder cuts the input into 256 KiB blocks (the last one may be shorter) and writes no
  block for empty input. A decoder MUST accept blocks of any size from 0 to `BLOCK_MAX`.

The two moduli exist only so that the theorem holds for every mathematical byte string. For any real
file they are plain equality.

## 3. Chunk

| Offset | Size | Field          | Meaning                                         |
|-------:|-----:|----------------|-------------------------------------------------|
| 0      | 1    | `mode`         | 0 = raw, 1 = LZ, 2 = rANS                       |
| 1      | 3    | `payload_size` | u24                                             |
| 4      | 4    | `raw_size`     | u32, size this chunk decodes to                 |
| 8      | …    | `payload`      | `payload_size` bytes                            |

MUST reject if `raw_size > BLOCK_MAX`, if the payload runs past the end of the enclosing file or
payload, or if `mode` is not listed.

| Mode   | Allowed as block | Allowed as LZ stream | Payload                                           |
|--------|:---:|:---:|---------------------------------------------------------------------|
| 0 raw  | yes | yes | the data; MUST reject if `payload_size != raw_size`                 |
| 1 LZ   | yes | no  | four chunks (section 4)                                             |
| 2 rANS | yes | yes | entropy-coded data (section 5)                                      |

Raw blocks are the escape for incompressible data. The reference encoder picks the smallest mode for
each block, so its output is never larger than `20 + input + 8 * ceil(input / 262144)` bytes.

## 4. LZ payload

Exactly four chunks of mode 0 or 2, in this order, filling the payload exactly:

| # | Stream | Content                                      | Decoded size                     |
|--:|--------|----------------------------------------------|----------------------------------|
| 1 | `toks` | one token byte per sequence                  | `n`                              |
| 2 | `offs` | one u16 per sequence, `distance - 1`         | `2 * n`, otherwise MUST reject   |
| 3 | `exts` | extra length bytes                           | all bytes used, otherwise MUST reject |
| 4 | `lits` | all literals of the block                    | at least `TAIL_MIN` left over at the end |

**Token:** `litNibble = tok >> 4`, `matNibble = tok & 15`.

**Lengths.** A nibble of 15 takes one more byte `e` from `exts`; the literal length takes its byte
before the match length does.

| Field          | Nibble 0     | Nibble 1–14  | Nibble 15           | Range      |
|----------------|--------------|--------------|---------------------|------------|
| literal length | 0            | `nibble`     | `15 + e`            | 0–270      |
| match length   | 0 (no match) | `nibble + 3` | `18 + e`            | 0, 4–273   |

**Execution.** For each sequence `i = 0 … n-1`:

1. Read the token, the offset `offs[2i..2i+2)`, and any extra bytes. Reject if `exts` runs out.
2. Append `lit` bytes from `lits`. Reject if `lits` runs out.
3. Let `dist = u16 + 1`. Reject if `dist > bytes output so far in this block`. **This check applies
   even when the match length is 0.**
4. Append `len` bytes, each equal to the byte `dist` positions before it.

After the last sequence, append all remaining literals. MUST reject if fewer than 64 remain, or if the
total output differs from the block's `raw_size`.

Step 4 is defined byte by byte. When `dist < len` it re-reads bytes it has just written, so distance 1
is a byte fill and distance 3 repeats a 3-byte pattern. A sequence with no match still stores an
offset (the reference encoder writes 0); encoders use this for literal runs longer than 270.

## 5. rANS payload

| Size  | Field    | Meaning                                                                     |
|------:|----------|-----------------------------------------------------------------------------|
| 32    | `bitmap` | bit `s % 8` of byte `s / 8` is set if symbol `s` has a frequency byte       |
| `k`   | `freqs`  | one byte per set bit, in increasing symbol order                            |
| 64    | `lo`     | low byte of the initial state of lanes 0–63                                 |
| 64    | `hi`     | high byte of the initial state of lanes 0–63                                |
| …     | `refill` | bytes consumed front to back, shared by all lanes                           |

`f[s]` is the stored frequency, or 0 if absent. MUST reject if the frequencies do not sum to 256. Let
`start[s] = f[0] + … + f[s-1]`, and let `sym[r]` be the symbol with `start[s] <= r < start[s] + f[s]`.

Decode symbol `i = 0 … raw_size-1` in lane `j = i % 64`:

```text
r    = x[j] & 255
s    = sym[r]                              // output byte i
y    = f[s] * (x[j] >> 8) + (r - start[s])
x[j] = y < 256 ? (y << 8) | refill[p++] : y
```

MUST reject if `refill` runs out, if any refill byte is left over, or if any lane (including lanes
that decoded nothing) does not end at exactly 256. The end-state rule doubles as a weak integrity
check at no cost.

States always fit in 16 bits, even for malformed input: `255 * 255 + 255 = 65280`. Initial states
below 256 are not rejected on their own.

A frequency is stored in one byte, so it is at most 255. Constant data uses 255 for its symbol and 1
for a dummy, which costs about 0.006 bits per byte.

## 6. AVX-512 decoder notes (informative)

Target features: `avx512f,bw,vl,vbmi,vbmi2,popcnt`.

### 6.1 rANS: 64 symbols per step

Hold the state byte-sliced, `lo` and `hi`, exactly as stored in the payload. Build three 256-byte
tables indexed by `r`: `SYM[r] = sym[r]`, `F[r] = f[sym[r]]`, `B[r] = r - start[sym[r]]`. Each is four
ZMM registers, 12 in total. A lookup is two `vpermi2b` and a blend on bit 7 of the index.

```cpp
// LK(T) = blend(movepi8_mask(lo), permutex2var(T0, lo, T1), permutex2var(T2, lo, T3))
s = LK(SYM);  f = LK(F);  b = LK(B);
storeu(out, s);                                   // 64 output bytes, already in order
e = (f & 0x00FF) * (hi & 0x00FF) + (b & 0x00FF);  // even lanes, 16-bit multiply
o = (f >> 8)     * (hi >> 8)     + (b >> 8);      // odd lanes
lo2 = blend(0xAAAA'AAAA'AAAA'AAAA, e, o << 8);
hi2 = blend(0xAAAA'AAAA'AAAA'AAAA, e >> 8, o);
m   = testn_epi8_mask(hi2, hi2);                  // y < 256
hi  = mask_mov_epi8(hi2, m, lo2);                 // y << 8 ...
lo  = mask_expand_epi8(lo2, m, loadu(p));         // ... | next byte, in lane order
p  += popcnt64(m);
```

- `vpexpandb` gives refill bytes to lanes in increasing order. That is exactly the serial order in
  section 5, because each lane is used once per step.
- Use the register form of `vpexpandb` after a plain `loadu`, not the memory form.
- `loadu(p)` can read up to 63 bytes past the payload. Copy the final part of the input to a padded
  buffer, or finish with the scalar loop. Check `p` against the end at least once per step or bound it
  in advance: a step consumes at most 64 bytes.
- When `raw_size % 64 != 0`, only lanes below the remainder take part in the last step. Use a mask or
  the scalar loop.
- The frequency table loads with four `maskz_expand_epi8`, using the bitmap words as masks.
- The loop is latency-bound. Decoding two streams at the same time (for example `lits` and `toks`)
  should overlap well.

### 6.2 Sequence loop

- **Branch-free lengths.** Look the token up in a 256-entry table of
  `{lit, len, litNibble == 15, matNibble == 15}`. Add `exts[0] & -flag` and advance the cursor by
  `flag`, once for literals and once for the match.
- **No bounds checks in the loop.** Every sequence ends at least 64 bytes before the end of the
  block, and at least 64 literals follow it in `lits`. So 64-byte loads from `lits` and 64-byte stores
  to the output stay in bounds, as long as the totals are right. Validate the totals first: the sums
  of literal and match lengths depend only on `toks` and `exts`, so one vector pass can check the
  use of `exts`, `lits` and `raw_size` before any byte is copied.
- **Distance checks end early.** Once 65536 bytes of the block are written, every u16 offset is valid.
  Only the first 64 KiB of a block needs `dist <= pos`.
- **Speculative reads of `exts`.** Reading `exts[0]` when no extra byte is needed is in bounds for a
  raw stream, because the `lits` chunk follows it. A decoder that keeps `exts` in its own buffer needs
  at least 2 bytes of padding, including when `exts` is empty.
- **Copy width.** Literal runs and matches are usually short, so copy a fixed width unconditionally and
  loop only for longer lengths. The best width is open: in the prototype, 32-byte copies were faster on
  7 of 12 Silesia files, and 64-byte copies on the other 5 (by 2x on `nci`, which has long matches).
  Measure both on an idle machine.

### 6.3 Overlapping matches

When `dist` is smaller than the copy width `W`, a plain wide copy reads bytes that are not written yet.
Two options:

1. **Pattern permute.** Load 64 bytes at `out - dist`, then `vpermb` with row `dist` of a table
   `P[d][i] = i % d`. This gives the correct next 64 bytes for any `dist` in 1–63. For longer matches,
   repeat the store with a stride of `64 - 64 % dist`, the largest multiple of `dist` up to 64.
2. **Pick the loop per block.** One SIMD scan for the minimum of `offs` tells whether any distance in
   the block is below `W`. If not, use a loop without the overlap case.

Test distances on both sides of 16, 32 and 64. The `short_distances` vector contains every distance
from 1 to 80.

### 6.4 Advice for encoders

- Every parse that meets the `Seq.OK` conditions in `Proof.lean` is covered by the theorem
  `decodeLz_encode`. A stronger encoder does not need a new format or a new proof of the format.
- Decode time is roughly proportional to the number of sequences. Prefer fewer, longer matches when
  the size is nearly the same.
- Matches that read bytes written a few sequences earlier can stall on store-to-load forwarding. Give
  short distances a small penalty.
- Any frequency table that sums to 256 and covers every byte present (`Usable` in `Rans.lean`) is
  valid. Normalisation can be tuned freely.

### 6.5 What was measured

A throwaway C++ prototype (hash-chain parse, not part of this repository) was used to choose the
format. It verified its output on all 12 Silesia files. These are design data, not benchmark results.

| Silesia, 256 KiB independent blocks        | Compressed size |
|--------------------------------------------|----------------:|
| all streams raw                            | 37.9 %          |
| tokens, extras and literals rANS-coded     | 34.8 %          |
| offsets also split into two rANS streams   | 34.4 %          |

- A 4/4 token split and a 3/5 split compressed equally well on three files (37.85 % and 37.95 %). 4/4
  was chosen because it is simpler.
- Splitting offsets was rejected. It costs work per sequence and gains about 0.5 points.
- Timing ran on a loaded Ryzen 9 9955HX throttled to about 2 GHz, so absolute speeds are not
  meaningful. In relative terms, entropy decoding added between 0 and 45 % to total decode time, and
  the rANS kernel ran at 0.9–1.3 bytes per TSC tick. **Speed claims against `misa77` or `zstd` need a
  proper benchmark; this document makes none.**

## 7. Lean project

`lean/` depends only on Lean core 4.37.1. There is no Mathlib.

| File             | Content                                                                    |
|------------------|----------------------------------------------------------------------------|
| `Format.lean`    | constants, integers, chunk framing, file header                            |
| `Rans.lean`      | rANS model, decoder, encoder                                               |
| `Codec.lean`     | LZ streams, blocks, `decode`, `encode`                                     |
| `Proof.lean`     | all proofs                                                                 |
| `Audit.lean`     | theorem statements, `#print axioms`, kernel-checked non-vacuity examples   |
| `VectorGen.lean` | `lake exe zpk_vectors`                                                     |
| `Cli.lean`       | `lake exe zpk_ref encode/decode/check/info`                                |

| Theorem                  | Statement                                                                    |
|--------------------------|------------------------------------------------------------------------------|
| `decode_encode_roundtrip`| `decode (encode input) = .ok input` for every `input`                        |
| `readBlock_of_at`        | an encoded block decodes to itself wherever it sits in a file                |
| `readLeaf_of_at`         | the same for raw and rANS chunks                                             |
| `decodeLz_encode`        | every valid LZ parse decodes to its block, overlapping matches included      |
| `copyMatch_spec`         | the byte-by-byte copy is correct for every `dist >= 1` and every length      |
| `parse_spec`             | the reference parser returns a valid parse for every block of 64 bytes or more |
| `ransDecode_encode`      | rANS round trip for every usable frequency table                             |

**What the proof does not cover:** the C++ decoder (it is tested against the reference, not verified);
the claim that malformed files are rejected for the right reason; compression ratio; and Lean's
compiler and runtime, when the compiled `zpk_ref` is used instead of the kernel semantics. Also, there
is no checksum: a corrupted file can decode to wrong data without an error.

## 8. Golden vectors

`lake exe zpk_vectors` writes `lean/golden_vectors.json` and `lean/golden/`. The output is
deterministic. Checksums are 64-bit FNV-1a (offset basis `cbf29ce484222325`, prime `100000001b3`).

| JSON key    | Content                                                                                |
|-------------|----------------------------------------------------------------------------------------|
| `vectors`   | valid files: raw and compressed fixtures, sizes, checksums, block and stream modes     |
| `malformed` | hand-made files, one rule each, with the reference verdict (`ok_control` is valid)     |
| `mutations` | base file, offset, XOR value, and the reference verdict for that single-byte change    |

The `synth_*` vectors are random parses that the reference encoder would not produce: empty sequences,
length-0 matches, lengths next to every nibble limit, and short distances. An accepted mutation lists
the size and checksum the decoder MUST produce.

For larger differential fuzzing, `zpk_ref check FILE...` prints one verdict per file.
