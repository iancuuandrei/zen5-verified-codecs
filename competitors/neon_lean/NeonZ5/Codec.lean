import NeonZ5.Types
import NeonZ5.Stream
import NeonZ5.LZ

/-!
# NeonZ5 Block & Frame Codec (`encode` / `decode`)

Top-level lossless framing and block encoding/decoding:
- 16-byte aligned frame header (`"Z5PK"`, version `1`, flags, 64-bit content length)
  - `flags = 0x00`: known exact content size (`orig_total_len : u64_le`, `< 2^64`)
  - `flags = 0x01`: streaming mode (terminated by `0xFF` end-of-frame marker)
- Multi-block chunking at `maxBlockSize = 65536` (64 KiB, Zen 5 L1D/L2 sweet spot)
- Per-block automatic selection among `BLOCK_RLE` (constant fill), `BLOCK_LZ` (4-column SOA LZ77 + rANS),
  and `BLOCK_RAW` (uncompressed escape with 3-byte header overhead)
-/

namespace NeonZ5

/-- Frame flag bit 0: streaming frame terminated by `0xFF` end-of-frame marker. -/
def flagStreaming : UInt8 := 0x01

/-- End-of-frame marker byte used in streaming frames (`flags = 0x01`). -/
def eofMarker : UInt8 := 0xFF

/-- `2^64` threshold for fixed `u64_le` header length vs streaming mode. -/
def u64Limit : Nat := 18446744073709551616

/-! ### Single-Block Encode & Decode -/

/-- Encode a non-empty block (`1 ≤ blk.size ≤ 65536`) explicitly as `BLOCK_RAW`. -/
def encodeBlockRaw (blk : ByteArray) : ByteArray :=
  let hdr := pushU16LE (ByteArray.empty.push BlockType.raw.toUInt8) (blk.size - 1)
  hdr ++ blk

/-- Encode a non-empty constant block (`1 ≤ blk.size ≤ 65536`) explicitly as `BLOCK_RLE`. -/
def encodeBlockRLE (blk : ByteArray) (b : UInt8) : ByteArray :=
  let hdr := pushU16LE (ByteArray.empty.push BlockType.rle.toUInt8) (blk.size - 1)
  hdr.push b

/-- Encode a non-empty block (`1 ≤ blk.size ≤ 65536`) explicitly through the `BLOCK_LZ` path. -/
def encodeBlockLZ (blk : ByteArray) : ByteArray :=
  let hdr := pushU16LE (ByteArray.empty.push BlockType.lz.toUInt8) (blk.size - 1)
  hdr ++ encodeBlockLZPayload blk

/--
Encode a single block (`1 ≤ blk.size ≤ 65536`), selecting the smallest valid representation:
1. `BLOCK_RLE` if all bytes are identical and `blk.size ≥ 2` (4 bytes total),
2. `BLOCK_LZ` if smaller than raw,
3. `BLOCK_RAW` otherwise (max 3-byte overhead per 64 KiB block).
-/
def encodeBlock (blk : ByteArray) : ByteArray :=
  if h0 : blk.size == 0 then
    ByteArray.empty
  else
    let b0 := blk[0]'(by
      have : blk.size ≠ 0 := by intro h; simp [h] at h0
      omega)
    if blk.size ≥ 2 && allEqualByte blk b0 then
      encodeBlockRLE blk b0
    else
      let lzPayload := encodeBlockLZPayload blk
      if lzPayload.size < blk.size then
        let hdr := pushU16LE (ByteArray.empty.push BlockType.lz.toUInt8) (blk.size - 1)
        hdr ++ lzPayload
      else
        encodeBlockRaw blk

/-- Decode a single block starting at `pos`, returning `(decodedBytes, nextPos)`. -/
def decodeBlock (src : ByteArray) (pos : Nat) : Except DecodeError (ByteArray × Nat) := do
  let (typeByte, pos1) ← readByte src pos
  let btype ← BlockType.fromUInt8 typeByte
  let (origLenMinus1, pos2) ← readU16LE src pos1
  let origLen := origLenMinus1 + 1
  match btype with
  | .raw => readBytes src pos2 origLen
  | .rle =>
    let (b, pos3) ← readByte src pos2
    .ok (replicateByte origLen b, pos3)
  | .lz =>
    decodeBlockLZPayload origLen src pos2

/-! ### Frame Header & Multi-Block Encode / Decode -/

/-- Build the 16-byte frame header. -/
def encodeFrameHeader (flags : UInt8) (origTotalLen : Nat) : ByteArray :=
  let b := ByteArray.empty
    |>.push magic0 |>.push magic1 |>.push magic2 |>.push magic3
    |>.push formatVersion
    |>.push flags
    |>.push 0 |>.push 0
  pushU64LE b origTotalLen

/-- Encode all 64 KiB blocks of `input` starting at byte offset `pos`. -/
def encodeBlocks (input : ByteArray) (forceLZ : Bool := false) : ByteArray :=
  go 0 ByteArray.empty
where
  go (pos : Nat) (acc : ByteArray) : ByteArray :=
    if pos < input.size then
      let chunkLen := min maxBlockSize (input.size - pos)
      let blk := input.extract pos (pos + chunkLen)
      let encoded := if forceLZ then encodeBlockLZ blk else encodeBlock blk
      go (pos + chunkLen) (acc ++ encoded)
    else
      acc
  termination_by input.size - pos
  decreasing_by
    simp only [maxBlockSize]
    omega

/--
Total NeonZ5 encoder: encodes any `ByteArray` (empty, arbitrary, multi-block) into a Z5PK frame.
Uses exact 64-bit content-length header (`flags = 0x00`) for all inputs `< 2^64` bytes,
and streaming `0xFF`-terminated framing (`flags = 0x01`) otherwise.
-/
def encode (input : ByteArray) : ByteArray :=
  if input.size < u64Limit then
    encodeFrameHeader 0x00 input.size ++ encodeBlocks input false
  else
    (encodeFrameHeader flagStreaming 0 ++ encodeBlocks input false).push eofMarker

/-- Variant encoder that forces every block through the compressed `BLOCK_LZ` path (for testing & proofs). -/
def encodeForceLZ (input : ByteArray) : ByteArray :=
  if input.size < u64Limit then
    encodeFrameHeader 0x00 input.size ++ encodeBlocks input true
  else
    (encodeFrameHeader flagStreaming 0 ++ encodeBlocks input true).push eofMarker

/-- Decode blocks in sized mode (`flags = 0x00`) until `acc.size == origTotalLen`. -/
def decodeSizedBlocks (origTotalLen : Nat) (src : ByteArray) (pos : Nat) (acc : ByteArray) :
    Except DecodeError ByteArray :=
  if acc.size < origTotalLen then
    match decodeBlock src pos with
    | .error e => .error e
    | .ok (blk, pos') =>
      if blk.size > 0 ∧ acc.size + blk.size ≤ origTotalLen then
        decodeSizedBlocks origTotalLen src pos' (acc ++ blk)
      else
        .error .blockOverflow
  else
    if pos == src.size then
      .ok acc
    else
      .error .trailingData
termination_by origTotalLen - acc.size

/-- Decode blocks in streaming mode (`flags = 0x01`) until `eofMarker` (`0xFF`). -/
def decodeStreamingBlocks (src : ByteArray) (pos : Nat) (acc : ByteArray) :
    Except DecodeError ByteArray :=
  if hPos : pos < src.size then
    if src[pos] == eofMarker then
      if pos + 1 == src.size then
        .ok acc
      else
        .error .trailingData
    else
      match decodeBlock src pos with
      | .error e => .error e
      | .ok (blk, pos') =>
        if hStep : pos < pos' ∧ pos' ≤ src.size then
          decodeStreamingBlocks src pos' (acc ++ blk)
        else
          .error .unexpectedEOF
  else
    .error .unexpectedEOF
termination_by src.size - pos

/--
Total NeonZ5 decoder: validates header, blocks, streams, offsets, and EOF without panicking.
Returns `.error DecodeError` on any truncated, corrupted, or trailing-garbage input.
-/
def decode (src : ByteArray) : Except DecodeError ByteArray := do
  if src.size < frameHeaderSize then
    .error .truncatedHeader
  else
    let (m0, p1) ← readByte src 0
    let (m1, p2) ← readByte src p1
    let (m2, p3) ← readByte src p2
    let (m3, p4) ← readByte src p3
    if m0 != magic0 || m1 != magic1 || m2 != magic2 || m3 != magic3 then
      .error .invalidMagic
    else
      let (ver, p5) ← readByte src p4
      if ver != formatVersion then
        .error (.unsupportedVersion ver)
      else
        let (flags, p6) ← readByte src p5
        let (r0, p7) ← readByte src p6
        let (r1, p8) ← readByte src p7
        if r0 != 0 || r1 != 0 then
          .error .invalidFlags
        else
          let (origLen, p9) ← readU64LE src p8
          if flags == 0x00 then
            decodeSizedBlocks origLen src p9 ByteArray.empty
          else if flags == flagStreaming then
            if origLen == 0 then
              decodeStreamingBlocks src p9 ByteArray.empty
            else
              .error .invalidFlags
          else
            .error .invalidFlags

end NeonZ5
