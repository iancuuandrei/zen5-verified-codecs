/-!
# ZPK1 wire format: constants, integers, chunk framing

Everything in this file is executable and is part of the *trusted reading surface*: together with
`Rans.lean` (the `ransDecode` half) and `Codec.lean` it defines what a ZPK1 file means.
See `SPEC.md` for the byte tables. All integers are little-endian.
-/

namespace ZenPack

/-- Why a stream was rejected. Only acceptance vs. rejection is normative, not the reason. -/
inductive DecodeError
  | truncated | badMagic | badVersion | badChunk | badMode | badModel | badRans
  | badDistance | badStreams | badTail | sizeMismatch
  deriving Repr, DecidableEq

abbrev Res := Except DecodeError

/-- Uncompressed bytes per block, and the cap on the uncompressed size of *any* chunk (256 KiB). -/
abbrev blockMax : Nat := 262144
/-- Every LZ block ends in at least this many literals, so 64-byte wild copies stay in bounds. -/
abbrev tailMin : Nat := 64
/-- Shortest match an encoder may emit. -/
abbrev minMatch : Nat := 4
/-- Number of interleaved rANS states (one ZMM register of byte lanes). -/
abbrev lanes : Nat := 64

/-! ## Bytes and integers -/

/-- Total byte read used where the index is already known to be in range (never panics). -/
@[inline] def byteAt (a : ByteArray) (i : Nat) : UInt8 :=
  if h : i < a.size then a[i] else 0

/-- Checked byte read. -/
@[inline] def rd (a : ByteArray) (i : Nat) : Res Nat :=
  if h : i < a.size then .ok a[i].toNat else .error .truncated

/-- `v` as `w` little-endian bytes (truncating). -/
def le : (w v : Nat) → ByteArray
  | 0, _ => .empty
  | w + 1, v => [UInt8.ofNat v].toByteArray ++ le w (v / 256)

/-- Checked read of a `w`-byte little-endian integer at offset `i`. -/
def rdLE (a : ByteArray) : (w i : Nat) → Res Nat
  | 0, _ => .ok 0
  | w + 1, i => do
    let b ← rd a i
    let r ← rdLE a w (i + 1)
    return b + 256 * r

/-! ## Chunks

The one framing primitive of the format. Blocks are chunks; the four streams inside an LZ block are
chunks too.

    mode:u8 | payload_size:u24 | raw_size:u32 | payload
-/

/-- Chunk payload is the data itself. -/
abbrev modeRaw : Nat := 0
/-- Chunk payload is four leaf chunks: tokens, offsets, extras, literals. Only valid for blocks. -/
abbrev modeLz : Nat := 1
/-- Chunk payload is a 64-lane interleaved rANS stream. -/
abbrev modeRans : Nat := 2

def chunk (mode raw : Nat) (payload : ByteArray) : ByteArray :=
  le 1 mode ++ (le 3 payload.size ++ (le 4 raw ++ payload))

structure Chunk where
  mode : Nat
  /-- Uncompressed size this chunk must decode to. -/
  raw : Nat
  payload : ByteArray

/-- Offset just past a chunk that starts at `i`. -/
def Chunk.next (c : Chunk) (i : Nat) : Nat := i + 8 + c.payload.size

def readChunk (a : ByteArray) (i : Nat) : Res Chunk := do
  let mode ← rdLE a 1 i
  let n ← rdLE a 3 (i + 1)
  let raw ← rdLE a 4 (i + 4)
  if blockMax < raw then throw .badChunk
  if a.size < i + 8 + n then throw .truncated
  return { mode, raw, payload := a.extract (i + 8) (i + 8 + n) }

/-! ## File header (20 bytes) -/

/-- `"ZPK1"` -/
def magic : ByteArray := [0x5A, 0x50, 0x4B, 0x31].toByteArray
/-- Format version 1, block log2 = 18, two reserved zero bytes. -/
def version : ByteArray := [1, 18, 0, 0].toByteArray

def fileHeader (origSize blockCount : Nat) : ByteArray :=
  magic ++ (version ++ (le 8 origSize ++ le 4 blockCount))

end ZenPack
