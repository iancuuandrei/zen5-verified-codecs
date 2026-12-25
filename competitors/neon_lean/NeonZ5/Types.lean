/-!
# NeonZ5 Core Types, Constants, and Wire Primitives

Bit-exact wire primitives for the **NeonZ5 (Z5PK v1)** Zen 5 AVX-512 lossless block codec.
All parsers are total and bounds-checked, returning `Except DecodeError` without panicking.
-/

namespace NeonZ5

/-- Frame magic header `"Z5PK"` (`0x5A 0x35 0x50 0x4B`). -/
def magic0 : UInt8 := 0x5A
def magic1 : UInt8 := 0x35
def magic2 : UInt8 := 0x50
def magic3 : UInt8 := 0x4B

/-- Wire format version (`v1`). -/
def formatVersion : UInt8 := 0x01

/-- Frame header size in bytes (16-byte aligned). -/
def frameHeaderSize : Nat := 16

/-- Maximum uncompressed size of a single block (64 KiB). -/
def maxBlockSize : Nat := 65536

/-- Minimum LZ77 match length in bytes. -/
def minMatch : Nat := 3

/-- rANS probability scale `M = 2^10 = 1024` (fits in 4 KiB L1D LUT on Zen 5). -/
def ransLogM : Nat := 10
def ransM : Nat := 1024

/-- rANS state lower bound `L = 2^16 = 65536` and 16-bit refill radix `B = 2^16`. -/
def ransL : Nat := 65536
def ransB : Nat := 65536
def ransLDivM : Nat := 64 -- L / M = 65536 / 1024 = 64

/-- Number of SIMD lanes for 1-ZMM (`RANS16`) and 2-ZMM (`RANS32`) interleaved rANS. -/
def rans16Lanes : Nat := 16
def rans32Lanes : Nat := 32

/-- Structured errors returned by the total `decode` function on malformed inputs. -/
inductive DecodeError where
  | truncatedHeader
  | invalidMagic
  | unsupportedVersion (v : UInt8)
  | invalidFlags
  | unexpectedEOF
  | invalidBlockType (t : UInt8)
  | blockOverflow
  | trailingData
  | nonCanonicalVarint
  | invalidLitLength
  | invalidOffset
  | matchOutOfBounds
  | literalOutOfBounds
  | extraStreamMismatch
  | blockLengthMismatch
  | ransInvalidTable
  | ransUnsortedSymbols
  | ransInvalidFreq
  | ransFreqSumMismatch
  | ransInvalidInitState
  | ransTruncatedWords
  | ransTrailingWords
  | ransFinalStateMismatch
  deriving Repr, DecidableEq

/-- Block encoding types. -/
inductive BlockType where
  | raw -- 0x00: uncompressed raw bytes
  | rle -- 0x01: constant byte fill
  | lz  -- 0x02: 4-column SOA LZ77 + unified rANS/RLE/RAW streams
  deriving Repr, DecidableEq

def BlockType.toUInt8 : BlockType → UInt8
  | .raw => 0
  | .rle => 1
  | .lz  => 2

def BlockType.fromUInt8 (b : UInt8) : Except DecodeError BlockType :=
  if b == 0 then .ok .raw
  else if b == 1 then .ok .rle
  else if b == 2 then .ok .lz
  else .error (.invalidBlockType b)

/-- Unified per-column entropy stream mode (2 bits each, 4 modes pack into 1 byte). -/
inductive StreamMode where
  | raw    -- 0: uncompressed byte slice
  | rle    -- 1: single byte repeated `outLen` times
  | rans16 -- 2: 16-way AVX-512 interleaved rANS (1 ZMM, 64B states)
  | rans32 -- 3: 32-way AVX-512 interleaved rANS (2 ZMMs, 128B states)
  deriving Repr, DecidableEq

def StreamMode.toNat : StreamMode → Nat
  | .raw    => 0
  | .rle    => 1
  | .rans16 => 2
  | .rans32 => 3

def StreamMode.fromNat2 (n : Nat) : StreamMode :=
  match n % 4 with
  | 0 => .raw
  | 1 => .rle
  | 2 => .rans16
  | _ => .rans32

/-- Pack 4 stream modes into one byte: bits `[0..1]=lit, [2..3]=tok, [4..5]=offLo, [6..7]=offHi`. -/
def packStreamModes (mLit mTok mOffLo mOffHi : StreamMode) : UInt8 :=
  UInt8.ofNat (mLit.toNat + 4 * mTok.toNat + 16 * mOffLo.toNat + 64 * mOffHi.toNat)

/-- Unpack 1 stream-modes byte into `(lit, tok, offLo, offHi)`. -/
def unpackStreamModes (b : UInt8) : StreamMode × StreamMode × StreamMode × StreamMode :=
  let n := b.toNat
  ( StreamMode.fromNat2 (n % 4),
    StreamMode.fromNat2 ((n / 4) % 4),
    StreamMode.fromNat2 ((n / 16) % 4),
    StreamMode.fromNat2 ((n / 64) % 4) )

/-! ### Little-Endian Integer Wire Helpers -/

def pushU16LE (buf : ByteArray) (v : Nat) : ByteArray :=
  buf
    |>.push (UInt8.ofNat (v % 256))
    |>.push (UInt8.ofNat ((v / 256) % 256))

def pushU32LE (buf : ByteArray) (v : Nat) : ByteArray :=
  buf
    |>.push (UInt8.ofNat (v % 256))
    |>.push (UInt8.ofNat ((v / 256) % 256))
    |>.push (UInt8.ofNat ((v / 65536) % 256))
    |>.push (UInt8.ofNat ((v / 16777216) % 256))

def pushU64LE (buf : ByteArray) (v : Nat) : ByteArray :=
  pushU32LE (pushU32LE buf (v % 4294967296)) (v / 4294967296)

def readByte (src : ByteArray) (pos : Nat) : Except DecodeError (UInt8 × Nat) :=
  if h : pos < src.size then
    .ok (src[pos], pos + 1)
  else
    .error .unexpectedEOF

def readBytes (src : ByteArray) (pos len : Nat) : Except DecodeError (ByteArray × Nat) :=
  if pos + len ≤ src.size then
    .ok (src.extract pos (pos + len), pos + len)
  else
    .error .unexpectedEOF

def readU16LE (src : ByteArray) (pos : Nat) : Except DecodeError (Nat × Nat) :=
  if h : pos + 2 ≤ src.size then
    let b0 := src[pos]'(by omega)
    let b1 := src[pos + 1]'(by omega)
    .ok (b0.toNat + 256 * b1.toNat, pos + 2)
  else
    .error .unexpectedEOF

def readU32LE (src : ByteArray) (pos : Nat) : Except DecodeError (Nat × Nat) :=
  if h : pos + 4 ≤ src.size then
    let b0 := src[pos]'(by omega)
    let b1 := src[pos + 1]'(by omega)
    let b2 := src[pos + 2]'(by omega)
    let b3 := src[pos + 3]'(by omega)
    .ok (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat, pos + 4)
  else
    .error .unexpectedEOF

def readU64LE (src : ByteArray) (pos : Nat) : Except DecodeError (Nat × Nat) := do
  let (lo, pos1) ← readU32LE src pos
  let (hi, pos2) ← readU32LE src pos1
  .ok (lo + 4294967296 * hi, pos2)

/-! ### Bounded Extra-Length Encoding (1 or 3 bytes, covers `0..65535`) -/

def pushExtraU16 (buf : ByteArray) (v : Nat) : ByteArray :=
  if v < 255 then
    buf.push (UInt8.ofNat v)
  else
    pushU16LE (buf.push 0xFF) v

def readExtraU16 (src : ByteArray) (pos : Nat) : Except DecodeError (Nat × Nat) := do
  let (b0, pos1) ← readByte src pos
  if b0.toNat < 255 then
    .ok (b0.toNat, pos1)
  else
    let (v, pos2) ← readU16LE src pos1
    if v ≥ 255 then
      .ok (v, pos2)
    else
      .error .nonCanonicalVarint

/-! ### Byte Replication & Check Helpers -/

/-- Create a `ByteArray` of length `n` filled with byte `b`. -/
def replicateByte (n : Nat) (b : UInt8) : ByteArray :=
  ⟨Array.replicate n b⟩

/-- Check whether every byte in `bs` equals `b`. -/
def allEqualByte (bs : ByteArray) (b : UInt8) : Bool :=
  go 0
where
  go (i : Nat) : Bool :=
    if h : i < bs.size then
      if bs[i] == b then go (i + 1) else false
    else
      true
  termination_by bs.size - i

end NeonZ5
