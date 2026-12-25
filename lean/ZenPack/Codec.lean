import ZenPack.Rans

/-!
# ZPK1 reference codec

`decode` is the normative definition of the format. `encode` is one valid (greedy) encoder; the
theorems in `Proof.lean` also cover every other LZ parse, so a stronger encoder stays covered.
-/

namespace ZenPack

/-! ## Leaf chunks: raw or rANS -/

def decodeLeaf (c : Chunk) : Res ByteArray :=
  if c.mode = modeRaw then
    if c.payload.size = c.raw then .ok c.payload else .error .badChunk
  else if c.mode = modeRans then ransDecode c.payload c.raw
  else .error .badMode

/-- Use rANS when the proposed model is usable and actually saves space. -/
def encodeLeaf (d : ByteArray) : ByteArray :=
  if d.size ≤ 160 then chunk modeRaw d.size d else
    let fs := proposeFreqs d
    if Usable fs d then
      let p := ransEncodeWith fs d
      if p.size < d.size then chunk modeRans d.size p else chunk modeRaw d.size d
    else chunk modeRaw d.size d

/-! ## LZ blocks: decoder -/

/-- The four parallel streams of an LZ block. -/
structure Streams where
  toks : ByteArray := .empty
  offs : ByteArray := .empty
  exts : ByteArray := .empty
  lits : ByteArray := .empty

/-- Append `n` bytes, each read `dist` bytes behind the write position. When `dist < n` this
re-reads bytes it has just written, which is what makes overlapping (run-length) matches work. -/
def copyMatch (out : ByteArray) (dist : Nat) : (n : Nat) → ByteArray
  | 0 => out
  | n + 1 => copyMatch (out.push (byteAt out (out.size - dist))) dist n

/-- A length nibble: 0–14 is literal, 15 adds one byte from the extras stream. -/
def readLen (exts : ByteArray) (c x : Nat) : Res (Nat × Nat) :=
  if c < 15 then .ok (c, x) else do
    let e ← rd exts x
    return (15 + e, x + 1)

/-- Execute `n` sequences starting with sequence `i`; `x` and `l` are the extras/literals cursors.
Token = `litNibble * 16 + matchNibble`; match length is `matchNibble + 3`, except that 0 means
"no match"; distance is the stored u16 plus one. -/
def execLoop (s : Streams) : (n i x l : Nat) → ByteArray → Res (Nat × Nat × ByteArray)
  | 0, _, x, l, out => .ok (x, l, out)
  | n + 1, i, x, l, out => do
    let t ← rd s.toks i
    let v ← rdLE s.offs 2 (2 * i)
    let (lit, x) ← readLen s.exts (t / 16) x
    let (m, x) ← readLen s.exts (t % 16) x
    if s.lits.size < l + lit then throw .truncated
    let out := out ++ s.lits.extract l (l + lit)
    if out.size < v + 1 then throw .badDistance
    execLoop s n (i + 1) x (l + lit) (copyMatch out (v + 1) (if m = 0 then 0 else m + 3))

/-- Run all sequences, then append the remaining literals (at least `tailMin` of them). -/
def execStreams (s : Streams) (raw : Nat) : Res ByteArray := do
  if s.offs.size ≠ 2 * s.toks.size then throw .badStreams
  let (x, l, out) ← execLoop s s.toks.size 0 0 0 (.emptyWithCapacity raw)
  if x ≠ s.exts.size then throw .badStreams
  if s.lits.size < l + tailMin then throw .badTail
  return out ++ s.lits.extract l s.lits.size

def decodeLz (p : ByteArray) (raw : Nat) : Res ByteArray := do
  let c₁ ← readChunk p 0
  let i := c₁.next 0
  let c₂ ← readChunk p i
  let i := c₂.next i
  let c₃ ← readChunk p i
  let i := c₃.next i
  let c₄ ← readChunk p i
  if c₄.next i ≠ p.size then throw .badChunk
  let toks ← decodeLeaf c₁
  let offs ← decodeLeaf c₂
  let exts ← decodeLeaf c₃
  let lits ← decodeLeaf c₄
  let out ← execStreams { toks, offs, exts, lits } raw
  if out.size ≠ raw then throw .sizeMismatch
  return out

/-- Decode one block. -/
def decodeBlock (c : Chunk) : Res ByteArray :=
  if c.mode = modeLz then decodeLz c.payload c.raw else decodeLeaf c

/-! ## LZ blocks: encoder -/

/-- Copy `lit` literals, then `len` bytes from `dist` bytes back (`len = 0`: literals only). -/
structure Seq where
  lit : Nat
  len : Nat
  dist : Nat

/-- Token nibble and extras for a length field. -/
def lenNibble (v : Nat) : Nat := min v 15
def lenExtra (v : Nat) : ByteArray := if v < 15 then .empty else [UInt8.ofNat (v - 15)].toByteArray
/-- Match length as stored: 0 for "no match", otherwise `len - 3`. -/
def Seq.code (q : Seq) : Nat := q.len - 3

/-- Append one sequence, whose literals start at `p` in block `b`, to the streams. -/
def Streams.emit (b : ByteArray) (s : Streams) (p : Nat) (q : Seq) : Streams where
  toks := s.toks.push (UInt8.ofNat (lenNibble q.lit * 16 + lenNibble q.code))
  offs := s.offs ++ le 2 (q.dist - 1)
  exts := s.exts ++ (lenExtra q.lit ++ lenExtra q.code)
  lits := s.lits ++ b.extract p (p + q.lit)

/-- Serialise a parse; the second component is the position reached. -/
def emitAll (b : ByteArray) (qs : Array Seq) : Streams × Nat :=
  qs.foldl (fun (s, p) q => (s.emit b p q, p + q.lit + q.len)) ({}, 0)

/-- Payload of an LZ block for block `b` and parse `qs`. -/
def lzPayload (b : ByteArray) (qs : Array Seq) : ByteArray :=
  let (s, p) := emitAll b qs
  encodeLeaf s.toks ++ (encodeLeaf s.offs ++ (encodeLeaf s.exts ++
    encodeLeaf (s.lits ++ b.extract p b.size)))

/-- Length of the common run at `p` and `q`, at most `n`. -/
def matchLen (b : ByteArray) (p q : Nat) : (n : Nat) → Nat
  | 0 => 0
  | n + 1 => if byteAt b p = byteAt b q then matchLen b (p + 1) (q + 1) n + 1 else 0

/-- Longest encodable literal run and match. -/
abbrev maxLit : Nat := 270
abbrev maxLen : Nat := 273

def hash4 (b : ByteArray) (p size : Nat) : Nat :=
  let v := (byteAt b p).toNat + 256 * (byteAt b (p + 1)).toNat + 65536 * (byteAt b (p + 2)).toNat
    + 16777216 * (byteAt b (p + 3)).toNat
  (v * 2654435761 % 4294967296) / 65536 % size

/-- Greedy parse, one position per step. `a` is the start of the pending literals; `a > p` means
position `p` is inside the last match and is only indexed. `tbl` maps a hash to a position + 1. -/
def parseLoop (b : ByteArray) (limit : Nat) :
    (fuel p a : Nat) → Array Nat → Array Seq → Array Seq
  | 0, _, _, _, qs => qs
  | fuel + 1, p, a, tbl, qs =>
    if limit < p + minMatch then qs else
      let h := hash4 b p tbl.size
      let cand := tbl.getD h 0
      let tbl := tbl.setIfInBounds h (p + 1)
      if p < a then parseLoop b limit fuel (p + 1) a tbl qs
      else if p = a + maxLit then parseLoop b limit fuel (p + 1) p tbl (qs.push ⟨maxLit, 0, 1⟩)
      else
        let dist := p + 1 - cand
        let len :=
          if cand = 0 ∨ dist = 0 ∨ 65536 < dist then 0
          else matchLen b p (p - dist) (min maxLen (limit - p))
        if len < minMatch then parseLoop b limit fuel (p + 1) a tbl qs
        else parseLoop b limit fuel (p + 1) (p + len) tbl (qs.push ⟨p - a, len, dist⟩)

def parse (b : ByteArray) : Array Seq :=
  parseLoop b (b.size - tailMin) b.size 0 0 (Array.replicate (min 65536 (b.size + 1)) 0) #[]

/-- Smallest of LZ, rANS-only and raw. -/
def encodeBlock (b : ByteArray) : ByteArray :=
  let leaf := encodeLeaf b
  if b.size < tailMin then leaf else
    let p := lzPayload b (parse b)
    if p.size + 8 < leaf.size then chunk modeLz b.size p else leaf

/-! ## Files -/

/-- Decode chunks from offset `i` to the end of the file. -/
def decodeBlocks (a : ByteArray) (i count : Nat) (out : ByteArray) : Res (Nat × ByteArray) :=
  if a.size ≤ i then .ok (count, out) else
    match readChunk a i with
    | .error e => .error e
    | .ok c =>
      match decodeBlock c with
      | .error e => .error e
      | .ok b => decodeBlocks a (c.next i) (count + 1) (out ++ b)
termination_by a.size - i
decreasing_by simp only [Chunk.next]; omega

/-- Decode a ZPK1 file. The header's sizes are checked modulo their field widths, so the round
trip needs no size hypothesis; for real files that is plain equality. -/
def decode (a : ByteArray) : Res ByteArray := do
  if a.extract 0 4 ≠ magic then throw .badMagic
  if a.extract 4 8 ≠ version then throw .badVersion
  let origSize ← rdLE a 8 8
  let blockCount ← rdLE a 4 16
  let (count, out) ← decodeBlocks a 20 0 .empty
  if count % 2 ^ 32 = blockCount ∧ out.size % 2 ^ 64 = origSize then return out
  else throw .sizeMismatch

/-- The first `n` blocks of `input`, encoded back to back. -/
def encodeBlocks (input : ByteArray) : (n : Nat) → ByteArray
  | 0 => .empty
  | n + 1 => encodeBlocks input n ++ encodeBlock (input.extract (n * blockMax) ((n + 1) * blockMax))

def blockCount (size : Nat) : Nat := (size + (blockMax - 1)) / blockMax

/-- Encode any byte string as a ZPK1 file. -/
def encode (input : ByteArray) : ByteArray :=
  let n := blockCount input.size
  fileHeader input.size n ++ encodeBlocks input n

end ZenPack
