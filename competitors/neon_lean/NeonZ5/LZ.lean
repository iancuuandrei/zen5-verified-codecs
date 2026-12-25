import NeonZ5.Types
import NeonZ5.Stream

/-!
# NeonZ5 4-Column SOA LZ77 Engine (`BLOCK_LZ`)

Implements:
- Fast hash-table + explicit short-RLE (`offset = 1, 2, 3, 4`) LZ77 tokenizer
- Structure-of-Arrays (SOA) sequence packer (`tokens`, `off_lo`, `off_hi`, `extra_lits`, `extra_mats`)
- Total, bounds-checked sequence executor supporting arbitrary overlapping RLE matches (`offset < match_len`)
- `encodeBlockLZPayload` / `decodeBlockLZPayload` composing SOA LZ77 with the unified `Stream` codec
-/

namespace NeonZ5

/-- A single LZ77 copy command: emit `litLen` literal bytes, then copy `matchLen` bytes from `offset`. -/
structure Seq where
  litLen   : Nat
  matchLen : Nat
  offset   : Nat
  deriving Repr, DecidableEq

/-- Hash 3 bytes into a 12-bit table slot (`0..4095`). -/
def hash3 (b0 b1 b2 : UInt8) : Nat :=
  let v : Nat := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat
  ((v * 2654435761) / 1048576) % 4096

/--
Count matching bytes at `pos` against `pos - offset` up to `maxLen`.
Works identically for overlapping matches (`offset < matchLen`), where `blk[pos + k] == blk[pos + k - offset]`
verifies periodic RLE repetition byte-by-byte.
-/
def matchLenAt (blk : ByteArray) (pos offset maxLen : Nat) : Nat :=
  go 0
where
  go (k : Nat) : Nat :=
    if hk : k < maxLen then
      if h1 : pos + k < blk.size then
        if h2 : pos + k - offset < blk.size then
          if blk[pos + k] == blk[pos + k - offset] then
            go (k + 1)
          else k
        else k
      else k
    else k
  termination_by maxLen - k

/-- Try a candidate match offset and keep it if it improves on `(bestOff, bestMl)`. -/
def tryCandidate (blk : ByteArray) (pos candOff bestOff bestMl : Nat) : Nat × Nat :=
  if 1 ≤ candOff ∧ candOff ≤ pos ∧ candOff < maxBlockSize then
    let ml := matchLenAt blk pos candOff (blk.size - pos)
    if ml > bestMl then (candOff, ml) else (bestOff, bestMl)
  else
    (bestOff, bestMl)

/--
Find the best match at `pos` using:
1. 12-bit hash-table lookup (catches arbitrary long-distance and medium-period matches like `offset = 16`),
2. Direct short-RLE probes `offset ∈ {1, 2, 3, 4}` (guarantees optimal overlapping RLE even under hash collisions).
-/
def findBestMatch (blk : ByteArray) (pos : Nat) (ht : Array Nat) (hHt : ht.size = 4096)
    (hPos3 : pos + 3 ≤ blk.size) : Nat × Nat × { a : Array Nat // a.size = 4096 } :=
  let b0 := blk[pos]'(by omega)
  let b1 := blk[pos + 1]'(by omega)
  let b2 := blk[pos + 2]'(by omega)
  let h := hash3 b0 b1 b2
  have hSlot : h < ht.size := by
    have : h < 4096 := Nat.mod_lt _ (by decide)
    omega
  let stored := ht[h]'hSlot
  let ht' := ht.set h (pos + 1) hSlot
  let (bestOff, bestMl) :=
    if stored > 0 ∧ stored - 1 < pos then
      tryCandidate blk pos (pos - (stored - 1)) 0 0
    else
      (0, 0)
  let (bestOff, bestMl) := tryCandidate blk pos 1 bestOff bestMl
  let (bestOff, bestMl) := tryCandidate blk pos 2 bestOff bestMl
  let (bestOff, bestMl) := tryCandidate blk pos 3 bestOff bestMl
  let (bestOff, bestMl) := tryCandidate blk pos 4 bestOff bestMl
  (bestOff, bestMl, ⟨ht', by simp [ht', hHt]⟩)

/--
Tokenize a block `blk` into `(seqs, literals)`.
Accepts matches with `matchLen ≥ 4`, or `matchLen = 3` when `offset < 256` (1-byte high-offset zero).
-/
def lzTokenize (blk : ByteArray) : Array Seq × ByteArray :=
  go 0 0 (Array.replicate 4096 0) (by simp) #[] ByteArray.empty
where
  go (anchor pos : Nat) (ht : Array Nat) (hHt : ht.size = 4096)
      (seqs : Array Seq) (lits : ByteArray) : Array Seq × ByteArray :=
    if hPos3 : pos + 3 ≤ blk.size then
      let (bestOff, bestMl, ⟨ht', hHt'⟩) := findBestMatch blk pos ht hHt hPos3
      if hGood : (bestMl ≥ 4 ∨ (bestMl ≥ 3 ∧ bestOff < 256)) ∧ 1 ≤ bestOff ∧ bestOff ≤ pos ∧ pos + bestMl ≤ blk.size then
        let newLits := blk.extract anchor pos
        let seq : Seq := { litLen := pos - anchor, matchLen := bestMl, offset := bestOff }
        let nextPos := pos + bestMl
        go nextPos nextPos ht' hHt' (seqs.push seq) (lits ++ newLits)
      else
        go anchor (pos + 1) ht' hHt' seqs lits
    else
      let tailLits := blk.extract anchor blk.size
      (seqs, lits ++ tailLits)
  termination_by blk.size - pos

/-! ### SOA Sequence Packing -/

/-- Packed 4-column SOA sequence streams plus bounded extra-length streams. -/
structure PackedSeqs where
  tokens    : ByteArray
  offLo     : ByteArray
  offHi     : ByteArray
  extraLits : ByteArray
  extraMats : ByteArray

/-- Pack an `Array Seq` into columnar arrays `(tokens, offLo, offHi, extraLits, extraMats)`. -/
def packSequences (seqs : Array Seq) : PackedSeqs :=
  go 0 ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty
where
  go (i : Nat) (toks offLo offHi exL exM : ByteArray) : PackedSeqs :=
    if h : i < seqs.size then
      let s := seqs[i]
      let litCode := min s.litLen 15
      let matCode := min (s.matchLen - minMatch) 15
      let tokByte := UInt8.ofNat (litCode * 16 + matCode)
      let loByte := UInt8.ofNat (s.offset % 256)
      let hiByte := UInt8.ofNat ((s.offset / 256) % 256)
      let exL' := if s.litLen ≥ 15 then pushExtraU16 exL (s.litLen - 15) else exL
      let exM' := if s.matchLen ≥ 18 then pushExtraU16 exM (s.matchLen - 18) else exM
      go (i + 1) (toks.push tokByte) (offLo.push loByte) (offHi.push hiByte) exL' exM'
    else
      { tokens := toks, offLo := offLo, offHi := offHi, extraLits := exL, extraMats := exM }
  termination_by seqs.size - i

/-! ### Overlapping RLE Match Copy & Total Sequence Execution -/

/--
Tail-recursive byte-by-byte match copy supporting arbitrary overlap (`offset < matchLen`).
Mathematically equivalent to Zen 5 AVX-512 `VPERMB` periodic expansion for `1 ≤ offset < 64`
and 32B/64B wild-copy for `offset ≥ 64`.
-/
def copyMatchLoop (dst : ByteArray) (offset : Nat) : Nat → ByteArray
  | 0 => dst
  | k + 1 =>
    if h : dst.size - offset < dst.size then
      copyMatchLoop (dst.push (dst[dst.size - offset]'h)) offset k
    else
      dst

/-- Bounds-checked overlapping match copy. -/
def copyMatch (dst : ByteArray) (offset matchLen : Nat) : Except DecodeError ByteArray :=
  if offset == 0 || offset > dst.size then
    .error .invalidOffset
  else
    .ok (copyMatchLoop dst offset matchLen)

/--
Total sequence executor for `BLOCK_LZ`.
Validates every literal slice, extra-length varint, match offset, and final block length.
-/
def execSequences (blockOrigLen numSeqs : Nat)
    (literals tokens offLo offHi extraLits extraMats : ByteArray) :
    Except DecodeError ByteArray :=
  if tokens.size != numSeqs || offLo.size != numSeqs || offHi.size != numSeqs then
    .error .blockLengthMismatch
  else
    go 0 0 0 0 ByteArray.empty
where
  go (i litPos epLit epMat : Nat) (dst : ByteArray) : Except DecodeError ByteArray :=
    if i < numSeqs then
      if hTok : i < tokens.size then
        if hLo : i < offLo.size then
          if hHi : i < offHi.size then
            let tok := tokens[i]'hTok
            let litCode := tok.toNat / 16
            let matCode := tok.toNat % 16
            let resLit : Except DecodeError (Nat × Nat) :=
              if litCode < 15 then .ok (litCode, epLit)
              else
                match readExtraU16 extraLits epLit with
                | .ok (ex, epLit') => .ok (15 + ex, epLit')
                | .error e => .error e
            match resLit with
            | .error e => .error e
            | .ok (litLen, epLit') =>
              let resMat : Except DecodeError (Nat × Nat) :=
                if matCode < 15 then .ok (matCode + minMatch, epMat)
                else
                  match readExtraU16 extraMats epMat with
                  | .ok (ex, epMat') => .ok (18 + ex, epMat')
                  | .error e => .error e
              match resMat with
              | .error e => .error e
              | .ok (matchLen, epMat') =>
                let offset := (offLo[i]'hLo).toNat + 256 * (offHi[i]'hHi).toNat
                if litPos + litLen ≤ literals.size then
                  if dst.size + litLen ≤ blockOrigLen then
                    let dst1 := dst ++ literals.extract litPos (litPos + litLen)
                    if offset == 0 || offset > dst1.size then
                      .error .invalidOffset
                    else if dst1.size + matchLen ≤ blockOrigLen then
                      let dst2 := copyMatchLoop dst1 offset matchLen
                      go (i + 1) (litPos + litLen) epLit' epMat' dst2
                    else
                      .error .matchOutOfBounds
                  else
                    .error .literalOutOfBounds
                else
                  .error .literalOutOfBounds
          else .error .blockLengthMismatch
        else .error .blockLengthMismatch
      else .error .blockLengthMismatch
    else
      if epLit != extraLits.size || epMat != extraMats.size then
        .error .extraStreamMismatch
      else if litPos ≤ literals.size then
        let tailLen := literals.size - litPos
        if dst.size + tailLen == blockOrigLen then
          .ok (dst ++ literals.extract litPos literals.size)
        else
          .error .blockLengthMismatch
      else
        .error .literalOutOfBounds
  termination_by numSeqs - i

/-! ### Complete `BLOCK_LZ` Payload Encode & Decode -/

/-- Encode a single block (`1 ≤ blk.size ≤ 65536`) into a `BLOCK_LZ` payload (excluding the 3-byte block header). -/
def encodeBlockLZPayload (blk : ByteArray) : ByteArray :=
  let (seqs, lits) := lzTokenize blk
  let packed := packSequences seqs
  let (mLit, sLit) := encodeStream lits
  let (mTok, sTok) := encodeStream packed.tokens
  let (mLo,  sLo)  := encodeStream packed.offLo
  let (mHi,  sHi)  := encodeStream packed.offHi
  let modesByte := packStreamModes mLit mTok mLo mHi
  let hdr := ByteArray.empty.push modesByte
    |> (fun b => pushU16LE b seqs.size)
    |> (fun b => pushU32LE b lits.size)
    |> (fun b => pushU32LE b packed.extraLits.size)
    |> (fun b => pushU32LE b packed.extraMats.size)
  hdr ++ sLit ++ sTok ++ sLo ++ sHi ++ packed.extraLits ++ packed.extraMats

/-- Decode a `BLOCK_LZ` payload of expected uncompressed length `blockOrigLen` starting at `pos`. -/
def decodeBlockLZPayload (blockOrigLen : Nat) (src : ByteArray) (pos : Nat) :
    Except DecodeError (ByteArray × Nat) := do
  let (modesByte, pos1) ← readByte src pos
  let (mLit, mTok, mLo, mHi) := unpackStreamModes modesByte
  let (numSeqs, pos2) ← readU16LE src pos1
  let (litTotalLen, pos3) ← readU32LE src pos2
  let (extraLitBytes, pos4) ← readU32LE src pos3
  let (extraMatBytes, pos5) ← readU32LE src pos4
  if litTotalLen > blockOrigLen then
    .error .invalidLitLength
  else
    let (literals, pos6) ← decodeStream mLit litTotalLen src pos5
    let (tokens, pos7) ← decodeStream mTok numSeqs src pos6
    let (offLo, pos8) ← decodeStream mLo numSeqs src pos7
    let (offHi, pos9) ← decodeStream mHi numSeqs src pos8
    let (extraLits, pos10) ← readBytes src pos9 extraLitBytes
    let (extraMats, pos11) ← readBytes src pos10 extraMatBytes
    let out ← execSequences blockOrigLen numSeqs literals tokens offLo offHi extraLits extraMats
    .ok (out, pos11)

end NeonZ5
