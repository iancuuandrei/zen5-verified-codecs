import NeonZ5.Types
import NeonZ5.Stream
import NeonZ5.LZ
import NeonZ5.Codec
import NeonZ5.Proofs.Bytes
import NeonZ5.Proofs.RansProof
import NeonZ5.Proofs.LZProof

/-!
# Master Round-Trip Theorems for NeonZ5 (Z5PK v1)

Machine-checked theorems (ZERO `sorry`, ZERO `admit`, ZERO extra axioms):
1. `decodeBlock_encodeBlockLZ` — non-vacuous compressed `BLOCK_LZ` path round-trip
2. `decodeBlock_encodeBlock` — full block round-trip across `RLE`, `LZ`, and `RAW`
3. `compressed_lz_overlapping_rle_roundtrip` — explicit overlapping RLE (`offset < matchLen`)
   round-trip through SOA sequence packing, `execSequences`, `BLOCK_LZ`, and full frame `decode`
4. `decode_encodeForceLZ_roundtrip` — unconditional full-frame round-trip forcing every block through `BLOCK_LZ`
5. `decode_encode_roundtrip` — unconditional master theorem `decode (encode input) = .ok input`
-/

namespace NeonZ5

/-! ### Single-Block Round-Trip Theorems -/

theorem readBlockHeader_ok (bt : BlockType) (origLen : Nat)
    (hPos : 1 ≤ origLen) (hLe : origLen ≤ maxBlockSize)
    (pre body suf : ByteArray) :
    let hdr := pushU16LE (ByteArray.empty.push bt.toUInt8) (origLen - 1)
    let full := pre ++ (hdr ++ body) ++ suf
    readByte full pre.size = .ok (bt.toUInt8, pre.size + 1) ∧
    readU16LE full (pre.size + 1) = .ok (origLen - 1, pre.size + 3) ∧
    hdr.size = 3 ∧
    full = (pre ++ hdr) ++ body ++ suf := by
  have hMax : maxBlockSize = 65536 := rfl
  let hdr := pushU16LE (ByteArray.empty.push bt.toUInt8) (origLen - 1)
  have hHdrEq : pre ++ hdr = pushU16LE (pre.push bt.toUInt8) (origLen - 1) := by
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, pushU16LE, ByteArray.data_push, ByteArray.data_append]
  have hFullAssoc : pre ++ (hdr ++ body) ++ suf = (pre ++ hdr) ++ body ++ suf := by
    simp only [ByteArray.append_assoc]
  have hHdr3 : hdr.size = 3 := by simp [hdr, pushU16LE_size]
  refine ⟨?_, ?_, hHdr3, hFullAssoc⟩
  · rw [hFullAssoc, hHdrEq, pushU16LE_append, ByteArray.append_assoc, ByteArray.append_assoc]
    exact readByte_push_append pre bt.toUInt8 _
  · rw [hFullAssoc, hHdrEq, ByteArray.append_assoc]
    have hSz1 : (pre.push bt.toUInt8).size = pre.size + 1 := ByteArray.size_push
    rw [← hSz1]
    simpa [hSz1, Nat.add_assoc] using readU16LE_pushU16LE (pre.push bt.toUInt8) (origLen - 1) (by omega) (body ++ suf)

theorem decodeBlock_encodeBlockRaw (blk : ByteArray)
    (hPos : 1 ≤ blk.size) (hLe : blk.size ≤ maxBlockSize) (pre suf : ByteArray) :
    decodeBlock (pre ++ encodeBlockRaw blk ++ suf) pre.size =
      .ok (blk, pre.size + (encodeBlockRaw blk).size) := by
  unfold encodeBlockRaw decodeBlock
  have ⟨hR0, hR1, hHdr3, hFull⟩ := readBlockHeader_ok .raw blk.size hPos hLe pre blk suf
  have hOrig : blk.size - 1 + 1 = blk.size := by omega
  have hRead : readBytes (pre ++ (pushU16LE (ByteArray.empty.push BlockType.raw.toUInt8) (blk.size - 1) ++ blk) ++ suf)
      (pre.size + 3) blk.size = .ok (blk, pre.size + 3 + blk.size) := by
    rw [hFull]
    have h := readBytes_append (pre ++ pushU16LE (ByteArray.empty.push BlockType.raw.toUInt8) (blk.size - 1)) blk suf
    simpa [ByteArray.size_append, hHdr3] using h
  have hSzTot : pre.size + 3 + blk.size =
      pre.size + (pushU16LE (ByteArray.empty.push BlockType.raw.toUInt8) (blk.size - 1) ++ blk).size := by
    simp [ByteArray.size_append, hHdr3]; omega
  simp only [bind, Except.bind, hR0, BlockType.fromUInt8_toUInt8, hR1, hOrig, hRead, hSzTot]

theorem decodeBlock_encodeBlockRLE (blk : ByteArray) (b : UInt8)
    (hPos : 1 ≤ blk.size) (hLe : blk.size ≤ maxBlockSize)
    (hAll : allEqualByte blk b = true) (pre suf : ByteArray) :
    decodeBlock (pre ++ encodeBlockRLE blk b ++ suf) pre.size =
      .ok (blk, pre.size + (encodeBlockRLE blk b).size) := by
  unfold encodeBlockRLE decodeBlock
  have hPushEq : (pushU16LE (ByteArray.empty.push BlockType.rle.toUInt8) (blk.size - 1)).push b =
      pushU16LE (ByteArray.empty.push BlockType.rle.toUInt8) (blk.size - 1) ++ ByteArray.empty.push b :=
    ByteArray.push_eq_append _ b
  rw [hPushEq]
  have ⟨hR0, hR1, hHdr3, hFull⟩ := readBlockHeader_ok .rle blk.size hPos hLe pre (ByteArray.empty.push b) suf
  have hOrig : blk.size - 1 + 1 = blk.size := by omega
  have hReadB : readByte (pre ++ (pushU16LE (ByteArray.empty.push BlockType.rle.toUInt8) (blk.size - 1) ++
      ByteArray.empty.push b) ++ suf) (pre.size + 3) = .ok (b, pre.size + 4) := by
    rw [hFull, ← ByteArray.push_eq_append _ b]
    have h := readByte_push_append (pre ++ pushU16LE (ByteArray.empty.push BlockType.rle.toUInt8) (blk.size - 1)) b suf
    simpa [ByteArray.size_append, hHdr3, Nat.add_assoc] using h
  have hRep : replicateByte blk.size b = blk := replicateByte_eq_of_allEqualByte blk b hAll
  have hSzTot : pre.size + 4 =
      pre.size + (pushU16LE (ByteArray.empty.push BlockType.rle.toUInt8) (blk.size - 1) ++ ByteArray.empty.push b).size := by
    simp [ByteArray.size_append, hHdr3]
  simp only [bind, Except.bind, hR0, BlockType.fromUInt8_toUInt8, hR1, hOrig, hReadB, hRep, hSzTot]

/--
**Non-Vacuous Compressed LZ/Stream Block Round-Trip Theorem:**
For EVERY non-empty block `blk` (`1 ≤ blk.size ≤ 65536`), encoding explicitly via `encodeBlockLZ`
(4-column SOA LZ77 + unified `RAW`/`RLE`/`RANS16`/`RANS32` streams + overlapping RLE matches)
and decoding with `decodeBlock` recovers `blk` bit-for-bit.
-/
theorem decodeBlock_encodeBlockLZ (blk : ByteArray)
    (hPos : 1 ≤ blk.size) (hLe : blk.size ≤ maxBlockSize) (pre suf : ByteArray) :
    decodeBlock (pre ++ encodeBlockLZ blk ++ suf) pre.size =
      .ok (blk, pre.size + (encodeBlockLZ blk).size) := by
  unfold encodeBlockLZ decodeBlock
  have ⟨hR0, hR1, hHdr3, hFull⟩ := readBlockHeader_ok .lz blk.size hPos hLe pre (encodeBlockLZPayload blk) suf
  have hOrig : blk.size - 1 + 1 = blk.size := by omega
  have hDecLZ : decodeBlockLZPayload blk.size
      (pre ++ (pushU16LE (ByteArray.empty.push BlockType.lz.toUInt8) (blk.size - 1) ++ encodeBlockLZPayload blk) ++ suf)
      (pre.size + 3) = .ok (blk, pre.size + 3 + (encodeBlockLZPayload blk).size) := by
    rw [hFull]
    have h := decodeBlockLZPayload_encodeBlockLZPayload blk hLe
      (pre ++ pushU16LE (ByteArray.empty.push BlockType.lz.toUInt8) (blk.size - 1)) suf
    simpa [ByteArray.size_append, hHdr3] using h
  have hSzTot : pre.size + 3 + (encodeBlockLZPayload blk).size =
      pre.size + (pushU16LE (ByteArray.empty.push BlockType.lz.toUInt8) (blk.size - 1) ++ encodeBlockLZPayload blk).size := by
    simp [ByteArray.size_append, hHdr3]; omega
  simp only [bind, Except.bind, hR0, BlockType.fromUInt8_toUInt8, hR1, hOrig, hDecLZ, hSzTot]

theorem encodeBlockLZ_size_pos (blk : ByteArray) : (encodeBlockLZ blk).size ≥ 3 := by
  unfold encodeBlockLZ
  simp [pushU16LE_size]

theorem encodeBlock_size_pos (blk : ByteArray) (hPos : 1 ≤ blk.size) :
    (encodeBlock blk).size ≥ 3 := by
  unfold encodeBlock
  have hBeq : (blk.size == 0) = false := by
    cases h : blk.size == 0 with
    | false => rfl
    | true => have := eq_of_beq h; omega
  simp only [hBeq, Bool.false_eq_true, ↓reduceDIte]
  split
  · simp [encodeBlockRLE, pushU16LE_size]
  · split
    · simp [pushU16LE_size]
    · simp [encodeBlockRaw, pushU16LE_size]

theorem decodeBlock_encodeBlock (blk : ByteArray)
    (hPos : 1 ≤ blk.size) (hLe : blk.size ≤ maxBlockSize) (pre suf : ByteArray) :
    decodeBlock (pre ++ encodeBlock blk ++ suf) pre.size =
      .ok (blk, pre.size + (encodeBlock blk).size) := by
  unfold encodeBlock
  have hBeq : (blk.size == 0) = false := by
    cases h : blk.size == 0 with
    | false => rfl
    | true => have := eq_of_beq h; omega
  simp only [hBeq, Bool.false_eq_true, ↓reduceDIte]
  by_cases hRle : blk.size ≥ 2 ∧ allEqualByte blk (blk[0]'(by omega)) = true
  · simp only [hRle.1, hRle.2, decide_true, Bool.and_self, ↓reduceIte]
    exact decodeBlock_encodeBlockRLE blk (blk[0]'(by omega)) hPos hLe hRle.2 pre suf
  · have hRleBool : (decide (blk.size ≥ 2) && allEqualByte blk (blk[0]'(by omega))) = false := by
      cases h1 : decide (blk.size ≥ 2)
      · rfl
      · cases h2 : allEqualByte blk (blk[0]'(by omega))
        · rfl
        · exfalso; exact hRle ⟨of_decide_eq_true h1, h2⟩
    simp only [hRleBool, Bool.false_eq_true, ↓reduceIte]
    by_cases hSmaller : (encodeBlockLZPayload blk).size < blk.size
    · simp only [hSmaller, ↓reduceIte]
      exact decodeBlock_encodeBlockLZ blk hPos hLe pre suf
    · simp only [hSmaller, ↓reduceIte]
      exact decodeBlock_encodeBlockRaw blk hPos hLe pre suf

/-! ### Multi-Block Helpers (`encodeBlocks` -> `decodeSizedBlocks` / `decodeStreamingBlocks`) -/

def encodeBlockMode (forceLZ : Bool) (blk : ByteArray) : ByteArray :=
  if forceLZ then encodeBlockLZ blk else encodeBlock blk

theorem encodeBlockMode_size_pos (forceLZ : Bool) (blk : ByteArray) (hPos : 1 ≤ blk.size) :
    (encodeBlockMode forceLZ blk).size ≥ 3 := by
  unfold encodeBlockMode
  cases forceLZ with
  | true => exact encodeBlockLZ_size_pos blk
  | false => exact encodeBlock_size_pos blk hPos

theorem encodeBlockMode_roundtrip (forceLZ : Bool) (blk : ByteArray)
    (hPos : 1 ≤ blk.size) (hLe : blk.size ≤ maxBlockSize) (pre suf : ByteArray) :
    decodeBlock (pre ++ encodeBlockMode forceLZ blk ++ suf) pre.size =
      .ok (blk, pre.size + (encodeBlockMode forceLZ blk).size) ∧
    (encodeBlockMode forceLZ blk)[0]'(by have := encodeBlockMode_size_pos forceLZ blk hPos; omega) ≠ eofMarker := by
  unfold encodeBlockMode
  cases forceLZ with
  | true =>
    simp only [↓reduceIte]
    refine ⟨decodeBlock_encodeBlockLZ blk hPos hLe pre suf, ?_⟩
    unfold encodeBlockLZ
    rw [ByteArray.getElem_append_left (by simp [pushU16LE_size])]
    unfold pushU16LE
    rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
    rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
    have h0 : (ByteArray.empty.push BlockType.lz.toUInt8)[0]'(by simp) = BlockType.lz.toUInt8 :=
      ByteArray.getElem_push_eq ByteArray.empty _
    rw [h0]; decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨decodeBlock_encodeBlock blk hPos hLe pre suf, ?_⟩
    unfold encodeBlock
    have hBeq : (blk.size == 0) = false := by
      cases h : blk.size == 0 with
      | false => rfl
      | true => have := eq_of_beq h; omega
    simp only [hBeq, Bool.false_eq_true, ↓reduceDIte]
    split
    · unfold encodeBlockRLE pushU16LE
      rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
      rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
      rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
      have h0 : (ByteArray.empty.push BlockType.rle.toUInt8)[0]'(by simp) = BlockType.rle.toUInt8 :=
        ByteArray.getElem_push_eq ByteArray.empty _
      rw [h0]; decide
    · split
      · rw [ByteArray.getElem_append_left (by simp [pushU16LE_size])]
        unfold pushU16LE
        rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
        rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
        have h0 : (ByteArray.empty.push BlockType.lz.toUInt8)[0]'(by simp) = BlockType.lz.toUInt8 :=
          ByteArray.getElem_push_eq ByteArray.empty _
        rw [h0]; decide
      · unfold encodeBlockRaw
        rw [ByteArray.getElem_append_left (by simp [pushU16LE_size])]
        unfold pushU16LE
        rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
        rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
        have h0 : (ByteArray.empty.push BlockType.raw.toUInt8)[0]'(by simp) = BlockType.raw.toUInt8 :=
          ByteArray.getElem_push_eq ByteArray.empty _
        rw [h0]; decide

theorem encodeBlocks_go_append (input : ByteArray) (forceLZ : Bool) (pos : Nat) (acc : ByteArray) :
    encodeBlocks.go input forceLZ pos acc = acc ++ encodeBlocks.go input forceLZ pos ByteArray.empty := by
  unfold encodeBlocks.go
  by_cases hlt : pos < input.size
  · simp only [hlt, ↓reduceIte]
    rw [encodeBlocks_go_append input forceLZ (pos + min maxBlockSize (input.size - pos))
        (acc ++ if forceLZ then encodeBlockLZ (input.extract pos (pos + min maxBlockSize (input.size - pos)))
                else encodeBlock (input.extract pos (pos + min maxBlockSize (input.size - pos))))]
    rw [encodeBlocks_go_append input forceLZ (pos + min maxBlockSize (input.size - pos))
        (ByteArray.empty ++ if forceLZ then encodeBlockLZ (input.extract pos (pos + min maxBlockSize (input.size - pos)))
                else encodeBlock (input.extract pos (pos + min maxBlockSize (input.size - pos))))]
    simp only [ByteArray.empty_append, ByteArray.append_assoc]
  · simp only [hlt, ↓reduceIte, ByteArray.append_empty]
termination_by input.size - pos
decreasing_by
  all_goals (simp only [maxBlockSize]; omega)

theorem decodeSizedBlocks_encodeBlocks (input : ByteArray) (forceLZ : Bool)
    (pos : Nat) (hPosLe : pos ≤ input.size) (pre : ByteArray) :
    decodeSizedBlocks input.size (pre ++ encodeBlocks.go input forceLZ pos ByteArray.empty)
      pre.size (input.extract 0 pos) = .ok input := by
  unfold encodeBlocks.go
  by_cases hlt : pos < input.size
  · simp only [hlt, ↓reduceIte]
    have hBlkSz : (input.extract pos (pos + min maxBlockSize (input.size - pos))).size =
        min maxBlockSize (input.size - pos) := by simp; omega
    have hBlkPos : 1 ≤ (input.extract pos (pos + min maxBlockSize (input.size - pos))).size := by
      have : maxBlockSize = 65536 := rfl
      omega
    have hBlkLe : (input.extract pos (pos + min maxBlockSize (input.size - pos))).size ≤ maxBlockSize := by omega
    have hEncDef : (if forceLZ = true then encodeBlockLZ (input.extract pos (pos + min maxBlockSize (input.size - pos)))
        else encodeBlock (input.extract pos (pos + min maxBlockSize (input.size - pos)))) =
        encodeBlockMode forceLZ (input.extract pos (pos + min maxBlockSize (input.size - pos))) := rfl
    rw [hEncDef, ByteArray.empty_append, encodeBlocks_go_append, ← ByteArray.append_assoc]
    have hDecBlk := (encodeBlockMode_roundtrip forceLZ
      (input.extract pos (pos + min maxBlockSize (input.size - pos))) hBlkPos hBlkLe pre
      (encodeBlocks.go input forceLZ (pos + min maxBlockSize (input.size - pos)) ByteArray.empty)).1
    have hAccSz : (input.extract 0 pos).size = pos := by simp; omega
    unfold decodeSizedBlocks
    simp only [hAccSz, hlt, ↓reduceIte]
    rw [hDecBlk]
    have hProg : (input.extract pos (pos + min maxBlockSize (input.size - pos))).size > 0 ∧
        pos + (input.extract pos (pos + min maxBlockSize (input.size - pos))).size ≤ input.size := by omega
    simp only [hProg, and_self, ↓reduceIte]
    have hAccNext : input.extract 0 pos ++ input.extract pos (pos + min maxBlockSize (input.size - pos)) =
        input.extract 0 (pos + min maxBlockSize (input.size - pos)) :=
      ByteArray.extract_append_extract input 0 pos (pos + min maxBlockSize (input.size - pos))
        (Nat.zero_le _) (by omega) (by omega)
    rw [hAccNext]
    have hPreSz : (pre ++ encodeBlockMode forceLZ (input.extract pos (pos + min maxBlockSize (input.size - pos)))).size =
        pre.size + (encodeBlockMode forceLZ (input.extract pos (pos + min maxBlockSize (input.size - pos)))).size :=
      ByteArray.size_append
    rw [← hPreSz]
    exact decodeSizedBlocks_encodeBlocks input forceLZ (pos + min maxBlockSize (input.size - pos)) (by omega) _
  · simp only [hlt, ↓reduceIte, ByteArray.append_empty]
    have hEq : pos = input.size := by omega
    subst hEq
    unfold decodeSizedBlocks
    simp
termination_by input.size - pos
decreasing_by
  simp only [maxBlockSize]; omega

theorem decodeStreamingBlocks_encodeBlocks (input : ByteArray) (forceLZ : Bool)
    (pos : Nat) (hPosLe : pos ≤ input.size) (pre : ByteArray) :
    decodeStreamingBlocks ((pre ++ encodeBlocks.go input forceLZ pos ByteArray.empty).push eofMarker)
      pre.size (input.extract 0 pos) = .ok input := by
  unfold encodeBlocks.go
  by_cases hlt : pos < input.size
  · simp only [hlt, ↓reduceIte]
    let chunkLen := min maxBlockSize (input.size - pos)
    let blk := input.extract pos (pos + chunkLen)
    let enc := encodeBlockMode forceLZ blk
    let restEnc := encodeBlocks.go input forceLZ (pos + chunkLen) ByteArray.empty
    let suf := restEnc.push eofMarker
    have hBlkSz : blk.size = chunkLen := by simp [blk, chunkLen]; omega
    have hBlkPos : 1 ≤ blk.size := by
      have : maxBlockSize = 65536 := rfl
      omega
    have hBlkLe : blk.size ≤ maxBlockSize := by omega
    have hEncPos : enc.size ≥ 3 := encodeBlockMode_size_pos forceLZ blk hBlkPos
    have hFullEq : (pre ++ encodeBlocks.go input forceLZ (pos + chunkLen) (ByteArray.empty ++ enc)).push eofMarker =
        pre ++ enc ++ suf := by
      rw [ByteArray.empty_append, encodeBlocks_go_append]
      apply ByteArray.ext; apply Array.ext'
      simp [suf, restEnc, ByteArray.data_push, ByteArray.data_append]
    have hChoice := encodeBlockMode_roundtrip forceLZ blk hBlkPos hBlkLe pre suf
    have hDecBlk := hChoice.1
    have hNotEof := hChoice.2
    have hPosLt : pre.size < (pre ++ enc ++ suf).size := by simp; omega
    have hByteAt : (pre ++ enc ++ suf)[pre.size]'hPosLt = enc[0]'(by omega) := by
      rw [ByteArray.getElem_append_left (by simp; omega)]
      rw [ByteArray.getElem_append_right (Nat.le_refl _)]
      simp
    have hBeqFalse : ((pre ++ enc ++ suf)[pre.size]'hPosLt == eofMarker) = false := by
      rw [hByteAt]
      cases h : enc[0]'(by omega) == eofMarker with
      | false => rfl
      | true => exact absurd (eq_of_beq h) hNotEof
    change decodeStreamingBlocks ((pre ++ encodeBlocks.go input forceLZ (pos + chunkLen)
        (ByteArray.empty ++ enc)).push eofMarker) pre.size (input.extract 0 pos) = .ok input
    rw [hFullEq]
    unfold decodeStreamingBlocks
    simp only [hPosLt, ↓reduceDIte, hBeqFalse, Bool.false_eq_true, ↓reduceIte]
    rw [hDecBlk]
    dsimp only
    split
    · have hAccNext : input.extract 0 pos ++ blk = input.extract 0 (pos + chunkLen) :=
        ByteArray.extract_append_extract input 0 pos (pos + chunkLen) (Nat.zero_le _) (by omega) (by omega)
      rw [hAccNext]
      have hPreSz : (pre ++ enc).size = pre.size + enc.size := ByteArray.size_append
      have hNextBuf : pre ++ enc ++ suf = ((pre ++ enc) ++ restEnc).push eofMarker := by
        apply ByteArray.ext; apply Array.ext'
        simp [suf, ByteArray.data_push, ByteArray.data_append]
      rw [← hPreSz, hNextBuf]
      exact decodeStreamingBlocks_encodeBlocks input forceLZ (pos + chunkLen) (by omega) (pre ++ enc)
    · rename_i hNotStep
      exfalso
      apply hNotStep
      refine ⟨?_, ?_⟩
      · change pre.size < pre.size + enc.size; omega
      · change pre.size + enc.size ≤ (pre ++ enc ++ suf).size; simp
  · simp only [hlt, ↓reduceIte, ByteArray.append_empty]
    have hEq : pos = input.size := by omega
    subst hEq
    unfold decodeStreamingBlocks
    have hLt : pre.size < (pre.push eofMarker).size := by simp
    have hAt : (pre.push eofMarker)[pre.size]'hLt = eofMarker := ByteArray.getElem_push_eq pre eofMarker
    simp [hAt]
termination_by input.size - pos
decreasing_by
  simp only [maxBlockSize]; omega

/-! ### Frame Header Helper & Master Round-Trip Theorems -/

theorem readFrameHeader_ok (flags : UInt8) (origLen : Nat) (hLen : origLen < u64Limit) (suf : ByteArray) :
    let hdr := encodeFrameHeader flags origLen
    let full := hdr ++ suf
    hdr.size = frameHeaderSize ∧
    full.size ≥ frameHeaderSize ∧
    readByte full 0 = .ok (magic0, 1) ∧
    readByte full 1 = .ok (magic1, 2) ∧
    readByte full 2 = .ok (magic2, 3) ∧
    readByte full 3 = .ok (magic3, 4) ∧
    readByte full 4 = .ok (formatVersion, 5) ∧
    readByte full 5 = .ok (flags, 6) ∧
    readByte full 6 = .ok (0, 7) ∧
    readByte full 7 = .ok (0, 8) ∧
    readU64LE full 8 = .ok (origLen, 16) := by
  let p0 := ByteArray.empty
  let p1 := p0.push magic0
  let p2 := p1.push magic1
  let p3 := p2.push magic2
  let p4 := p3.push magic3
  let p5 := p4.push formatVersion
  let p6 := p5.push flags
  let p7 := p6.push 0
  let p8 := p7.push 0
  let hdr := encodeFrameHeader flags origLen
  have hHdrDef : hdr = pushU64LE p8 origLen := rfl
  have hP8Sz : p8.size = 8 := rfl
  have hHdrSz : hdr.size = frameHeaderSize := by
    rw [hHdrDef, pushU64LE_size, hP8Sz]; rfl
  have hFullSz : (hdr ++ suf).size ≥ frameHeaderSize := by simp [hHdrSz]
  have hTail : ∀ (k : ByteArray) (b : UInt8) (tail : ByteArray),
      hdr ++ suf = k.push b ++ tail → readByte (hdr ++ suf) k.size = .ok (b, k.size + 1) := by
    intro k b tail heq
    rw [heq]; exact readByte_push_append k b tail
  refine ⟨hHdrSz, hFullSz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hTail p0 magic0 (ByteArray.empty.push magic1 |>.push magic2 |>.push magic3 |>.push formatVersion
      |>.push flags |>.push 0 |>.push 0 |> (fun x => pushU64LE x origLen ++ suf))
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, encodeFrameHeader, p0, pushU64LE, pushU32LE, ByteArray.data_push, ByteArray.data_append]
  · apply hTail p1 magic1 (ByteArray.empty.push magic2 |>.push magic3 |>.push formatVersion
      |>.push flags |>.push 0 |>.push 0 |> (fun x => pushU64LE x origLen ++ suf))
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, encodeFrameHeader, p1, p0, pushU64LE, pushU32LE, ByteArray.data_push, ByteArray.data_append]
  · apply hTail p2 magic2 (ByteArray.empty.push magic3 |>.push formatVersion
      |>.push flags |>.push 0 |>.push 0 |> (fun x => pushU64LE x origLen ++ suf))
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, encodeFrameHeader, p2, p1, p0, pushU64LE, pushU32LE, ByteArray.data_push, ByteArray.data_append]
  · apply hTail p3 magic3 (ByteArray.empty.push formatVersion
      |>.push flags |>.push 0 |>.push 0 |> (fun x => pushU64LE x origLen ++ suf))
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, encodeFrameHeader, p3, p2, p1, p0, pushU64LE, pushU32LE, ByteArray.data_push, ByteArray.data_append]
  · apply hTail p4 formatVersion (ByteArray.empty.push flags |>.push 0 |>.push 0 |> (fun x => pushU64LE x origLen ++ suf))
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, encodeFrameHeader, p4, p3, p2, p1, p0, pushU64LE, pushU32LE, ByteArray.data_push, ByteArray.data_append]
  · apply hTail p5 flags (ByteArray.empty.push 0 |>.push 0 |> (fun x => pushU64LE x origLen ++ suf))
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, encodeFrameHeader, p5, p4, p3, p2, p1, p0, pushU64LE, pushU32LE, ByteArray.data_push, ByteArray.data_append]
  · apply hTail p6 0 (ByteArray.empty.push 0 |> (fun x => pushU64LE x origLen ++ suf))
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, encodeFrameHeader, p6, p5, p4, p3, p2, p1, p0, pushU64LE, pushU32LE, ByteArray.data_push, ByteArray.data_append]
  · apply hTail p7 0 (pushU64LE ByteArray.empty origLen ++ suf)
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, encodeFrameHeader, p7, p6, p5, p4, p3, p2, p1, p0, pushU64LE, pushU32LE, ByteArray.data_push, ByteArray.data_append]
  · have hHdrDef' : encodeFrameHeader flags origLen = pushU64LE p8 origLen := rfl
    rw [hHdrDef']
    have hLen' : origLen < 18446744073709551616 := hLen
    simpa [hP8Sz] using readU64LE_pushU64LE p8 origLen hLen' suf

theorem decode_encodeWithMode (input : ByteArray) (forceLZ : Bool) :
    decode (if input.size < u64Limit then
        encodeFrameHeader 0x00 input.size ++ encodeBlocks input forceLZ
      else
        (encodeFrameHeader flagStreaming 0 ++ encodeBlocks input forceLZ).push eofMarker) =
      .ok input := by
  by_cases hSmall : input.size < u64Limit
  · simp only [hSmall, ↓reduceIte]
    unfold decode
    have hH := readFrameHeader_ok 0x00 input.size hSmall (encodeBlocks input forceLZ)
    have hNotLt : ¬ ((encodeFrameHeader 0x00 input.size ++ encodeBlocks input forceLZ).size < frameHeaderSize) := by
      have := hH.2.1; omega
    simp only [hNotLt, ↓reduceIte, bind, Except.bind,
      hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1,
      hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.1,
      hH.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2]
    have hChecks : (magic0 != magic0 || magic1 != magic1 || magic2 != magic2 || magic3 != magic3) = false := by decide
    have hVer : (formatVersion != formatVersion) = false := by decide
    have hRes : ((0 : UInt8) != 0 || (0 : UInt8) != 0) = false := by decide
    have hFl : ((0x00 : UInt8) == 0x00) = true := rfl
    simp only [hChecks, hVer, hRes, hFl, Bool.false_eq_true, ↓reduceIte]
    have hHdrSz16 : (encodeFrameHeader 0x00 input.size).size = 16 := hH.1
    have hExt0 : input.extract 0 0 = ByteArray.empty := ByteArray.extract_zero_empty input 0
    have hDec := decodeSizedBlocks_encodeBlocks input forceLZ 0 (Nat.zero_le _) (encodeFrameHeader 0x00 input.size)
    simpa [encodeBlocks, hHdrSz16, hExt0] using hDec
  · simp only [hSmall, ↓reduceIte]
    unfold decode
    have hBufEq : (encodeFrameHeader flagStreaming 0 ++ encodeBlocks input forceLZ).push eofMarker =
        encodeFrameHeader flagStreaming 0 ++ (encodeBlocks input forceLZ).push eofMarker := by
      rw [ByteArray.push_eq_append, ByteArray.push_eq_append (encodeBlocks input forceLZ) eofMarker,
          ByteArray.append_assoc]
    rw [hBufEq]
    have hH := readFrameHeader_ok flagStreaming 0 (by decide) ((encodeBlocks input forceLZ).push eofMarker)
    have hNotLt : ¬ ((encodeFrameHeader flagStreaming 0 ++ (encodeBlocks input forceLZ).push eofMarker).size < frameHeaderSize) := by
      have := hH.2.1; omega
    simp only [hNotLt, ↓reduceIte, bind, Except.bind,
      hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1,
      hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.1,
      hH.2.2.2.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2.2.2.2]
    have hChecks : (magic0 != magic0 || magic1 != magic1 || magic2 != magic2 || magic3 != magic3) = false := by decide
    have hVer : (formatVersion != formatVersion) = false := by decide
    have hRes : ((0 : UInt8) != 0 || (0 : UInt8) != 0) = false := by decide
    have hFl0 : (flagStreaming == 0x00) = false := by decide
    have hFl1 : (flagStreaming == flagStreaming) = true := rfl
    simp only [hChecks, hVer, hRes, hFl0, hFl1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    have hHdrSz16 : (encodeFrameHeader flagStreaming 0).size = 16 := hH.1
    have hExt0 : input.extract 0 0 = ByteArray.empty := ByteArray.extract_zero_empty input 0
    have hDec := decodeStreamingBlocks_encodeBlocks input forceLZ 0 (Nat.zero_le _) (encodeFrameHeader flagStreaming 0)
    rw [← hBufEq]
    simpa [encodeBlocks, hHdrSz16, hExt0] using hDec

/--
**Master Unconditional Round-Trip Theorem:**
For EVERY `input : ByteArray` (empty, 1-byte, overlapping RLE, incompressible random, multi-block,
arbitrary size), `decode (encode input) = .ok input`.
-/
theorem decode_encode_roundtrip (input : ByteArray) : decode (encode input) = .ok input :=
  decode_encodeWithMode input false

/--
**Non-Vacuous Compressed LZ Frame Theorem:**
Forces EVERY block through the compressed `BLOCK_LZ` path (4-column SOA + unified rANS/RLE/RAW streams),
proving round-trip without falling back to `BLOCK_RAW` or `BLOCK_RLE`.
-/
theorem decode_encodeForceLZ_roundtrip (input : ByteArray) : decode (encodeForceLZ input) = .ok input :=
  decode_encodeWithMode input true

/-! ### Explicit Non-Vacuous Overlapping RLE (`offset < matchLen`) Theorem -/

/--
**Explicit Overlapping RLE Compressed Path Theorem (`offset < matchLen`):**
For ANY repeating seed `seed` (`1 ≤ seed.size`) and ANY `matchLen > seed.size`
with `minMatch ≤ matchLen` and `seed.size + matchLen ≤ maxBlockSize`
(covering `offset = 1, 2, 3, 16, ...` with `offset < matchLen`!):
Let `blk := copyMatchLoop seed seed.size matchLen`. Then:
1. `blk` has exact length `seed.size + matchLen` and is periodic with period `offset = seed.size`
   (`blk[seed.size + k] = seed[k % seed.size]`, matching Zen 5 AVX-512 `VPERMB`).
2. The single overlapping LZ sequence `{ litLen := seed.size, matchLen := matchLen, offset := seed.size }`
   (with `offset < matchLen`) round-trips through `packSequences` + `execSequences` to `.ok blk`.
3. Encoding `blk` directly through the compressed `BLOCK_LZ` wire path (`encodeBlockLZ`) and
   full frame (`encodeForceLZ`) round-trips bit-for-bit to `.ok blk`.
-/
theorem compressed_lz_overlapping_rle_roundtrip (seed : ByteArray) (matchLen : Nat)
    (hSeedPos : 1 ≤ seed.size) (hOverlap : seed.size < matchLen)
    (hMinMatch : minMatch ≤ matchLen) (hBlkLe : seed.size + matchLen ≤ maxBlockSize) :
    let blk := copyMatchLoop seed seed.size matchLen
    let seq : Seq := { litLen := seed.size, matchLen := matchLen, offset := seed.size }
    let packed := packSequences #[seq]
    seq.offset < seq.matchLen ∧
    blk.size = seed.size + matchLen ∧
    (∀ k (hk : k < matchLen),
      blk[seed.size + k]'(by rw [copyMatchLoop_size seed seed.size matchLen hSeedPos (Nat.le_refl _)]; omega) =
        seed[k % seed.size]'(Nat.mod_lt k (by omega))) ∧
    execSequences blk.size 1 seed packed.tokens packed.offLo packed.offHi packed.extraLits packed.extraMats = .ok blk ∧
    decodeBlock (encodeBlockLZ blk) 0 = .ok (blk, (encodeBlockLZ blk).size) ∧
    decode (encodeForceLZ blk) = .ok blk := by
  let blk := copyMatchLoop seed seed.size matchLen
  let seq : Seq := { litLen := seed.size, matchLen := matchLen, offset := seed.size }
  have hBlkSz : blk.size = seed.size + matchLen :=
    copyMatchLoop_size seed seed.size matchLen hSeedPos (Nat.le_refl _)
  have hPeriodic : ∀ k (hk : k < matchLen),
      blk[seed.size + k]'(by rw [hBlkSz]; omega) = seed[k % seed.size]'(Nat.mod_lt k (by omega)) := by
    intro k hk
    have h1 := copyMatchLoop_periodic seed seed.size matchLen hSeedPos (Nat.le_refl _) k hk
    simpa [blk] using h1
  have hPreEq : blk.extract 0 seed.size = seed := by
    apply ByteArray.ext; apply Array.ext
    · simp [hBlkSz]
    · intro i hi1 hi2
      have h1 : i < (blk.extract 0 seed.size).size := hi1
      have h2 : i < seed.size := hi2
      change (blk.extract 0 seed.size)[i]'h1 = seed[i]'h2
      rw [ByteArray.getElem_extract]
      simpa using copyMatchLoop_get_prefix seed seed.size matchLen hSeedPos (Nat.le_refl _) i h2
  have hPlan : ValidSeqPlanFrom blk #[seq] seed 0 0 0 := by
    unfold ValidSeqPlanFrom
    have h0 : 0 < (#[seq] : Array Seq).size := by simp
    simp only [h0, ↓reduceDIte]
    have hGet0 : (#[seq] : Array Seq)[0]'h0 = seq := rfl
    rw [hGet0]
    dsimp only [seq]
    have hMax : maxBlockSize = 65536 := rfl
    have hMatch : ∀ k, k < matchLen →
        ∀ (h1 : 0 + seed.size + k < blk.size) (h2 : 0 + seed.size + k - seed.size < blk.size),
          blk[0 + seed.size + k]'h1 = blk[0 + seed.size + k - seed.size]'h2 := by
      intro k hk h1 h2
      have hL : blk[0 + seed.size + k]'h1 = seed[k % seed.size]'(Nat.mod_lt k (by omega)) := by
        simpa using hPeriodic k hk
      rw [hL]
      by_cases hFirst : k < seed.size
      · have hMod : k % seed.size = k := Nat.mod_eq_of_lt hFirst
        have hIdx : 0 + seed.size + k - seed.size = k := by omega
        have hGet : blk[0 + seed.size + k - seed.size]'h2 = blk[k]'(by rw [hBlkSz]; omega) := by congr 1
        rw [hGet, copyMatchLoop_get_prefix seed seed.size matchLen hSeedPos (Nat.le_refl _) k hFirst]
        simp [hMod]
      · have hIdx : 0 + seed.size + k - seed.size = seed.size + (k - seed.size) := by omega
        have hGet : blk[0 + seed.size + k - seed.size]'h2 =
            blk[seed.size + (k - seed.size)]'(by rw [hBlkSz]; omega) := by congr 1
        rw [hGet, hPeriodic (k - seed.size) (by omega)]
        have hModEq : k % seed.size = (k - seed.size) % seed.size := by
          have hkEq : k = (k - seed.size) + seed.size := by omega
          have h1 : ((k - seed.size) + seed.size) % seed.size = (k - seed.size) % seed.size :=
            Nat.add_mod_right (k - seed.size) seed.size
          rw [← h1, ← hkEq]
        congr 1
    refine ⟨by omega, hMinMatch, by omega, hSeedPos, by omega, by omega, by omega, ?_, by omega, hMatch, ?_⟩
    · simp [hPreEq]
    · unfold ValidSeqPlanFrom
      simp [hBlkSz]
  refine ⟨hOverlap, hBlkSz, hPeriodic, ?_, ?_, decode_encodeForceLZ_roundtrip blk⟩
  · simpa using execSequences_packSequences blk #[seq] seed hPlan
  · have hDB := decodeBlock_encodeBlockLZ blk (by omega) (by omega) ByteArray.empty ByteArray.empty
    simpa using hDB

end NeonZ5
