import NeonZ5.Types
import NeonZ5.Stream
import NeonZ5.LZ
import NeonZ5.Proofs.Bytes
import NeonZ5.Proofs.RansProof

/-!
# Formal Proof of 4-Column SOA LZ77 (`BLOCK_LZ`) & Overlapping RLE Periodicity

Machine-checked proofs (zero `sorry`, zero extra axioms):
1. Overlapping match copy `VPERMB` periodicity theorem (`copyMatchLoop_periodic`):
   for ANY `1 ≤ offset ≤ dst.size` (including `offset < matchLen`!),
   `(copyMatchLoop dst offset matchLen)[dst.size + k] = dst[dst.size - offset + k % offset]`.
2. LZ77 match soundness (`copyMatchLoop_eq_extract`, `matchLenAt_spec`, `findBestMatch_spec`).
3. General `ValidSeqPlan` round-trip through `packSequences` + `execSequences` (`execSequences_packSequences`).
4. `lzTokenize` soundness (`lzTokenize_valid`).
5. Full `BLOCK_LZ` compressed payload round-trip (`decodeBlockLZPayload_encodeBlockLZPayload`).
-/

namespace NeonZ5

/-! ### Part A: Overlapping RLE Match Copy (`copyMatchLoop`) & Zen 5 `VPERMB` Periodicity -/

theorem copyMatchLoop_size (dst : ByteArray) (offset matchLen : Nat)
    (hOffPos : 1 ≤ offset) (hOffLe : offset ≤ dst.size) :
    (copyMatchLoop dst offset matchLen).size = dst.size + matchLen := by
  induction matchLen generalizing dst with
  | zero => simp [copyMatchLoop]
  | succ k ih =>
    unfold copyMatchLoop
    have hlt : dst.size - offset < dst.size := by omega
    simp only [hlt, ↓reduceDIte]
    rw [ih (dst.push (dst[dst.size - offset]'hlt)) (by simp; omega)]
    simp; omega

theorem copyMatchLoop_get_prefix (dst : ByteArray) (offset matchLen : Nat)
    (hOffPos : 1 ≤ offset) (hOffLe : offset ≤ dst.size)
    (j : Nat) (hj : j < dst.size) :
    (copyMatchLoop dst offset matchLen)[j]'(by rw [copyMatchLoop_size dst offset matchLen hOffPos hOffLe]; omega) =
      dst[j]'hj := by
  induction matchLen generalizing dst with
  | zero => rfl
  | succ k ih =>
    unfold copyMatchLoop
    have hlt : dst.size - offset < dst.size := by omega
    simp only [hlt, ↓reduceDIte]
    have hj' : j < (dst.push (dst[dst.size - offset]'hlt)).size := by simp; omega
    rw [ih (dst.push (dst[dst.size - offset]'hlt)) (by simp; omega) hj']
    exact ByteArray.getElem_push_lt dst _ j hj

/--
**Zen 5 AVX-512 `VPERMB` Equivalence Theorem (Overlapping RLE Periodicity):**
For ANY `1 ≤ offset ≤ dst.size` and ANY `matchLen` (specifically including `offset < matchLen`),
byte `dst.size + k` written by `copyMatchLoop dst offset matchLen` equals
`dst[dst.size - offset + k % offset]`.
-/
theorem copyMatchLoop_periodic (dst : ByteArray) (offset matchLen : Nat)
    (hOffPos : 1 ≤ offset) (hOffLe : offset ≤ dst.size)
    (k : Nat) (hk : k < matchLen) :
    (copyMatchLoop dst offset matchLen)[dst.size + k]'(by
      rw [copyMatchLoop_size dst offset matchLen hOffPos hOffLe]; omega) =
      dst[dst.size - offset + k % offset]'(by
        have := Nat.mod_lt k (by omega : 0 < offset); omega) := by
  induction k generalizing dst matchLen with
  | zero =>
    cases matchLen with
    | zero => omega
    | succ m =>
      unfold copyMatchLoop
      have hlt : dst.size - offset < dst.size := by omega
      simp only [hlt, ↓reduceDIte]
      let b0 := dst[dst.size - offset]'hlt
      let dst1 := dst.push b0
      have hSz1 : dst1.size = dst.size + 1 := ByteArray.size_push
      have hlt1 : dst.size < dst1.size := by omega
      have hPre := copyMatchLoop_get_prefix dst1 offset m hOffPos (by omega) dst.size hlt1
      have hEq0 : (copyMatchLoop dst1 offset m)[dst.size + 0]'(by
          rw [copyMatchLoop_size dst1 offset m hOffPos (by omega)]; omega) = dst1[dst.size]'hlt1 := by
        simpa using hPre
      rw [hEq0]
      simpa [dst1, b0] using ByteArray.getElem_push_eq dst b0
  | succ k' ih =>
    cases matchLen with
    | zero => omega
    | succ m =>
      unfold copyMatchLoop
      have hlt : dst.size - offset < dst.size := by omega
      simp only [hlt, ↓reduceDIte]
      let b0 := dst[dst.size - offset]'hlt
      let dst1 := dst.push b0
      have hSz1 : dst1.size = dst.size + 1 := ByteArray.size_push
      have hk'Lt : k' < m := by omega
      have hIdxEq : dst.size + (k' + 1) = dst1.size + k' := by omega
      have hRec := ih dst1 m (by omega) hk'Lt
      have hStep : (copyMatchLoop dst1 offset m)[dst.size + (k' + 1)]'(by
          rw [copyMatchLoop_size dst1 offset m hOffPos (by omega)]; omega) =
          dst1[dst1.size - offset + k' % offset]'(by
            have := Nat.mod_lt k' (by omega : 0 < offset); omega) := by
        simpa [hIdxEq] using hRec
      rw [hStep]
      have hModLt : k' % offset < offset := Nat.mod_lt k' (by omega)
      by_cases hWrap : k' % offset + 1 < offset
      · have hModNext : (k' + 1) % offset = k' % offset + 1 := by
          have h1 : (k' + 1) % offset = (k' % offset + 1) % offset := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < offset)]
          rw [h1, Nat.mod_eq_of_lt hWrap]
        have hPosLt : dst1.size - offset + k' % offset < dst.size := by omega
        rw [ByteArray.getElem_push_lt dst b0 _ hPosLt]
        congr 1
        omega
      · have hModNext : (k' + 1) % offset = 0 := by
          have hDiv := Nat.div_add_mod k' offset
          have hMul : k' + 1 = offset * (k' / offset + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [hMul, Nat.mul_mod_right]
        have hPosEq : dst1.size - offset + k' % offset = dst.size := by omega
        have hPushEq : dst1[dst1.size - offset + k' % offset]'(by omega) = b0 := by
          have h1 : dst1[dst1.size - offset + k' % offset]'(by omega) = dst1[dst.size]'(by omega) := by
            congr 1
          rw [h1]
          exact ByteArray.getElem_push_eq dst b0
        rw [hPushEq]
        simp only [b0, hModNext, Nat.add_zero]

/--
LZ77 prefix soundness for `copyMatchLoop`:
if `blk[pos + k] = blk[pos + k - offset]` for all `k < matchLen` (allowing `offset < matchLen`),
then `copyMatchLoop (blk.extract 0 pos) offset matchLen = blk.extract 0 (pos + matchLen)`.
-/
theorem copyMatchLoop_eq_extract (blk : ByteArray) (pos offset matchLen : Nat)
    (hOffPos : 1 ≤ offset) (hOffLe : offset ≤ pos) (hEnd : pos + matchLen ≤ blk.size)
    (hMatch : ∀ k, (hk : k < matchLen) →
      blk[pos + k]'(by omega) = blk[pos + k - offset]'(by omega)) :
    copyMatchLoop (blk.extract 0 pos) offset matchLen = blk.extract 0 (pos + matchLen) := by
  induction matchLen generalizing pos with
  | zero => simp [copyMatchLoop]
  | succ m ih =>
    unfold copyMatchLoop
    have hSz : (blk.extract 0 pos).size = pos := by simp; omega
    have hlt : (blk.extract 0 pos).size - offset < (blk.extract 0 pos).size := by omega
    simp only [hlt, ↓reduceDIte]
    have hByte : (blk.extract 0 pos)[(blk.extract 0 pos).size - offset]'hlt = blk[pos]'(by omega) := by
      rw [ByteArray.getElem_extract]
      have h0 := hMatch 0 (Nat.zero_lt_succ m)
      have hIdx : 0 + ((blk.extract 0 pos).size - offset) = pos - offset := by omega
      have hIdx2 : blk[0 + ((blk.extract 0 pos).size - offset)]'(by omega) = blk[pos - offset]'(by omega) := by
        congr 1
      rw [hIdx2]
      simpa using h0.symm
    rw [hByte, ByteArray.extract_push_next blk pos (by omega)]
    have hMatch' : ∀ k, (hk : k < m) →
        blk[(pos + 1) + k]'(by omega) = blk[(pos + 1) + k - offset]'(by omega) := by
      intro k hk
      have h1 := hMatch (k + 1) (by omega)
      have hi1 : pos + (k + 1) = (pos + 1) + k := by omega
      have hi2 : pos + (k + 1) - offset = (pos + 1) + k - offset := by omega
      simpa [hi1, hi2] using h1
    have hRes := ih (pos + 1) (by omega) (by omega) hMatch'
    have hEndEq : pos + 1 + m = pos + (m + 1) := by omega
    simpa [hEndEq] using hRes

/-! ### Part B: `matchLenAt` and `findBestMatch` Soundness -/

theorem matchLenAt_go_spec (blk : ByteArray) (pos offset maxLen k : Nat) (hk : k ≤ maxLen)
    (hPrev : ∀ j, j < k → pos + j < blk.size ∧ pos + j - offset < blk.size ∧
      ∀ (h1 : pos + j < blk.size) (h2 : pos + j - offset < blk.size), blk[pos + j]'h1 = blk[pos + j - offset]'h2) :
    let ml := matchLenAt.go blk pos offset maxLen k
    k ≤ ml ∧ ml ≤ maxLen ∧
    ∀ j, j < ml → pos + j < blk.size ∧ pos + j - offset < blk.size ∧
      ∀ (h1 : pos + j < blk.size) (h2 : pos + j - offset < blk.size), blk[pos + j]'h1 = blk[pos + j - offset]'h2 := by
  unfold matchLenAt.go
  by_cases h1 : k < maxLen
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : pos + k < blk.size
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : pos + k - offset < blk.size
      · simp only [h3, ↓reduceDIte]
        by_cases hEq : (blk[pos + k]'h2 == blk[pos + k - offset]'h3) = true
        · simp only [hEq, ↓reduceIte]
          have hPrev' : ∀ j, j < k + 1 → pos + j < blk.size ∧ pos + j - offset < blk.size ∧
              ∀ (ha : pos + j < blk.size) (hb : pos + j - offset < blk.size), blk[pos + j]'ha = blk[pos + j - offset]'hb := by
            intro j hj
            by_cases hjk : j = k
            · subst hjk
              exact ⟨h2, h3, fun _ _ => eq_of_beq hEq⟩
            · exact hPrev j (by omega)
          have hRec := matchLenAt_go_spec blk pos offset maxLen (k + 1) (by omega) hPrev'
          exact ⟨by omega, hRec.2.1, hRec.2.2⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Nat.le_refl k, hk, hPrev⟩
      · simp only [h3, ↓reduceDIte]
        exact ⟨Nat.le_refl k, hk, hPrev⟩
    · simp only [h2, ↓reduceDIte]
      exact ⟨Nat.le_refl k, hk, hPrev⟩
  · simp only [h1, ↓reduceDIte]
    exact ⟨Nat.le_refl k, hk, hPrev⟩
termination_by maxLen - k

theorem matchLenAt_spec (blk : ByteArray) (pos offset maxLen : Nat) :
    let ml := matchLenAt blk pos offset maxLen
    ml ≤ maxLen ∧
    ∀ j, j < ml → pos + j < blk.size ∧ pos + j - offset < blk.size ∧
      ∀ (h1 : pos + j < blk.size) (h2 : pos + j - offset < blk.size), blk[pos + j]'h1 = blk[pos + j - offset]'h2 := by
  unfold matchLenAt
  have h := matchLenAt_go_spec blk pos offset maxLen 0 (Nat.zero_le _) (fun _ hj => by omega)
  exact ⟨h.2.1, h.2.2⟩

/-- Invariant for a candidate match `(off, ml)` at position `pos` in `blk`. -/
structure ValidMatch (blk : ByteArray) (pos off ml : Nat) : Prop where
  off_pos : ml > 0 → 1 ≤ off
  off_le  : ml > 0 → off ≤ pos
  off_lt  : ml > 0 → off < maxBlockSize
  end_le  : ml > 0 → pos + ml ≤ blk.size
  bytes   : ∀ k, k < ml →
    ∀ (h1 : pos + k < blk.size) (h2 : pos + k - off < blk.size),
      blk[pos + k]'h1 = blk[pos + k - off]'h2

theorem tryCandidate_spec (blk : ByteArray) (pos candOff bestOff bestMl : Nat)
    (hBest : ValidMatch blk pos bestOff bestMl) :
    let res := tryCandidate blk pos candOff bestOff bestMl
    ValidMatch blk pos res.1 res.2 := by
  unfold tryCandidate
  by_cases hCond : 1 ≤ candOff ∧ candOff ≤ pos ∧ candOff < maxBlockSize
  · simp only [hCond, and_self, ↓reduceIte]
    have hMl := matchLenAt_spec blk pos candOff (blk.size - pos)
    by_cases hBetter : matchLenAt blk pos candOff (blk.size - pos) > bestMl
    · simp only [hBetter, ↓reduceIte]
      refine ⟨fun _ => hCond.1, fun _ => hCond.2.1, fun _ => hCond.2.2, ?_, ?_⟩
      · intro hPos
        have hlt := hMl.2 0 hPos
        omega
      · intro k hk h1 h2
        exact (hMl.2 k hk).2.2 h1 h2
    · simp only [hBetter, ↓reduceIte]
      exact hBest
  · simp only [hCond, ↓reduceIte]
    exact hBest

theorem findBestMatch_spec (blk : ByteArray) (pos : Nat) (ht : Array Nat) (hHt : ht.size = 4096)
    (hPos3 : pos + 3 ≤ blk.size) :
    let res := findBestMatch blk pos ht hHt hPos3
    ValidMatch blk pos res.1 res.2.1 := by
  unfold findBestMatch
  have h0 : ValidMatch blk pos 0 0 :=
    ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ h => by omega⟩
  dsimp only
  split
  · exact tryCandidate_spec blk pos 4 _ _
      (tryCandidate_spec blk pos 3 _ _
        (tryCandidate_spec blk pos 2 _ _
          (tryCandidate_spec blk pos 1 _ _
            (tryCandidate_spec blk pos _ 0 0 h0))))
  · exact tryCandidate_spec blk pos 4 _ _
      (tryCandidate_spec blk pos 3 _ _
        (tryCandidate_spec blk pos 2 _ _
          (tryCandidate_spec blk pos 1 0 0 h0)))

/-! ### Part C: `packSequences` Indexing & Extra-Stream Decomposition -/

/-- Exact byte prefix of `extraLits` produced by `seqs[0 .. k)`. -/
def exLitPrefix (seqs : Array Seq) : Nat → ByteArray
  | 0 => ByteArray.empty
  | k + 1 =>
    let prev := exLitPrefix seqs k
    if h : k < seqs.size then
      if seqs[k].litLen ≥ 15 then pushExtraU16 prev (seqs[k].litLen - 15) else prev
    else prev

/-- Exact byte prefix of `extraMats` produced by `seqs[0 .. k)`. -/
def exMatPrefix (seqs : Array Seq) : Nat → ByteArray
  | 0 => ByteArray.empty
  | k + 1 =>
    let prev := exMatPrefix seqs k
    if h : k < seqs.size then
      if seqs[k].matchLen ≥ 18 then pushExtraU16 prev (seqs[k].matchLen - 18) else prev
    else prev

theorem pushExtraU16_size_le (pre : ByteArray) (v : Nat) :
    (pushExtraU16 pre v).size ≤ pre.size + 3 := by
  unfold pushExtraU16
  split
  · simp
  · simp [pushU16LE_size]

theorem exLitPrefix_size_le (seqs : Array Seq) (k : Nat) :
    (exLitPrefix seqs k).size ≤ 3 * k := by
  induction k with
  | zero => simp [exLitPrefix]
  | succ m ih =>
    simp only [exLitPrefix]
    split
    · split
      · have := pushExtraU16_size_le (exLitPrefix seqs m) (seqs[m].litLen - 15)
        omega
      · omega
    · omega

theorem exMatPrefix_size_le (seqs : Array Seq) (k : Nat) :
    (exMatPrefix seqs k).size ≤ 3 * k := by
  induction k with
  | zero => simp [exMatPrefix]
  | succ m ih =>
    simp only [exMatPrefix]
    split
    · split
      · have := pushExtraU16_size_le (exMatPrefix seqs m) (seqs[m].matchLen - 18)
        omega
      · omega
    · omega

theorem exLitPrefix_append_rest (seqs : Array Seq) (i : Nat) (hi : i ≤ seqs.size) :
    ∃ sufL, exLitPrefix seqs seqs.size = exLitPrefix seqs i ++ sufL := by
  have hGen : ∀ n, i ≤ n → ∃ suf, exLitPrefix seqs n = exLitPrefix seqs i ++ suf := by
    intro n hin
    induction n with
    | zero =>
      have : i = 0 := by omega
      subst this
      exact ⟨ByteArray.empty, by simp⟩
    | succ m ih =>
      by_cases hEq : i = m + 1
      · subst hEq; exact ⟨ByteArray.empty, by simp⟩
      · rcases ih (by omega) with ⟨suf, hSuf⟩
        simp only [exLitPrefix]
        split
        · split
          · rw [pushExtraU16_append, hSuf, ByteArray.append_assoc]
            exact ⟨_, rfl⟩
          · exact ⟨suf, hSuf⟩
        · exact ⟨suf, hSuf⟩
  exact hGen seqs.size hi

theorem exMatPrefix_append_rest (seqs : Array Seq) (i : Nat) (hi : i ≤ seqs.size) :
    ∃ sufM, exMatPrefix seqs seqs.size = exMatPrefix seqs i ++ sufM := by
  have hGen : ∀ n, i ≤ n → ∃ suf, exMatPrefix seqs n = exMatPrefix seqs i ++ suf := by
    intro n hin
    induction n with
    | zero =>
      have : i = 0 := by omega
      subst this
      exact ⟨ByteArray.empty, by simp⟩
    | succ m ih =>
      by_cases hEq : i = m + 1
      · subst hEq; exact ⟨ByteArray.empty, by simp⟩
      · rcases ih (by omega) with ⟨suf, hSuf⟩
        simp only [exMatPrefix]
        split
        · split
          · rw [pushExtraU16_append, hSuf, ByteArray.append_assoc]
            exact ⟨_, rfl⟩
          · exact ⟨suf, hSuf⟩
        · exact ⟨suf, hSuf⟩
  exact hGen seqs.size hi

/-- Specification of a `PackedSeqs` produced from `seqs`. -/
structure PackedSpec (seqs : Array Seq) (p : PackedSeqs) : Prop where
  tok_sz : p.tokens.size = seqs.size
  lo_sz  : p.offLo.size = seqs.size
  hi_sz  : p.offHi.size = seqs.size
  tok_get : ∀ j (hj : j < seqs.size) (ht : j < p.tokens.size),
    p.tokens[j]'ht = UInt8.ofNat (min (seqs[j]'hj).litLen 15 * 16 + min ((seqs[j]'hj).matchLen - minMatch) 15)
  lo_get : ∀ j (hj : j < seqs.size) (hl : j < p.offLo.size),
    p.offLo[j]'hl = UInt8.ofNat ((seqs[j]'hj).offset % 256)
  hi_get : ∀ j (hj : j < seqs.size) (hh : j < p.offHi.size),
    p.offHi[j]'hh = UInt8.ofNat (((seqs[j]'hj).offset / 256) % 256)
  exL_eq : p.extraLits = exLitPrefix seqs seqs.size
  exM_eq : p.extraMats = exMatPrefix seqs seqs.size

theorem packSequences_go_spec (seqs : Array Seq) (i : Nat) (hi : i ≤ seqs.size)
    (toks offLo offHi : ByteArray)
    (hTokSz : toks.size = i) (hLoSz : offLo.size = i) (hHiSz : offHi.size = i)
    (hTokGet : ∀ j (hj : j < i) (ht : j < toks.size),
      toks[j]'ht = UInt8.ofNat (min (seqs[j]'(by omega)).litLen 15 * 16 + min ((seqs[j]'(by omega)).matchLen - minMatch) 15))
    (hLoGet : ∀ j (hj : j < i) (hl : j < offLo.size),
      offLo[j]'hl = UInt8.ofNat ((seqs[j]'(by omega)).offset % 256))
    (hHiGet : ∀ j (hj : j < i) (hh : j < offHi.size),
      offHi[j]'hh = UInt8.ofNat (((seqs[j]'(by omega)).offset / 256) % 256)) :
    PackedSpec seqs (packSequences.go seqs i toks offLo offHi (exLitPrefix seqs i) (exMatPrefix seqs i)) := by
  unfold packSequences.go
  by_cases hlt : i < seqs.size
  · simp only [hlt, ↓reduceDIte]
    let tokB := UInt8.ofNat (min (seqs[i]'hlt).litLen 15 * 16 + min ((seqs[i]'hlt).matchLen - minMatch) 15)
    let loB := UInt8.ofNat ((seqs[i]'hlt).offset % 256)
    let hiB := UInt8.ofNat (((seqs[i]'hlt).offset / 256) % 256)
    have hExL : (if (seqs[i]'hlt).litLen ≥ 15 then pushExtraU16 (exLitPrefix seqs i) ((seqs[i]'hlt).litLen - 15) else exLitPrefix seqs i) =
        exLitPrefix seqs (i + 1) := by
      simp [exLitPrefix, hlt]
    have hExM : (if (seqs[i]'hlt).matchLen ≥ 18 then pushExtraU16 (exMatPrefix seqs i) ((seqs[i]'hlt).matchLen - 18) else exMatPrefix seqs i) =
        exMatPrefix seqs (i + 1) := by
      simp [exMatPrefix, hlt]
    rw [hExL, hExM]
    apply packSequences_go_spec seqs (i + 1) (by omega)
      (toks.push tokB) (offLo.push loB) (offHi.push hiB)
      (by simp [hTokSz]) (by simp [hLoSz]) (by simp [hHiSz])
    · intro j hj ht
      by_cases hji : j = i
      · subst hji; simpa [hTokSz, tokB] using ByteArray.getElem_push_eq toks tokB
      · rw [ByteArray.getElem_push_lt toks tokB j (by omega)]; exact hTokGet j (by omega) (by omega)
    · intro j hj hl
      by_cases hji : j = i
      · subst hji; simpa [hLoSz, loB] using ByteArray.getElem_push_eq offLo loB
      · rw [ByteArray.getElem_push_lt offLo loB j (by omega)]; exact hLoGet j (by omega) (by omega)
    · intro j hj hh
      by_cases hji : j = i
      · subst hji; simpa [hHiSz, hiB] using ByteArray.getElem_push_eq offHi hiB
      · rw [ByteArray.getElem_push_lt offHi hiB j (by omega)]; exact hHiGet j (by omega) (by omega)
  · simp only [hlt, ↓reduceDIte]
    have hEq : i = seqs.size := by omega
    subst hEq
    exact ⟨hTokSz, hLoSz, hHiSz, hTokGet, hLoGet, hHiGet, rfl, rfl⟩
termination_by seqs.size - i

theorem packSequences_spec (seqs : Array Seq) : PackedSpec seqs (packSequences seqs) := by
  unfold packSequences
  exact packSequences_go_spec seqs 0 (Nat.zero_le _) ByteArray.empty ByteArray.empty ByteArray.empty
    rfl rfl rfl (fun _ hj _ => by omega) (fun _ hj _ => by omega) (fun _ hj _ => by omega)

/-! ### Part D: General Valid Sequence Plan & `execSequences` Round-Trip -/

/--
Validity of a sequence plan `(seqs, lits)` for block `blk` starting from sequence index `i`,
literal cursor `litPos`, and reconstructed output cursor `dstPos`.
Applies to ANY valid LZ77 sequence plan (including arbitrary overlapping RLE matches `offset < matchLen`).
-/
def ValidSeqPlanFrom (blk : ByteArray) (seqs : Array Seq) (lits : ByteArray)
    (i litPos dstPos : Nat) : Prop :=
  if hi : i < seqs.size then
    let s := seqs[i]'hi
    s.litLen ≤ maxBlockSize ∧
    minMatch ≤ s.matchLen ∧ s.matchLen ≤ maxBlockSize ∧
    1 ≤ s.offset ∧ s.offset < maxBlockSize ∧
    litPos + s.litLen ≤ lits.size ∧
    dstPos + s.litLen + s.matchLen ≤ blk.size ∧
    lits.extract litPos (litPos + s.litLen) = blk.extract dstPos (dstPos + s.litLen) ∧
    s.offset ≤ dstPos + s.litLen ∧
    (∀ k, k < s.matchLen →
      ∀ (h1 : dstPos + s.litLen + k < blk.size) (h2 : dstPos + s.litLen + k - s.offset < blk.size),
        blk[dstPos + s.litLen + k]'h1 = blk[dstPos + s.litLen + k - s.offset]'h2) ∧
    ValidSeqPlanFrom blk seqs lits (i + 1) (litPos + s.litLen) (dstPos + s.litLen + s.matchLen)
  else
    litPos ≤ lits.size ∧
    dstPos + (lits.size - litPos) = blk.size ∧
    lits.extract litPos lits.size = blk.extract dstPos blk.size
termination_by seqs.size - i

theorem execSequences_go_valid (blk : ByteArray) (seqs : Array Seq) (lits : ByteArray)
    (p : PackedSeqs) (hPack : PackedSpec seqs p)
    (i : Nat) (hi : i ≤ seqs.size) (litPos dstPos : Nat)
    (hV : ValidSeqPlanFrom blk seqs lits i litPos dstPos) :
    execSequences.go blk.size seqs.size lits p.tokens p.offLo p.offHi p.extraLits p.extraMats
      i litPos (exLitPrefix seqs i).size (exMatPrefix seqs i).size (blk.extract 0 dstPos) = .ok blk := by
  unfold ValidSeqPlanFrom at hV
  unfold execSequences.go
  by_cases hlt : i < seqs.size
  · simp only [hlt, ↓reduceDIte] at hV
    rcases hV with ⟨hLLLe, hMLGe, hMLLe, hOffPos, hOffLt, hLitEnd, hDstEnd, hLitEq, hOffLeDst, hMatch, hNext⟩
    have hTokLt : i < p.tokens.size := by rw [hPack.tok_sz]; exact hlt
    have hLoLt : i < p.offLo.size := by rw [hPack.lo_sz]; exact hlt
    have hHiLt : i < p.offHi.size := by rw [hPack.hi_sz]; exact hlt
    simp only [hlt, hTokLt, hLoLt, hHiLt, ↓reduceIte, ↓reduceDIte]
    have hTokI := hPack.tok_get i hlt hTokLt
    have hLoI := hPack.lo_get i hlt hLoLt
    have hHiI := hPack.hi_get i hlt hHiLt
    have hTokNat : (p.tokens[i]'hTokLt).toNat =
        min (seqs[i]'hlt).litLen 15 * 16 + min ((seqs[i]'hlt).matchLen - minMatch) 15 := by
      rw [hTokI, UInt8.toNat_ofNat']
      have : min (seqs[i]'hlt).litLen 15 * 16 + min ((seqs[i]'hlt).matchLen - minMatch) 15 < 256 := by omega
      exact Nat.mod_eq_of_lt this
    have hLitCode : (p.tokens[i]'hTokLt).toNat / 16 = min (seqs[i]'hlt).litLen 15 := by
      rw [hTokNat]; omega
    have hMatCode : (p.tokens[i]'hTokLt).toNat % 16 = min ((seqs[i]'hlt).matchLen - minMatch) 15 := by
      rw [hTokNat]; omega
    have hResLit :
        (if (p.tokens[i]'hTokLt).toNat / 16 < 15 then
          Except.ok ((p.tokens[i]'hTokLt).toNat / 16, (exLitPrefix seqs i).size)
        else
          match readExtraU16 p.extraLits (exLitPrefix seqs i).size with
          | .ok (ex, epLit') => .ok (15 + ex, epLit')
          | .error e => .error e) = .ok ((seqs[i]'hlt).litLen, (exLitPrefix seqs (i + 1)).size) := by
      rw [hLitCode]
      by_cases hSmallL : (seqs[i]'hlt).litLen < 15
      · have hMin : min (seqs[i]'hlt).litLen 15 = (seqs[i]'hlt).litLen := by omega
        have hExSame : exLitPrefix seqs (i + 1) = exLitPrefix seqs i := by
          simp [exLitPrefix, hlt]; intro hge; omega
        simp [hMin, hSmallL, hExSame]
      · have hMin : min (seqs[i]'hlt).litLen 15 = 15 := by omega
        simp only [hMin, Nat.lt_irrefl, ↓reduceIte]
        rcases exLitPrefix_append_rest seqs (i + 1) (by omega) with ⟨sufL, hSufL⟩
        have hExStep : exLitPrefix seqs (i + 1) = pushExtraU16 (exLitPrefix seqs i) ((seqs[i]'hlt).litLen - 15) := by
          have hGe : (seqs[i]'hlt).litLen ≥ 15 := by omega
          simp [exLitPrefix, hlt, hGe]
        have hExtraEq : p.extraLits = pushExtraU16 (exLitPrefix seqs i) ((seqs[i]'hlt).litLen - 15) ++ sufL := by
          rw [hPack.exL_eq, hSufL, hExStep]
        have hValLt : (seqs[i]'hlt).litLen - 15 < 65536 := by
          have : maxBlockSize = 65536 := rfl; omega
        rw [hExtraEq, readExtraU16_pushExtraU16 (exLitPrefix seqs i) ((seqs[i]'hlt).litLen - 15) hValLt sufL]
        rw [← hExStep]
        have hAdd : 15 + ((seqs[i]'hlt).litLen - 15) = (seqs[i]'hlt).litLen := by omega
        simp [hAdd]
    have hResMat :
        (if (p.tokens[i]'hTokLt).toNat % 16 < 15 then
          Except.ok ((p.tokens[i]'hTokLt).toNat % 16 + minMatch, (exMatPrefix seqs i).size)
        else
          match readExtraU16 p.extraMats (exMatPrefix seqs i).size with
          | .ok (ex, epMat') => .ok (18 + ex, epMat')
          | .error e => .error e) = .ok ((seqs[i]'hlt).matchLen, (exMatPrefix seqs (i + 1)).size) := by
      rw [hMatCode]
      by_cases hSmallM : (seqs[i]'hlt).matchLen < 18
      · have hMin : min ((seqs[i]'hlt).matchLen - minMatch) 15 = (seqs[i]'hlt).matchLen - minMatch := by
          have : minMatch = 3 := rfl; omega
        have hLt15 : (seqs[i]'hlt).matchLen - minMatch < 15 := by
          have : minMatch = 3 := rfl; omega
        have hExSame : exMatPrefix seqs (i + 1) = exMatPrefix seqs i := by
          simp [exMatPrefix, hlt]; intro hge; omega
        have hAdd : (seqs[i]'hlt).matchLen - minMatch + minMatch = (seqs[i]'hlt).matchLen := by omega
        simp [hMin, hLt15, hExSame, hAdd]
      · have hMin : min ((seqs[i]'hlt).matchLen - minMatch) 15 = 15 := by
          have : minMatch = 3 := rfl; omega
        simp only [hMin, Nat.lt_irrefl, ↓reduceIte]
        rcases exMatPrefix_append_rest seqs (i + 1) (by omega) with ⟨sufM, hSufM⟩
        have hExStep : exMatPrefix seqs (i + 1) = pushExtraU16 (exMatPrefix seqs i) ((seqs[i]'hlt).matchLen - 18) := by
          have hGe : (seqs[i]'hlt).matchLen ≥ 18 := by omega
          simp [exMatPrefix, hlt, hGe]
        have hExtraEq : p.extraMats = pushExtraU16 (exMatPrefix seqs i) ((seqs[i]'hlt).matchLen - 18) ++ sufM := by
          rw [hPack.exM_eq, hSufM, hExStep]
        have hValLt : (seqs[i]'hlt).matchLen - 18 < 65536 := by
          have : maxBlockSize = 65536 := rfl; omega
        rw [hExtraEq, readExtraU16_pushExtraU16 (exMatPrefix seqs i) ((seqs[i]'hlt).matchLen - 18) hValLt sufM]
        rw [← hExStep]
        have hAdd : 18 + ((seqs[i]'hlt).matchLen - 18) = (seqs[i]'hlt).matchLen := by omega
        simp [hAdd]
    have hOffEq : (p.offLo[i]'hLoLt).toNat + 256 * (p.offHi[i]'hHiLt).toNat = (seqs[i]'hlt).offset := by
      rw [hLoI, hHiI, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
      have : maxBlockSize = 65536 := rfl
      omega
    have hDstSz : (blk.extract 0 dstPos).size = dstPos := by simp; omega
    have hDst1 : blk.extract 0 dstPos ++ lits.extract litPos (litPos + (seqs[i]'hlt).litLen) =
        blk.extract 0 (dstPos + (seqs[i]'hlt).litLen) := by
      rw [hLitEq]
      exact ByteArray.extract_append_extract blk 0 dstPos (dstPos + (seqs[i]'hlt).litLen)
        (Nat.zero_le _) (by omega) (by omega)
    have hDst1Sz : (blk.extract 0 (dstPos + (seqs[i]'hlt).litLen)).size = dstPos + (seqs[i]'hlt).litLen := by
      simp; omega
    have hDst2 : copyMatchLoop (blk.extract 0 (dstPos + (seqs[i]'hlt).litLen)) (seqs[i]'hlt).offset (seqs[i]'hlt).matchLen =
        blk.extract 0 (dstPos + (seqs[i]'hlt).litLen + (seqs[i]'hlt).matchLen) :=
      copyMatchLoop_eq_extract blk (dstPos + (seqs[i]'hlt).litLen) (seqs[i]'hlt).offset (seqs[i]'hlt).matchLen
        hOffPos hOffLeDst hDstEnd (fun k hk => hMatch k hk (by omega) (by omega))
    have hOffCheck : ((seqs[i]'hlt).offset == 0 ||
        decide ((seqs[i]'hlt).offset > (blk.extract 0 (dstPos + (seqs[i]'hlt).litLen)).size)) = false := by
      have h1 : ((seqs[i]'hlt).offset == 0) = false := by
        cases h : (seqs[i]'hlt).offset == 0 with
        | false => rfl
        | true => have := eq_of_beq h; omega
      have h2 : ¬ ((seqs[i]'hlt).offset > (blk.extract 0 (dstPos + (seqs[i]'hlt).litLen)).size) := by omega
      simp [h1, hDst1Sz, hOffLeDst]
    have hGuard1 : (blk.extract 0 dstPos).size + (seqs[i]'hlt).litLen ≤ blk.size := by omega
    have hGuard2 : (blk.extract 0 (dstPos + (seqs[i]'hlt).litLen)).size + (seqs[i]'hlt).matchLen ≤ blk.size := by omega
    split
    · rename_i e he
      have hContra : Except.error e = Except.ok ((seqs[i]'hlt).litLen, (exLitPrefix seqs (i + 1)).size) :=
        he.symm.trans hResLit
      cases hContra
    · rename_i litLen epLit' heL
      have hEqL : Except.ok (litLen, epLit') = Except.ok ((seqs[i]'hlt).litLen, (exLitPrefix seqs (i + 1)).size) :=
        heL.symm.trans hResLit
      injection hEqL with hPairL
      injection hPairL with hLitLenEq hEpLitEq
      subst hLitLenEq; subst hEpLitEq
      split
      · rename_i e he
        have hContra : Except.error e = Except.ok ((seqs[i]'hlt).matchLen, (exMatPrefix seqs (i + 1)).size) :=
          he.symm.trans hResMat
        cases hContra
      · rename_i matchLen epMat' heM
        have hEqM : Except.ok (matchLen, epMat') = Except.ok ((seqs[i]'hlt).matchLen, (exMatPrefix seqs (i + 1)).size) :=
          heM.symm.trans hResMat
        injection hEqM with hPairM
        injection hPairM with hMatLenEq hEpMatEq
        subst hMatLenEq; subst hEpMatEq
        rw [hOffEq]
        simp only [hLitEnd, hGuard1, ↓reduceIte, hDst1, hOffCheck, Bool.false_eq_true, hGuard2, hDst2]
        exact execSequences_go_valid blk seqs lits p hPack (i + 1) (by omega)
          (litPos + (seqs[i]'hlt).litLen) (dstPos + (seqs[i]'hlt).litLen + (seqs[i]'hlt).matchLen) hNext
  · simp only [hlt, ↓reduceDIte] at hV
    rcases hV with ⟨hLitLe, hTotalEq, hTailEq⟩
    have hEq : i = seqs.size := by omega
    subst hEq
    have hDstSz : (blk.extract 0 dstPos).size = dstPos := by simp; omega
    simp only [hlt, ↓reduceIte, hPack.exL_eq, hPack.exM_eq, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, hLitLe, hDstSz, hTotalEq, beq_self_eq_true]
    rw [hTailEq]
    rw [ByteArray.extract_append_extract blk 0 dstPos blk.size (Nat.zero_le _) (by omega) (Nat.le_refl _)]
    rw [ByteArray.extract_full]
termination_by seqs.size - i

/-- General theorem: ANY valid sequence plan (including overlapping RLE!) round-trips through `packSequences` + `execSequences`. -/
theorem execSequences_packSequences (blk : ByteArray) (seqs : Array Seq) (lits : ByteArray)
    (hPlan : ValidSeqPlanFrom blk seqs lits 0 0 0) :
    let p := packSequences seqs
    execSequences blk.size seqs.size lits p.tokens p.offLo p.offHi p.extraLits p.extraMats = .ok blk := by
  have hPack := packSequences_spec seqs
  unfold execSequences
  simp only [hPack.tok_sz, hPack.lo_sz, hPack.hi_sz, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  have hEmpty : blk.extract 0 0 = ByteArray.empty := ByteArray.extract_zero_empty blk 0
  have hEx0L : (exLitPrefix seqs 0).size = 0 := rfl
  have hEx0M : (exMatPrefix seqs 0).size = 0 := rfl
  simpa [hEmpty, hEx0L, hEx0M] using execSequences_go_valid blk seqs lits (packSequences seqs) hPack 0 (Nat.zero_le _) 0 0 hPlan

/-! ### Part E: `lzTokenize` Soundness -/

/--
Prefix invariant for `lzTokenize.go`:
all sequences in `seqs[0 .. seqs.size)` validly reconstruct `blk[0 .. anchor)` using `lits[0 .. lits.size)`.
-/
structure ValidPrefix (blk : ByteArray) (seqs : Array Seq) (lits : ByteArray) (anchor : Nat) : Prop where
  anc_le    : anchor ≤ blk.size
  lit_le    : lits.size ≤ anchor
  seq_bound : 3 * seqs.size ≤ anchor
  chain     : ∀ (fullSeqs : Array Seq) (fullLits : ByteArray),
    seqs.size ≤ fullSeqs.size →
    (∀ j (hj : j < seqs.size) (hf : j < fullSeqs.size), fullSeqs[j]'hf = seqs[j]'hj) →
    lits.size ≤ fullLits.size →
    fullLits.extract 0 lits.size = lits →
    ValidSeqPlanFrom blk fullSeqs fullLits seqs.size lits.size anchor →
    ValidSeqPlanFrom blk fullSeqs fullLits 0 0 0

theorem extract_sub_of_prefix (full pre : ByteArray) (a b : Nat)
    (hPreLe : pre.size ≤ full.size) (hEq : full.extract 0 pre.size = pre)
    (hab : a ≤ b) (hb : b ≤ pre.size) :
    full.extract a b = pre.extract a b := by
  apply ByteArray.ext
  apply Array.ext
  · simp; omega
  · intro i hi1 hi2
    have h1 : i < (full.extract a b).size := hi1
    have h2 : i < (pre.extract a b).size := hi2
    change (full.extract a b)[i]'h1 = (pre.extract a b)[i]'h2
    rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
    have hSz1 : (full.extract a b).size = b - a := by simp; omega
    have hLtPre : a + i < pre.size := by omega
    have hGet : (full.extract 0 pre.size)[a + i]'(by simp; omega) = pre[a + i]'hLtPre := by
      simp [hEq]
    rw [ByteArray.getElem_extract] at hGet
    simpa using hGet

theorem validPrefix_push (blk : ByteArray) (seqs : Array Seq) (lits : ByteArray)
    (anchor pos bestOff bestMl : Nat) (hBlkLe : blk.size ≤ maxBlockSize)
    (hPre : ValidPrefix blk seqs lits anchor)
    (hAncPos : anchor ≤ pos)
    (hOffPos : 1 ≤ bestOff) (hOffLe : bestOff ≤ pos) (hOffLt : bestOff < maxBlockSize)
    (hMlGe : minMatch ≤ bestMl) (hEnd : pos + bestMl ≤ blk.size)
    (hMatch : ∀ k, k < bestMl →
      ∀ (h1 : pos + k < blk.size) (h2 : pos + k - bestOff < blk.size),
        blk[pos + k]'h1 = blk[pos + k - bestOff]'h2) :
    ValidPrefix blk (seqs.push { litLen := pos - anchor, matchLen := bestMl, offset := bestOff })
      (lits ++ blk.extract anchor pos) (pos + bestMl) := by
  have hAncLe := hPre.anc_le
  have hLitLe := hPre.lit_le
  have hSeqBound := hPre.seq_bound
  have hNewLitsSz : (lits ++ blk.extract anchor pos).size = lits.size + (pos - anchor) := by
    simp; omega
  refine ⟨hEnd, ?_, ?_, ?_⟩
  · have : minMatch = 3 := rfl; omega
  · simp; have : minMatch = 3 := rfl; omega
  · intro fullSeqs fullLits hFullSeqLe hFullSeqGet hFullLitLe hFullLitEq hCont
    have hSeqsLe : seqs.size ≤ fullSeqs.size := by simp at hFullSeqLe; omega
    have hSeqsGet : ∀ j (hj : j < seqs.size) (hf : j < fullSeqs.size), fullSeqs[j]'hf = seqs[j]'hj := by
      intro j hj hf
      have h1 := hFullSeqGet j (by simp; omega) hf
      rw [h1, Array.getElem_push_lt hj]
    have hLitsLe : lits.size ≤ fullLits.size := by omega
    have hLitsEq : fullLits.extract 0 lits.size = lits := by
      have h1 := extract_sub_of_prefix fullLits (lits ++ blk.extract anchor pos) 0 lits.size
        hFullLitLe hFullLitEq (Nat.zero_le _) (by omega)
      rw [h1]
      simpa using ByteArray.extract_append_mid ByteArray.empty lits (blk.extract anchor pos)
    apply hPre.chain fullSeqs fullLits hSeqsLe hSeqsGet hLitsLe hLitsEq
    unfold ValidSeqPlanFrom
    have hLtFull : seqs.size < fullSeqs.size := by simp at hFullSeqLe; omega
    simp only [hLtFull, ↓reduceDIte]
    have hGetCur : fullSeqs[seqs.size]'hLtFull = { litLen := pos - anchor, matchLen := bestMl, offset := bestOff } := by
      have h1 := hFullSeqGet seqs.size (by simp) hLtFull
      rw [h1]
      exact Array.getElem_push_eq
    rw [hGetCur]
    dsimp only
    have hLitSlice : fullLits.extract lits.size (lits.size + (pos - anchor)) = blk.extract anchor pos := by
      have h1 := extract_sub_of_prefix fullLits (lits ++ blk.extract anchor pos) lits.size (lits.size + (pos - anchor))
        hFullLitLe hFullLitEq (by omega) (by omega)
      rw [h1]
      have hSzExt : (blk.extract anchor pos).size = pos - anchor := by simp; omega
      have h2 := ByteArray.extract_append_mid lits (blk.extract anchor pos) ByteArray.empty
      simpa [hSzExt] using h2
    have hAddAnc : anchor + (pos - anchor) = pos := by omega
    refine ⟨by omega, hMlGe, by omega, hOffPos, hOffLt, by omega, by omega, ?_, by omega, ?_, ?_⟩
    · simpa [hAddAnc] using hLitSlice
    · intro k hk h1 h2
      have := hMatch k hk (by omega) (by omega)
      simpa [hAddAnc] using this
    · have hPushSz : (seqs.push { litLen := pos - anchor, matchLen := bestMl, offset := bestOff }).size = seqs.size + 1 := by simp
      simpa [hPushSz, hNewLitsSz, hAddAnc] using hCont

theorem lzTokenize_go_valid (blk : ByteArray) (hBlkLe : blk.size ≤ maxBlockSize)
    (anchor pos : Nat) (hAncPos : anchor ≤ pos) (_hPosLe : pos ≤ blk.size)
    (ht : Array Nat) (hHt : ht.size = 4096)
    (seqs : Array Seq) (lits : ByteArray)
    (hPre : ValidPrefix blk seqs lits anchor) :
    let res := lzTokenize.go blk anchor pos ht hHt seqs lits
    ValidSeqPlanFrom blk res.1 res.2 0 0 0 ∧
    3 * res.1.size ≤ blk.size ∧
    res.2.size ≤ blk.size := by
  unfold lzTokenize.go
  by_cases hPos3 : pos + 3 ≤ blk.size
  · simp only [hPos3, ↓reduceDIte]
    have hBest := findBestMatch_spec blk pos ht hHt hPos3
    rcases hBm : findBestMatch blk pos ht hHt hPos3 with ⟨bestOff, bestMl, ⟨ht', hHt'⟩⟩
    rw [hBm] at hBest
    dsimp only at hBest ⊢
    by_cases hGood : (bestMl ≥ 4 ∨ (bestMl ≥ 3 ∧ bestOff < 256)) ∧ 1 ≤ bestOff ∧ bestOff ≤ pos ∧ pos + bestMl ≤ blk.size
    · simp only [hGood]
      have hMlPos : bestMl > 0 := by rcases hGood.1 with h4 | ⟨h3, _⟩ <;> omega
      have hMlGe : minMatch ≤ bestMl := by
        have : minMatch = 3 := rfl
        rcases hGood.1 with h4 | ⟨h3, _⟩ <;> omega
      have hPre' := validPrefix_push blk seqs lits anchor pos bestOff bestMl hBlkLe hPre hAncPos
        (hBest.off_pos hMlPos) (hBest.off_le hMlPos) (hBest.off_lt hMlPos) hMlGe
        (hBest.end_le hMlPos) hBest.bytes
      exact lzTokenize_go_valid blk hBlkLe (pos + bestMl) (pos + bestMl) (Nat.le_refl _)
        (hBest.end_le hMlPos) ht' hHt' _ _ hPre'
    · simp only [hGood]
      exact lzTokenize_go_valid blk hBlkLe anchor (pos + 1) (by omega) (by omega)
        ht' hHt' seqs lits hPre
  · simp only [hPos3, ↓reduceDIte]
    have hAncLe := hPre.anc_le
    have hLitLe := hPre.lit_le
    have hSeqBound := hPre.seq_bound
    have hFullSz : (lits ++ blk.extract anchor blk.size).size = lits.size + (blk.size - anchor) := by
      simp
    refine ⟨?_, by omega, by omega⟩
    apply hPre.chain seqs (lits ++ blk.extract anchor blk.size) (Nat.le_refl _) (fun _ _ _ => rfl) (by omega)
      (by simpa using ByteArray.extract_append_mid ByteArray.empty lits (blk.extract anchor blk.size))
    unfold ValidSeqPlanFrom
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    refine ⟨by omega, by omega, ?_⟩
    have hSzTail : (blk.extract anchor blk.size).size = blk.size - anchor := by simp
    have hExt := ByteArray.extract_append_mid lits (blk.extract anchor blk.size) ByteArray.empty
    simpa [hFullSz, hSzTail] using hExt
termination_by blk.size - pos

theorem lzTokenize_valid (blk : ByteArray) (hBlkLe : blk.size ≤ maxBlockSize) :
    let (seqs, lits) := lzTokenize blk
    ValidSeqPlanFrom blk seqs lits 0 0 0 ∧
    3 * seqs.size ≤ blk.size ∧
    lits.size ≤ blk.size := by
  unfold lzTokenize
  have hInitPre : ValidPrefix blk #[] ByteArray.empty 0 :=
    ⟨Nat.zero_le _, by simp, by simp, fun _ _ _ _ _ _ hCont => hCont⟩
  exact lzTokenize_go_valid blk hBlkLe 0 0 (Nat.le_refl 0) (Nat.zero_le _)
    (Array.replicate 4096 0) (by simp) #[] ByteArray.empty hInitPre

/-! ### Part F: Complete `BLOCK_LZ` Payload Round-Trip -/

/--
Non-vacuous compressed block round-trip theorem:
for EVERY block `blk` with `blk.size ≤ 65536`, `encodeBlockLZPayload blk` followed by
`decodeBlockLZPayload blk.size` recovers `blk` bit-for-bit across all 4 SOA columns,
rANS/RLE/RAW stream modes, extra-length varints, and overlapping LZ77 matches.
-/
theorem decodeBlockLZPayload_encodeBlockLZPayload (blk : ByteArray)
    (hBlkLe : blk.size ≤ maxBlockSize) (pre suf : ByteArray) :
    decodeBlockLZPayload blk.size (pre ++ encodeBlockLZPayload blk ++ suf) pre.size =
      .ok (blk, pre.size + (encodeBlockLZPayload blk).size) := by
  have hTok := lzTokenize_valid blk hBlkLe
  let seqs := (lzTokenize blk).1
  let lits := (lzTokenize blk).2
  have hPlan : ValidSeqPlanFrom blk seqs lits 0 0 0 := hTok.1
  have hSeqBound : 3 * seqs.size ≤ blk.size := hTok.2.1
  have hLitBound : lits.size ≤ blk.size := hTok.2.2
  have hMax : maxBlockSize = 65536 := rfl
  have hSeqLt16 : seqs.size < 65536 := by omega
  have hLitLt32 : lits.size < 4294967296 := by omega
  have hSeqLt32 : seqs.size < 4294967296 := by omega
  let packed := packSequences seqs
  have hPackSpec := packSequences_spec seqs
  have hExLLt32 : packed.extraLits.size < 4294967296 := by
    have h1 := exLitPrefix_size_le seqs seqs.size
    rw [hPackSpec.exL_eq]; omega
  have hExMLt32 : packed.extraMats.size < 4294967296 := by
    have h1 := exMatPrefix_size_le seqs seqs.size
    rw [hPackSpec.exM_eq]; omega
  let eLit := encodeStream lits
  let eTok := encodeStream packed.tokens
  let eLo  := encodeStream packed.offLo
  let eHi  := encodeStream packed.offHi
  let modesByte := packStreamModes eLit.1 eTok.1 eLo.1 eHi.1
  let hdr := pushU32LE (pushU32LE (pushU32LE (pushU16LE (ByteArray.empty.push modesByte) seqs.size)
    lits.size) packed.extraLits.size) packed.extraMats.size
  let payload := hdr ++ eLit.2 ++ eTok.2 ++ eLo.2 ++ eHi.2 ++ packed.extraLits ++ packed.extraMats
  have hPayloadEq : encodeBlockLZPayload blk = payload := rfl
  rw [hPayloadEq]
  let p0 := pre.push modesByte
  let p1 := pushU16LE p0 seqs.size
  let p2 := pushU32LE p1 lits.size
  let p3 := pushU32LE p2 packed.extraLits.size
  let p4 := pushU32LE p3 packed.extraMats.size
  have hHdrEq : pre ++ hdr = p4 := by
    apply ByteArray.ext
    apply Array.ext'
    simp [hdr, p4, p3, p2, p1, p0, pushU32LE, pushU16LE, ByteArray.data_push, ByteArray.data_append]
  have hFull : pre ++ payload ++ suf =
      p4 ++ eLit.2 ++ eTok.2 ++ eLo.2 ++ eHi.2 ++ packed.extraLits ++ packed.extraMats ++ suf := by
    simp only [payload]
    rw [← hHdrEq]
    simp only [ByteArray.append_assoc]
  have hR0 : readByte (pre ++ payload ++ suf) pre.size = .ok (modesByte, p0.size) := by
    have hrew : pre ++ payload ++ suf = p0 ++ (pushU16LE ByteArray.empty seqs.size ++
        pushU32LE ByteArray.empty lits.size ++ pushU32LE ByteArray.empty packed.extraLits.size ++
        pushU32LE ByteArray.empty packed.extraMats.size ++
        eLit.2 ++ eTok.2 ++ eLo.2 ++ eHi.2 ++ packed.extraLits ++ packed.extraMats ++ suf) := by
      rw [hFull]
      simp only [p4, p3, p2, p1]
      rw [pushU32LE_append, pushU32LE_append, pushU32LE_append, pushU16LE_append]
      simp only [ByteArray.append_assoc]
    rw [hrew]
    simpa [p0] using readByte_push_append pre modesByte _
  have hR1 : readU16LE (pre ++ payload ++ suf) p0.size = .ok (seqs.size, p1.size) := by
    have hrew : pre ++ payload ++ suf = p1 ++ (pushU32LE ByteArray.empty lits.size ++
        pushU32LE ByteArray.empty packed.extraLits.size ++ pushU32LE ByteArray.empty packed.extraMats.size ++
        eLit.2 ++ eTok.2 ++ eLo.2 ++ eHi.2 ++ packed.extraLits ++ packed.extraMats ++ suf) := by
      rw [hFull]
      simp only [p4, p3, p2]
      rw [pushU32LE_append, pushU32LE_append, pushU32LE_append]
      simp only [ByteArray.append_assoc]
    rw [hrew]
    simpa [p1, pushU16LE_size] using readU16LE_pushU16LE p0 seqs.size hSeqLt16 _
  have hR2 : readU32LE (pre ++ payload ++ suf) p1.size = .ok (lits.size, p2.size) := by
    have hrew : pre ++ payload ++ suf = p2 ++ (pushU32LE ByteArray.empty packed.extraLits.size ++
        pushU32LE ByteArray.empty packed.extraMats.size ++
        eLit.2 ++ eTok.2 ++ eLo.2 ++ eHi.2 ++ packed.extraLits ++ packed.extraMats ++ suf) := by
      rw [hFull]
      simp only [p4, p3]
      rw [pushU32LE_append, pushU32LE_append]
      simp only [ByteArray.append_assoc]
    rw [hrew]
    simpa [p2, pushU32LE_size] using readU32LE_pushU32LE p1 lits.size hLitLt32 _
  have hR3 : readU32LE (pre ++ payload ++ suf) p2.size = .ok (packed.extraLits.size, p3.size) := by
    have hrew : pre ++ payload ++ suf = p3 ++ (pushU32LE ByteArray.empty packed.extraMats.size ++
        eLit.2 ++ eTok.2 ++ eLo.2 ++ eHi.2 ++ packed.extraLits ++ packed.extraMats ++ suf) := by
      rw [hFull]
      simp only [p4]
      rw [pushU32LE_append]
      simp only [ByteArray.append_assoc]
    rw [hrew]
    simpa [p3, pushU32LE_size] using readU32LE_pushU32LE p2 packed.extraLits.size hExLLt32 _
  have hR4 : readU32LE (pre ++ payload ++ suf) p3.size = .ok (packed.extraMats.size, p4.size) := by
    have hrew : pre ++ payload ++ suf = p4 ++ (eLit.2 ++ eTok.2 ++ eLo.2 ++ eHi.2 ++
        packed.extraLits ++ packed.extraMats ++ suf) := by
      rw [hFull]; simp only [ByteArray.append_assoc]
    rw [hrew]
    simpa [p4, pushU32LE_size] using readU32LE_pushU32LE p3 packed.extraMats.size hExMLt32 _
  let q1 := p4 ++ eLit.2
  let q2 := q1 ++ eTok.2
  let q3 := q2 ++ eLo.2
  let q4 := q3 ++ eHi.2
  let q5 := q4 ++ packed.extraLits
  let q6 := q5 ++ packed.extraMats
  have hDecLit : decodeStream eLit.1 lits.size (pre ++ payload ++ suf) p4.size = .ok (lits, q1.size) := by
    have hrew : pre ++ payload ++ suf = p4 ++ eLit.2 ++ (eTok.2 ++ eLo.2 ++ eHi.2 ++
        packed.extraLits ++ packed.extraMats ++ suf) := by
      rw [hFull]; simp only [ByteArray.append_assoc]
    rw [hrew]
    simpa [q1, eLit] using decodeStream_encodeStream lits hLitLt32 p4 _
  have hDecTok : decodeStream eTok.1 seqs.size (pre ++ payload ++ suf) q1.size = .ok (packed.tokens, q2.size) := by
    have hrew : pre ++ payload ++ suf = q1 ++ eTok.2 ++ (eLo.2 ++ eHi.2 ++
        packed.extraLits ++ packed.extraMats ++ suf) := by
      rw [hFull]; simp only [q1, ByteArray.append_assoc]
    rw [hrew]
    have hTokSz : packed.tokens.size = seqs.size := hPackSpec.tok_sz
    rw [← hTokSz]
    simpa [q2, eTok] using decodeStream_encodeStream packed.tokens (by omega) q1 _
  have hDecLo : decodeStream eLo.1 seqs.size (pre ++ payload ++ suf) q2.size = .ok (packed.offLo, q3.size) := by
    have hrew : pre ++ payload ++ suf = q2 ++ eLo.2 ++ (eHi.2 ++
        packed.extraLits ++ packed.extraMats ++ suf) := by
      rw [hFull]; simp only [q2, q1, ByteArray.append_assoc]
    rw [hrew]
    have hLoSz : packed.offLo.size = seqs.size := hPackSpec.lo_sz
    rw [← hLoSz]
    simpa [q3, eLo] using decodeStream_encodeStream packed.offLo (by omega) q2 _
  have hDecHi : decodeStream eHi.1 seqs.size (pre ++ payload ++ suf) q3.size = .ok (packed.offHi, q4.size) := by
    have hrew : pre ++ payload ++ suf = q3 ++ eHi.2 ++ (packed.extraLits ++ packed.extraMats ++ suf) := by
      rw [hFull]; simp only [q3, q2, q1, ByteArray.append_assoc]
    rw [hrew]
    have hHiSz : packed.offHi.size = seqs.size := hPackSpec.hi_sz
    rw [← hHiSz]
    simpa [q4, eHi] using decodeStream_encodeStream packed.offHi (by omega) q3 _
  have hReadExL : readBytes (pre ++ payload ++ suf) q4.size packed.extraLits.size = .ok (packed.extraLits, q5.size) := by
    have hrew : pre ++ payload ++ suf = q4 ++ packed.extraLits ++ (packed.extraMats ++ suf) := by
      rw [hFull]; simp only [q4, q3, q2, q1, ByteArray.append_assoc]
    rw [hrew]
    simpa [q5] using readBytes_append q4 packed.extraLits _
  have hReadExM : readBytes (pre ++ payload ++ suf) q5.size packed.extraMats.size = .ok (packed.extraMats, q6.size) := by
    have hrew : pre ++ payload ++ suf = q5 ++ packed.extraMats ++ suf := hFull
    rw [hrew]
    simpa [q6] using readBytes_append q5 packed.extraMats suf
  have hQ6Sz : q6.size = pre.size + payload.size := by
    have hEqQ6 : pre ++ payload = q6 := by
      simp only [q6, q5, q4, q3, q2, q1, payload]
      rw [← hHdrEq]
      simp only [ByteArray.append_assoc]
    rw [← hEqQ6, ByteArray.size_append]
  have hExec : execSequences blk.size seqs.size lits packed.tokens packed.offLo packed.offHi
      packed.extraLits packed.extraMats = .ok blk :=
    execSequences_packSequences blk seqs lits hPlan
  have hLitNotGt : ¬ (lits.size > blk.size) := by omega
  have hUnpack : unpackStreamModes modesByte = (eLit.1, eTok.1, eLo.1, eHi.1) :=
    unpackStreamModes_packStreamModes eLit.1 eTok.1 eLo.1 eHi.1
  unfold decodeBlockLZPayload
  simp only [bind, Except.bind, hR0, hUnpack, hR1, hR2, hR3, hR4,
    hLitNotGt, ↓reduceIte, hDecLit, hDecTok, hDecLo, hDecHi, hReadExL, hReadExM, hExec, hQ6Sz]

end NeonZ5
