import NeonZ5.Types
import NeonZ5.Stream
import NeonZ5.Proofs.Bytes

/-!
# Formal Proof of Interleaved Multi-Lane rANS (`RANS16` / `RANS32`) & Unified `Stream` Codec

Machine-checked proofs (zero `sorry`, zero extra axioms):
1. Frequency histogram & exact `sum freq = 1024` normalization (`buildFreqEntries_valid`)
2. `RansTable.ofEntries` slot-partition validity (`ransTable_ofEntries_valid`)
3. Frequency table wire serialization round-trip (`readFreqTable_pushFreqTable`)
4. Single-step rANS bijection & state-range preservation (`ransDecStep_ransEncStep`)
5. General `lanes > 0` interleaved rANS round-trip (`decodeRansPayload_encodeRansPayload`)
6. Unified columnar stream round-trip across `RAW`, `RLE`, `RANS16`, `RANS32` (`decodeStream_encodeStream`)
-/

namespace NeonZ5

/-! ### Small Core Helpers -/

theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  have ha : UInt8.ofNat a.toNat = a := UInt8.ofNat_toNat
  have hb : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  rw [← ha, ← hb, h]

theorem list_length_pos_of_ne_nil {α : Type _} {xs : List α} (h : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => simp

/-! ### Part A: Frequency Table Normalization (`sum freq = 1024`) -/

/-- Strictly ascending symbol order above optional lower bound `lo`. -/
def StrictlyAscFrom : Option Nat → List (UInt8 × Nat) → Prop
  | _, [] => True
  | none, (s, _) :: rest => StrictlyAscFrom (some s.toNat) rest
  | some p, (s, _) :: rest => p < s.toNat ∧ StrictlyAscFrom (some s.toNat) rest

/-- Validity of a normalized rANS frequency entry list. -/
structure EntriesValid (entries : List (UInt8 × Nat)) : Prop where
  ne_nil   : entries ≠ []
  len_le   : entries.length ≤ 256
  sorted   : StrictlyAscFrom none entries
  pos_le   : ∀ e ∈ entries, 1 ≤ e.2 ∧ e.2 ≤ ransM
  sum_eq   : sumFreqs entries = ransM

/-- Sum of `arr[0 .. k)`. -/
def sumArrPrefix (arr : Array Nat) : (k : Nat) → k ≤ arr.size → Nat
  | 0, _ => 0
  | k + 1, hk => sumArrPrefix arr k (by omega) + arr[k]'(by omega)

theorem sumArrPrefix_replicate_zero (n k : Nat) (hk : k ≤ n) :
    sumArrPrefix (Array.replicate n 0) k (by simp; exact hk) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumArrPrefix, Array.getElem_replicate]
    rw [ih (by omega)]

theorem sumArrPrefix_set_add (arr : Array Nat) (idx : Nat) (hIdx : idx < arr.size) (k : Nat) (hk : k ≤ arr.size) :
    sumArrPrefix (arr.set idx (arr[idx] + 1) hIdx) k (by simp; exact hk) =
      sumArrPrefix arr k hk + (if idx < k then 1 else 0) := by
  induction k with
  | zero => simp [sumArrPrefix]
  | succ m ih =>
    simp only [sumArrPrefix]
    rw [ih (by omega)]
    by_cases hEq : idx = m
    · subst hEq
      simp [Array.getElem_set_self]
      omega
    · have hNe : idx ≠ m := hEq
      rw [Array.getElem_set_ne hIdx (by omega) hNe]
      by_cases hlt : idx < m
      · have hlt2 : idx < m + 1 := by omega
        simp [hlt, hlt2]; omega
      · have hlt2 : ¬ idx < m + 1 := by omega
        simp [hlt, hlt2]

theorem countBytes_go_spec (data : ByteArray) (i : Nat) (hi : i ≤ data.size)
    (acc : Array Nat) (hSz : acc.size = 256)
    (hSum : sumArrPrefix acc 256 (by omega) = i)
    (hCov : ∀ j, (hj : j < i) → acc[data[j].toNat]'(by have := data[j].toNat_lt; omega) > 0) :
    let res := countBytes.go data i acc hSz
    sumArrPrefix res.val 256 (by rw [res.property]; exact Nat.le_refl 256) = data.size ∧
    ∀ j, (hj : j < data.size) → res.val[data[j].toNat]'(by have := data[j].toNat_lt; rw [res.property]; omega) > 0 := by
  unfold countBytes.go
  by_cases hlt : i < data.size
  · simp only [hlt, ↓reduceDIte]
    have hIdx : data[i].toNat < acc.size := by have := data[i].toNat_lt; omega
    let acc' := acc.set data[i].toNat (acc[data[i].toNat] + 1) hIdx
    have hSz' : acc'.size = 256 := by simp [acc', hSz]
    have hSum' : sumArrPrefix acc' 256 (by omega) = i + 1 := by
      have h1 := sumArrPrefix_set_add acc data[i].toNat hIdx 256 (by omega)
      have hlt256 : data[i].toNat < 256 := data[i].toNat_lt
      simpa [acc', hlt256, hSum] using h1
    have hCov' : ∀ j, (hj : j < i + 1) → acc'[data[j].toNat]'(by have := data[j].toNat_lt; omega) > 0 := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [acc', Array.getElem_set_self]
        omega
      · have hlti : j < i := by omega
        by_cases hEqB : data[i].toNat = data[j].toNat
        · simp only [acc', ← hEqB, Array.getElem_set_self]
          omega
        · simp only [acc']
          rw [Array.getElem_set_ne hIdx (by have := data[j].toNat_lt; omega) hEqB]
          exact hCov j hlti
    exact countBytes_go_spec data (i + 1) (by omega) acc' hSz' hSum' hCov'
  · simp only [hlt, ↓reduceDIte]
    have heq : i = data.size := by omega
    subst heq
    exact ⟨hSum, hCov⟩
termination_by data.size - i

theorem countBytes_spec (data : ByteArray) :
    let res := countBytes data
    sumArrPrefix res.val 256 (by rw [res.property]; exact Nat.le_refl 256) = data.size ∧
    ∀ j, (hj : j < data.size) → res.val[data[j].toNat]'(by have := data[j].toNat_lt; rw [res.property]; omega) > 0 := by
  unfold countBytes
  exact countBytes_go_spec data 0 (Nat.zero_le _) (Array.replicate 256 0) (by simp)
    (sumArrPrefix_replicate_zero 256 256 (Nat.le_refl 256))
    (fun j hj => by omega)

theorem strictlyAscFrom_weaken (a b : Nat) (hab : a < b) (xs : List (UInt8 × Nat))
    (h : StrictlyAscFrom (some b) xs) : StrictlyAscFrom (some a) xs := by
  cases xs with
  | nil => trivial
  | cons hd tl =>
    exact ⟨Nat.lt_trans hab h.1, h.2⟩

theorem strictlyAscFrom_none_of_some (p : Nat) (xs : List (UInt8 × Nat))
    (h : StrictlyAscFrom (some p) xs) : StrictlyAscFrom none xs := by
  cases xs with
  | nil => trivial
  | cons hd tl => exact h.2

def loForK (k : Nat) : Option Nat :=
  match k with
  | 0 => none
  | m + 1 => some m

theorem collectActiveAux_spec (counts : Array Nat) (hSz : counts.size = 256)
    (k : Nat) (hk : k ≤ 256) (acc : List (UInt8 × Nat))
    (hSort : StrictlyAscFrom (loForK k) acc)
    (hLen : acc.length + k ≤ 256)
    (hPos : ∀ e ∈ acc, e.2 > 0)
    (hCov : ∀ j, k ≤ j → (hj : j < 256) → counts[j]'(by omega) > 0 →
      (UInt8.ofNat j, counts[j]'(by omega)) ∈ acc) :
    let res := collectActiveAux counts hSz k hk acc
    StrictlyAscFrom none res ∧
    res.length ≤ 256 ∧
    sumFreqs res = sumArrPrefix counts k (by omega) + sumFreqs acc ∧
    (∀ e ∈ res, e.2 > 0) ∧
    (∀ j, (hj : j < 256) → counts[j]'(by omega) > 0 →
      (UInt8.ofNat j, counts[j]'(by omega)) ∈ res) := by
  induction k generalizing acc with
  | zero =>
    simp only [collectActiveAux, sumArrPrefix, Nat.zero_add]
    exact ⟨hSort, by omega, trivial, hPos, fun j hj hpos => hCov j (Nat.zero_le j) hj hpos⟩
  | succ m ih =>
    simp only [collectActiveAux]
    by_cases hc : counts[m]'(by omega) > 0
    · simp only [hc, ↓reduceIte]
      let c := counts[m]'(by omega)
      have hMod : (UInt8.ofNat m).toNat = m := by rw [UInt8.toNat_ofNat']; omega
      have hSort' : StrictlyAscFrom (loForK m) ((UInt8.ofNat m, c) :: acc) := by
        cases m with
        | zero =>
          simp only [loForK, StrictlyAscFrom, hMod]
          exact hSort
        | succ m' =>
          simp only [loForK, StrictlyAscFrom, hMod]
          exact ⟨by omega, hSort⟩
      have hPos' : ∀ e ∈ ((UInt8.ofNat m, c) :: acc), e.2 > 0 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hc
        · exact hPos e hmem
      have hCov' : ∀ j, m ≤ j → (hj : j < 256) → counts[j]'(by omega) > 0 →
          (UInt8.ofNat j, counts[j]'(by omega)) ∈ ((UInt8.ofNat m, c) :: acc) := by
        intro j hmj hj hpos
        by_cases hEq : j = m
        · subst hEq; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hCov j (by omega) hj hpos)
      have hRes := ih (by omega) ((UInt8.ofNat m, c) :: acc) hSort' (by simp; omega) hPos' hCov'
      refine ⟨hRes.1, hRes.2.1, ?_, hRes.2.2.2.1, hRes.2.2.2.2⟩
      rw [hRes.2.2.1]
      simp only [sumFreqs, sumArrPrefix, c]
      omega
    · simp only [hc, ↓reduceIte]
      have hc0 : counts[m]'(by omega) = 0 := by omega
      have hSort' : StrictlyAscFrom (loForK m) acc := by
        cases m with
        | zero => exact strictlyAscFrom_none_of_some 0 acc hSort
        | succ m' =>
          exact strictlyAscFrom_weaken m' (m' + 1) (by omega) acc hSort
      have hCov' : ∀ j, m ≤ j → (hj : j < 256) → counts[j]'(by omega) > 0 →
          (UInt8.ofNat j, counts[j]'(by omega)) ∈ acc := by
        intro j hmj hj hpos
        by_cases hEq : j = m
        · subst hEq; omega
        · exact hCov j (by omega) hj hpos
      have hRes := ih (by omega) acc hSort' (by omega) hPos hCov'
      refine ⟨hRes.1, hRes.2.1, ?_, hRes.2.2.2.1, hRes.2.2.2.2⟩
      rw [hRes.2.2.1]
      simp only [sumArrPrefix]
      omega

theorem div_add_div_le (a b n : Nat) : a / n + b / n ≤ (a + b) / n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [Nat.le_div_iff_mul_le hpos]
    rw [Nat.add_mul]
    have h1 : a / n * n ≤ a := Nat.div_mul_le_self a n
    have h2 : b / n * n ≤ b := Nat.div_mul_le_self b n
    omega

theorem sumFreqs_map_scaled (xs : List (UInt8 × Nat)) (rem n : Nat) :
    sumFreqs (xs.map (fun (s, c) => (s, 1 + (c * rem) / n))) ≤
      xs.length + (sumFreqs xs * rem) / n := by
  induction xs with
  | nil => simp [sumFreqs]
  | cons hd tl ih =>
    rcases hd with ⟨s, c⟩
    change (1 + (c * rem) / n) + sumFreqs (tl.map (fun (s, c) => (s, 1 + (c * rem) / n))) ≤
      (tl.length + 1) + ((c + sumFreqs tl) * rem) / n
    have hdiv := div_add_div_le (c * rem) (sumFreqs tl * rem) n
    have hmul : (c + sumFreqs tl) * rem = c * rem + sumFreqs tl * rem := Nat.add_mul c (sumFreqs tl) rem
    rw [hmul]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (by omega)

theorem maxFreqIdx_go_lt (entries : List (UInt8 × Nat)) (curIdx bestIdx bestVal : Nat)
    (hBest : bestIdx < curIdx + entries.length) :
    maxFreqIdx.go entries curIdx bestIdx bestVal < curIdx + entries.length := by
  induction entries generalizing curIdx bestIdx bestVal with
  | nil => simpa [maxFreqIdx.go] using hBest
  | cons hd tl ih =>
    rcases hd with ⟨s, f⟩
    simp only [maxFreqIdx.go, List.length_cons] at hBest ⊢
    split
    · have := ih (curIdx + 1) curIdx f (by omega)
      omega
    · have := ih (curIdx + 1) bestIdx bestVal (by omega)
      omega

theorem maxFreqIdx_lt (entries : List (UInt8 × Nat)) (hne : entries ≠ []) :
    maxFreqIdx entries < entries.length := by
  unfold maxFreqIdx
  have hpos : 0 < entries.length := list_length_pos_of_ne_nil hne
  simpa using maxFreqIdx_go_lt entries 0 0 0 (by omega)

theorem addAtIdx_length (idx delta : Nat) (xs : List (UInt8 × Nat)) :
    (addAtIdx idx delta xs).length = xs.length := by
  induction xs generalizing idx with
  | nil => simp [addAtIdx]
  | cons hd tl ih =>
    rcases hd with ⟨s, f⟩
    cases idx with
    | zero => simp [addAtIdx]
    | succ k => simp [addAtIdx, ih]

theorem addAtIdx_fst_map (idx delta : Nat) (xs : List (UInt8 × Nat)) :
    (addAtIdx idx delta xs).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing idx with
  | nil => simp [addAtIdx]
  | cons hd tl ih =>
    rcases hd with ⟨s, f⟩
    cases idx with
    | zero => simp [addAtIdx]
    | succ k => simp [addAtIdx, ih]

theorem strictlyAscFrom_of_map_fst {xs ys : List (UInt8 × Nat)}
    (hEq : xs.map Prod.fst = ys.map Prod.fst) (lo : Option Nat) :
    StrictlyAscFrom lo xs ↔ StrictlyAscFrom lo ys := by
  induction xs generalizing ys lo with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hEq
  | cons xh xt ih =>
    cases ys with
    | nil => simp at hEq
    | cons yh yt =>
      simp only [List.map_cons, List.cons.injEq] at hEq
      rcases xh with ⟨xsym, xf⟩
      rcases yh with ⟨ysym, yf⟩
      simp only at hEq
      rcases hEq with ⟨hsym, htl⟩
      subst hsym
      cases lo with
      | none => exact ih htl (some xsym.toNat)
      | some p =>
        simp only [StrictlyAscFrom]
        rw [ih htl (some xsym.toNat)]

theorem addAtIdx_sumFreqs (idx delta : Nat) (xs : List (UInt8 × Nat)) (hIdx : idx < xs.length) :
    sumFreqs (addAtIdx idx delta xs) = sumFreqs xs + delta := by
  induction xs generalizing idx with
  | nil => simp at hIdx
  | cons hd tl ih =>
    rcases hd with ⟨s, f⟩
    cases idx with
    | zero => simp [addAtIdx, sumFreqs]; omega
    | succ k =>
      simp only [addAtIdx, sumFreqs]
      rw [ih k (by simp at hIdx; omega)]
      omega

theorem addAtIdx_pos (idx delta : Nat) (xs : List (UInt8 × Nat))
    (hPos : ∀ e ∈ xs, 1 ≤ e.2) : ∀ e ∈ addAtIdx idx delta xs, 1 ≤ e.2 := by
  induction xs generalizing idx with
  | nil => intro e he; simp [addAtIdx] at he
  | cons hd tl ih =>
    rcases hd with ⟨s, f⟩
    cases idx with
    | zero =>
      intro e he
      simp only [addAtIdx, List.mem_cons] at he
      rcases he with rfl | hmem
      · have := hPos (s, f) (by simp); omega
      · exact hPos e (by simp [hmem])
    | succ k =>
      intro e he
      simp only [addAtIdx, List.mem_cons] at he
      rcases he with rfl | hmem
      · exact hPos (s, f) (by simp)
      · exact ih k (fun x hx => hPos x (by simp [hx])) e hmem

theorem entry_le_sumFreqs (xs : List (UInt8 × Nat)) (e : UInt8 × Nat) (he : e ∈ xs) :
    e.2 ≤ sumFreqs xs := by
  induction xs with
  | nil => simp at he
  | cons hd tl ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · simp [sumFreqs]
    · have := ih hmem; simp [sumFreqs]; omega

theorem mem_map_fst_iff (xs : List (UInt8 × Nat)) (s : UInt8) :
    s ∈ xs.map Prod.fst ↔ ∃ f, (s, f) ∈ xs := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨hs, hf⟩
    constructor
    · intro h
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact ⟨hf, by simp⟩
      · rcases ih.mp hmem with ⟨f, hf'⟩
        exact ⟨f, List.mem_cons_of_mem _ hf'⟩
    · intro ⟨f, hf'⟩
      rcases List.mem_cons.mp hf' with heq | hmem
      · cases heq; simp
      · exact List.mem_cons_of_mem _ (ih.mpr ⟨f, hmem⟩)

theorem buildFreqEntries_valid (data : ByteArray) (hNonEmpty : data.size > 0) :
    EntriesValid (buildFreqEntries data) ∧
    ∀ i, (hi : i < data.size) → ∃ f, (data[i], f) ∈ buildFreqEntries data := by
  unfold buildFreqEntries
  have ⟨hSumCnt, hCovCnt⟩ := countBytes_spec data
  generalize hCntEq : countBytes data = cntPair at hSumCnt hCovCnt ⊢
  rcases cntPair with ⟨counts, hSz⟩
  simp only at hSumCnt hCovCnt ⊢
  have hAct := collectActiveAux_spec counts hSz 256 (Nat.le_refl 256) []
    (by simp [StrictlyAscFrom]) (by simp) (fun _ h => by simp at h) (fun _ h1 h2 _ => by omega)
  let active := collectActive counts hSz
  have hActSort : StrictlyAscFrom none active := hAct.1
  have hActLen : active.length ≤ 256 := hAct.2.1
  have hActSum : sumFreqs active = data.size := by
    change sumFreqs (collectActiveAux counts hSz 256 (Nat.le_refl 256) []) = data.size
    rw [hAct.2.2.1]
    simp only [sumFreqs, Nat.add_zero]
    exact hSumCnt
  have hActCov : ∀ j, (hj : j < 256) → counts[j]'(by omega) > 0 →
      (UInt8.ofNat j, counts[j]'(by omega)) ∈ active := hAct.2.2.2.2
  have hActNe : active ≠ [] := by
    intro hNil
    have h0 := hCovCnt 0 hNonEmpty
    have hMem := hActCov data[0].toNat data[0].toNat_lt h0
    rw [hNil] at hMem
    simp at hMem
  let rem := ransM - active.length
  let scaled := active.map (fun (s, c) => (s, 1 + (c * rem) / data.size))
  have hScaledNe : scaled ≠ [] := by simp [scaled, hActNe]
  have hScaledLen : scaled.length = active.length := by simp [scaled]
  have hScaledFst : scaled.map Prod.fst = active.map Prod.fst := by
    simp [scaled, List.map_map, Function.comp_def]
  have hScaledSumLe : sumFreqs scaled ≤ ransM := by
    have h1 : sumFreqs scaled ≤ active.length + (sumFreqs active * rem) / data.size :=
      sumFreqs_map_scaled active rem data.size
    rw [hActSum, Nat.mul_div_cancel_left rem hNonEmpty] at h1
    have hM : ransM = 1024 := rfl
    omega
  have hBestLt : maxFreqIdx scaled < scaled.length := maxFreqIdx_lt scaled hScaledNe
  let final := addAtIdx (maxFreqIdx scaled) (ransM - sumFreqs scaled) scaled
  have hFinalSum : sumFreqs final = ransM := by
    change sumFreqs (addAtIdx (maxFreqIdx scaled) (ransM - sumFreqs scaled) scaled) = ransM
    rw [addAtIdx_sumFreqs _ _ _ hBestLt]
    omega
  have hFinalFst : final.map Prod.fst = active.map Prod.fst := by
    change (addAtIdx (maxFreqIdx scaled) (ransM - sumFreqs scaled) scaled).map Prod.fst = active.map Prod.fst
    rw [addAtIdx_fst_map, hScaledFst]
  have hFinalPos : ∀ e ∈ final, 1 ≤ e.2 := by
    apply addAtIdx_pos
    intro e he
    simp only [scaled, List.mem_map] at he
    rcases he with ⟨⟨s, c⟩, _, rfl⟩
    change 1 ≤ 1 + (c * rem) / data.size
    exact Nat.le_add_right 1 _
  change EntriesValid final ∧ ∀ i, (hi : i < data.size) → ∃ f, (data[i], f) ∈ final
  refine ⟨⟨?_, ?_, ?_, ?_, hFinalSum⟩, ?_⟩
  · intro hNil
    have hLen : final.length = active.length := by
      change (addAtIdx (maxFreqIdx scaled) (ransM - sumFreqs scaled) scaled).length = active.length
      rw [addAtIdx_length, hScaledLen]
    have hPosA : 0 < active.length := list_length_pos_of_ne_nil hActNe
    rw [hNil] at hLen
    simp at hLen
    omega
  · change (addAtIdx (maxFreqIdx scaled) (ransM - sumFreqs scaled) scaled).length ≤ 256
    rw [addAtIdx_length, hScaledLen]; exact hActLen
  · exact (strictlyAscFrom_of_map_fst hFinalFst none).mpr hActSort
  · intro e he
    refine ⟨hFinalPos e he, ?_⟩
    have hle := entry_le_sumFreqs final e he
    omega
  · intro i hi
    have hCntPos := hCovCnt i hi
    have hMemAct := hActCov (data[i]).toNat (data[i]).toNat_lt hCntPos
    have hByteEq : UInt8.ofNat (data[i]).toNat = data[i] := UInt8.ofNat_toNat
    rw [hByteEq] at hMemAct
    have hInFst : data[i] ∈ active.map Prod.fst :=
      (mem_map_fst_iff active data[i]).mpr ⟨_, hMemAct⟩
    rw [← hFinalFst] at hInFst
    exact (mem_map_fst_iff final data[i]).mp hInFst

/-! ### Part B: `RansTable.ofEntries` Validity -/

/-- Valid rANS lookup table invariant: every active symbol maps back from its `[cum, cum + freq)` slots. -/
def RansTable.Valid (tbl : RansTable) : Prop :=
  ∀ (s : UInt8),
    let f := tbl.freq[s.toNat]'(by have := s.toNat_lt; have := tbl.hFreqSz; omega)
    let c := tbl.cum[s.toNat]'(by have := s.toNat_lt; have := tbl.hCumSz; omega)
    f > 0 →
      f ≤ ransM ∧ c + f ≤ ransM ∧
      ∀ (r : Nat) (hr : r < f) (hSlot : c + r < tbl.symOfSlot.size),
        tbl.symOfSlot[c + r]'hSlot = s

theorem fillSlots_get_in (slots : Array UInt8) (hSz : slots.size = ransM)
    (sym : UInt8) (start count : Nat) (hRange : start + count ≤ ransM)
    (j : Nat) (hLo : start ≤ j) (hHi : j < start + count) :
    (fillSlots slots hSz sym start count).val[j]'(by rw [(fillSlots slots hSz sym start count).property]; omega) = sym := by
  induction count generalizing slots start with
  | zero => omega
  | succ c ih =>
    simp only [fillSlots]
    have hSt : start < ransM := by omega
    simp only [hSt, ↓reduceDIte]
    by_cases hEq : j = start
    · subst hEq
      have hRest : ∀ (sl : Array UInt8) (hs : sl.size = ransM) (st cnt : Nat) (idx : Nat),
          idx < st → (hi : idx < ransM) →
          (fillSlots sl hs sym st cnt).val[idx]'(by rw [(fillSlots sl hs sym st cnt).property]; omega) =
          sl[idx]'(by omega) := by
        intro sl hs st cnt idx hlt hi
        induction cnt generalizing sl st with
        | zero => rfl
        | succ m ihm =>
          simp only [fillSlots]
          by_cases hst : st < ransM
          · simp only [hst, ↓reduceDIte]
            rw [ihm _ _ (st + 1) (by omega)]
            exact Array.getElem_set_ne (by omega) (by omega) (by omega)
          · simp only [hst, ↓reduceDIte]
      rw [hRest _ _ (j + 1) c j (by omega) hSt]
      exact Array.getElem_set_self (by omega)
    · exact ih _ _ (start + 1) (by omega) (by omega) (by omega)

theorem fillSlots_get_out (slots : Array UInt8) (hSz : slots.size = ransM)
    (sym : UInt8) (start count : Nat) (j : Nat) (hj : j < ransM)
    (hOut : j < start ∨ start + count ≤ j) :
    (fillSlots slots hSz sym start count).val[j]'(by rw [(fillSlots slots hSz sym start count).property]; omega) =
      slots[j]'(by omega) := by
  induction count generalizing slots start with
  | zero => rfl
  | succ c ih =>
    simp only [fillSlots]
    by_cases hSt : start < ransM
    · simp only [hSt, ↓reduceDIte]
      have hOut' : j < start + 1 ∨ start + 1 + c ≤ j := by omega
      rw [ih _ _ (start + 1) hOut']
      have hNe : start ≠ j := by omega
      exact Array.getElem_set_ne (by omega) (by omega) hNe
    · simp only [hSt, ↓reduceDIte]

theorem strictlyAscFrom_lt_all (p : Nat) (xs : List (UInt8 × Nat))
    (hSort : StrictlyAscFrom (some p) xs) :
    ∀ e ∈ xs, p < e.1.toNat := by
  induction xs generalizing p with
  | nil => intro e he; simp at he
  | cons hd tl ih =>
    rcases hd with ⟨s, f⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact hSort.1
    · exact Nat.lt_trans hSort.1 (ih s.toNat hSort.2 e hmem)

theorem ransTable_ofEntries_go_spec (entries : List (UInt8 × Nat)) (lo : Option Nat)
    (runCum : Nat) (freq : Array Nat) (hf : freq.size = 256)
    (cum : Array Nat) (hc : cum.size = 256)
    (slots : Array UInt8) (hs : slots.size = ransM)
    (hSort : StrictlyAscFrom lo entries)
    (hPos : ∀ e ∈ entries, 1 ≤ e.2)
    (hSum : runCum + sumFreqs entries = ransM)
    (hPrevZero : ∀ e ∈ entries, freq[e.1.toNat]'(by have := e.1.toNat_lt; omega) = 0)
    (hPrevValid : ∀ (s : UInt8),
      let f := freq[s.toNat]'(by have := s.toNat_lt; omega)
      let c := cum[s.toNat]'(by have := s.toNat_lt; omega)
      f > 0 →
        c + f ≤ runCum ∧
        (∀ e ∈ entries, e.1 ≠ s) ∧
        ∀ (r : Nat) (_hr : r < f) (hSlot : c + r < slots.size), slots[c + r]'hSlot = s) :
    let tbl := RansTable.ofEntries.go entries runCum freq hf cum hc slots hs
    RansTable.Valid tbl ∧
    ∀ e ∈ entries, tbl.freq[e.1.toNat]'(by have := e.1.toNat_lt; have := tbl.hFreqSz; omega) = e.2 := by
  induction entries generalizing lo runCum freq cum slots with
  | nil =>
    simp only [RansTable.ofEntries.go]
    refine ⟨?_, fun e he => by simp at he⟩
    intro s f c hfPos
    have hv := hPrevValid s hfPos
    have hRun : runCum = ransM := by simp [sumFreqs] at hSum; exact hSum
    have hcf : c + f ≤ runCum := hv.1
    refine ⟨by omega, by omega, ?_⟩
    intro r hr hSlot
    exact hv.2.2 r hr hSlot
  | cons hd tl ih =>
    rcases hd with ⟨sym, f⟩
    simp only [RansTable.ofEntries.go]
    have hSortTl : StrictlyAscFrom (some sym.toNat) tl := by
      cases lo with
      | none => exact hSort
      | some p => exact hSort.2
    have hDistinct : ∀ e ∈ tl, e.1 ≠ sym := by
      intro e he hEq
      have hlt := strictlyAscFrom_lt_all sym.toNat tl hSortTl e he
      rw [hEq] at hlt
      omega
    have hfPos : 1 ≤ f := hPos (sym, f) (by simp)
    have hPosTl : ∀ e ∈ tl, 1 ≤ e.2 := fun e he => hPos e (by simp [he])
    have hSumTl : (runCum + f) + sumFreqs tl = ransM := by
      simp [sumFreqs] at hSum; omega
    have hIdxF : sym.toNat < freq.size := by have := sym.toNat_lt; omega
    have hIdxC : sym.toNat < cum.size := by have := sym.toNat_lt; omega
    let freq' := freq.set sym.toNat f hIdxF
    let cum' := cum.set sym.toNat runCum hIdxC
    let slots' := fillSlots slots hs sym runCum f
    have hFreq'Sz : freq'.size = 256 := by simp [freq', hf]
    have hCum'Sz : cum'.size = 256 := by simp [cum', hc]
    have hPrevZero' : ∀ e ∈ tl, freq'[e.1.toNat]'(by have := e.1.toNat_lt; omega) = 0 := by
      intro e he
      have hNe : sym.toNat ≠ e.1.toNat := by
        intro hEq
        exact hDistinct e he (uint8_eq_of_toNat_eq hEq.symm)
      simp only [freq']
      rw [Array.getElem_set_ne hIdxF (by have := e.1.toNat_lt; omega) hNe]
      exact hPrevZero e (by simp [he])
    have hPrevValid' : ∀ (s : UInt8),
        let f' := freq'[s.toNat]'(by have := s.toNat_lt; omega)
        let c' := cum'[s.toNat]'(by have := s.toNat_lt; omega)
        f' > 0 →
          c' + f' ≤ runCum + f ∧
          (∀ e ∈ tl, e.1 ≠ s) ∧
          ∀ (r : Nat) (hr : r < f') (hSlot : c' + r < slots'.val.size), slots'.val[c' + r]'hSlot = s := by
      intro s f' c' hfp
      by_cases hEq : s = sym
      · subst hEq
        have hfEq : f' = f := by simp [f', freq', Array.getElem_set_self]
        have hcEq : c' = runCum := by simp [c', cum', Array.getElem_set_self]
        rw [hfEq, hcEq]
        refine ⟨Nat.le_refl _, hDistinct, ?_⟩
        intro r hr _
        exact fillSlots_get_in slots hs s runCum f (by omega) (runCum + r) (by omega) (by omega)
      · have hNe : sym.toNat ≠ s.toNat := by
          intro h; exact hEq (uint8_eq_of_toNat_eq h.symm)
        have hfEq : f' = freq[s.toNat]'(by have := s.toNat_lt; omega) := by
          simp only [f', freq']
          exact Array.getElem_set_ne hIdxF (by have := s.toNat_lt; omega) hNe
        have hcEq : c' = cum[s.toNat]'(by have := s.toNat_lt; omega) := by
          simp only [c', cum']
          exact Array.getElem_set_ne hIdxC (by have := s.toNat_lt; omega) hNe
        rw [hfEq] at hfp
        have hv := hPrevValid s hfp
        rw [hfEq, hcEq]
        refine ⟨by omega, fun e he => hv.2.1 e (by simp [he]), ?_⟩
        intro r hr _
        have hcrLt : cum[s.toNat]'(by have := s.toNat_lt; omega) + r < runCum := by
          have := hv.1; omega
        rw [fillSlots_get_out slots hs sym runCum f _ (by omega) (Or.inl hcrLt)]
        exact hv.2.2 r hr (by omega)
    have hRes := ih (some sym.toNat) (runCum + f) freq' hFreq'Sz
      cum' hCum'Sz slots'.val slots'.property
      hSortTl hPosTl hSumTl hPrevZero' hPrevValid'
    refine ⟨hRes.1, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · have hPres : ∀ (xs : List (UInt8 × Nat)) (rc : Nat)
          (fr : Array Nat) (hfr : fr.size = 256)
          (cm : Array Nat) (hcm : cm.size = 256)
          (sl : Array UInt8) (hsl : sl.size = ransM),
          (∀ x ∈ xs, x.1 ≠ sym) →
          (RansTable.ofEntries.go xs rc fr hfr cm hcm sl hsl).freq[sym.toNat]'(by
            have := sym.toNat_lt
            have := (RansTable.ofEntries.go xs rc fr hfr cm hcm sl hsl).hFreqSz
            omega) = fr[sym.toNat]'(by have := sym.toNat_lt; omega) := by
        intro xs
        induction xs with
        | nil => intro _ _ _ _ _ _ _ _; rfl
        | cons xh xt ihx =>
          intro rc fr hfr cm hcm sl hsl hDis
          simp only [RansTable.ofEntries.go]
          rw [ihx _ _ _ _ _ _ _ (fun x hx => hDis x (by simp [hx]))]
          have hNe : xh.1.toNat ≠ sym.toNat := by
            intro h; exact hDis xh (by simp) (uint8_eq_of_toNat_eq h)
          exact Array.getElem_set_ne (by have := xh.1.toNat_lt; omega) (by have := sym.toNat_lt; omega) hNe
      rw [hPres tl (runCum + f) freq' hFreq'Sz cum' hCum'Sz slots'.val slots'.property hDistinct]
      simp [freq', Array.getElem_set_self]
    · exact hRes.2 e hmem

theorem ransTable_ofEntries_valid (entries : List (UInt8 × Nat)) (hValid : EntriesValid entries) :
    let tbl := RansTable.ofEntries entries
    RansTable.Valid tbl ∧
    ∀ e ∈ entries, tbl.freq[e.1.toNat]'(by have := e.1.toNat_lt; have := tbl.hFreqSz; omega) = e.2 := by
  unfold RansTable.ofEntries
  exact ransTable_ofEntries_go_spec entries none 0
    (Array.replicate 256 0) (by simp)
    (Array.replicate 256 0) (by simp)
    (Array.replicate ransM 0) (by simp [ransM])
    hValid.sorted
    (fun e he => (hValid.pos_le e he).1)
    (by simp [hValid.sum_eq])
    (fun e _ => by simp)
    (fun s h => by simp at h)

/-! ### Part C: Frequency Table Wire Round-Trip -/

theorem pushFreqVal_append (pre : ByteArray) (f : Nat) :
    pushFreqVal pre f = pre ++ pushFreqVal ByteArray.empty f := by
  unfold pushFreqVal
  by_cases hlt : f - 1 < 128
  · simp only [hlt, ↓reduceIte]
    exact ByteArray.push_eq_append pre _
  · simp only [hlt, ↓reduceIte]
    apply ByteArray.ext
    apply Array.ext'
    simp [ByteArray.data_push, ByteArray.data_append]

theorem readFreqVal_pushFreqVal (pre : ByteArray) (f : Nat) (hLo : 1 ≤ f) (hHi : f ≤ ransM) (suf : ByteArray) :
    readFreqVal (pushFreqVal pre f ++ suf) pre.size = .ok (f, (pushFreqVal pre f).size) := by
  unfold readFreqVal pushFreqVal
  have hM : ransM = 1024 := rfl
  by_cases hlt : f - 1 < 128
  · simp only [hlt, ↓reduceIte]
    rw [readByte_push_append]
    have hVal : (UInt8.ofNat (f - 1)).toNat = f - 1 := by
      rw [UInt8.toNat_ofNat']; omega
    simp only [bind, Except.bind, hVal, hlt, ↓reduceIte, ByteArray.size_push]
    congr 1; congr 1; omega
  · simp only [hlt, ↓reduceIte]
    have hb0 : readByte (((pre.push (UInt8.ofNat (128 + (f - 1) % 128))).push
        (UInt8.ofNat ((f - 1) / 128))) ++ suf) pre.size =
        .ok (UInt8.ofNat (128 + (f - 1) % 128), pre.size + 1) := by
      rw [ByteArray.push_eq_append (pre.push _), ByteArray.append_assoc]
      exact readByte_push_append pre _ _
    rw [hb0]
    have hVal0 : (UInt8.ofNat (128 + (f - 1) % 128)).toNat = 128 + (f - 1) % 128 := by
      rw [UInt8.toNat_ofNat']; omega
    have hNotLt : ¬ (128 + (f - 1) % 128 < 128) := by omega
    have hsz1 : (pre.push (UInt8.ofNat (128 + (f - 1) % 128))).size = pre.size + 1 := ByteArray.size_push
    have hb1 : readByte (((pre.push (UInt8.ofNat (128 + (f - 1) % 128))).push
        (UInt8.ofNat ((f - 1) / 128))) ++ suf) (pre.size + 1) =
        .ok (UInt8.ofNat ((f - 1) / 128), pre.size + 2) := by
      rw [← hsz1]
      simpa [hsz1, Nat.add_assoc] using
        readByte_push_append (pre.push (UInt8.ofNat (128 + (f - 1) % 128))) (UInt8.ofNat ((f - 1) / 128)) suf
    have hVal1 : (UInt8.ofNat ((f - 1) / 128)).toNat = (f - 1) / 128 := by
      rw [UInt8.toNat_ofNat']; omega
    simp only [bind, Except.bind, hVal0, hNotLt, ↓reduceIte, hb1, hVal1]
    have hRec : 128 + (f - 1) % 128 - 128 + 128 * ((f - 1) / 128) = f - 1 := by omega
    have hCond : 128 ≤ f - 1 ∧ f - 1 < ransM := by omega
    rw [hRec]
    simp only [hCond, and_self, ↓reduceIte, ByteArray.size_push]
    have hPlus1 : f - 1 + 1 = f := by omega
    have hSzEq : pre.size + 2 = pre.size + 1 + 1 := by omega
    rw [hPlus1, hSzEq]

theorem pushFreqEntriesAux_append (pre : ByteArray) (entries : List (UInt8 × Nat)) :
    pushFreqEntriesAux pre entries = pre ++ pushFreqEntriesAux ByteArray.empty entries := by
  induction entries generalizing pre with
  | nil => simp [pushFreqEntriesAux]
  | cons hd tl ih =>
    rcases hd with ⟨s, f⟩
    simp only [pushFreqEntriesAux]
    rw [ih (pushFreqVal (pre.push s) f), ih (pushFreqVal (ByteArray.empty.push s) f)]
    rw [pushFreqVal_append (pre.push s) f, pushFreqVal_append (ByteArray.empty.push s) f]
    rw [ByteArray.push_eq_append pre s]
    simp only [ByteArray.append_assoc]

theorem readFreqEntriesAux_pushFreqEntriesAux (pre : ByteArray)
    (entries : List (UInt8 × Nat)) (prev : Option Nat) (acc : List (UInt8 × Nat))
    (hSort : StrictlyAscFrom prev entries)
    (hPos : ∀ e ∈ entries, 1 ≤ e.2 ∧ e.2 ≤ ransM) (suf : ByteArray) :
    readFreqEntriesAux (pushFreqEntriesAux pre entries ++ suf) entries.length prev pre.size acc =
      .ok (acc.reverse ++ entries, (pushFreqEntriesAux pre entries).size) := by
  induction entries generalizing pre prev acc with
  | nil =>
    simp [readFreqEntriesAux, pushFreqEntriesAux]
  | cons hd tl ih =>
    rcases hd with ⟨s, f⟩
    simp only [List.length_cons, readFreqEntriesAux, pushFreqEntriesAux]
    have hb : readByte (pushFreqEntriesAux (pushFreqVal (pre.push s) f) tl ++ suf) pre.size =
        .ok (s, pre.size + 1) := by
      rw [pushFreqEntriesAux_append (pushFreqVal (pre.push s) f) tl,
          pushFreqVal_append (pre.push s) f, ByteArray.append_assoc, ByteArray.append_assoc]
      exact readByte_push_append pre s _
    rw [hb]
    simp only [bind, Except.bind]
    have hfBounds := hPos (s, f) (by simp)
    have hReadF : readFreqVal (pushFreqEntriesAux (pushFreqVal (pre.push s) f) tl ++ suf) (pre.size + 1) =
        .ok (f, (pushFreqVal (pre.push s) f).size) := by
      have hsz : (pre.push s).size = pre.size + 1 := ByteArray.size_push
      rw [← hsz, pushFreqEntriesAux_append (pushFreqVal (pre.push s) f) tl, ByteArray.append_assoc]
      exact readFreqVal_pushFreqVal (pre.push s) f hfBounds.1 hfBounds.2 _
    have hSortTl : StrictlyAscFrom (some s.toNat) tl := by
      cases prev with
      | none => exact hSort
      | some p => exact hSort.2
    have hPosTl : ∀ e ∈ tl, 1 ≤ e.2 ∧ e.2 ≤ ransM := fun e he => hPos e (by simp [he])
    cases prev with
    | none =>
      simp only [hReadF]
      rw [ih (pushFreqVal (pre.push s) f) (some s.toNat) ((s, f) :: acc) hSortTl hPosTl]
      simp [List.append_assoc]
    | some p =>
      have hlt : p < s.toNat := hSort.1
      simp only [hlt, ↓reduceIte, hReadF]
      rw [ih (pushFreqVal (pre.push s) f) (some s.toNat) ((s, f) :: acc) hSortTl hPosTl]
      simp [List.append_assoc]

theorem pushFreqTable_append (pre : ByteArray) (entries : List (UInt8 × Nat)) :
    pushFreqTable pre entries = pre ++ pushFreqTable ByteArray.empty entries := by
  unfold pushFreqTable
  rw [pushFreqEntriesAux_append, pushFreqEntriesAux_append (ByteArray.empty.push _)]
  rw [ByteArray.push_eq_append pre, ByteArray.append_assoc]

theorem readFreqTable_pushFreqTable (pre : ByteArray) (entries : List (UInt8 × Nat))
    (hValid : EntriesValid entries) (suf : ByteArray) :
    readFreqTable (pushFreqTable pre entries ++ suf) pre.size =
      .ok (entries, (pushFreqTable pre entries).size) := by
  unfold readFreqTable pushFreqTable
  have hLenPos : 1 ≤ entries.length := list_length_pos_of_ne_nil hValid.ne_nil
  have hLenLe : entries.length ≤ 256 := hValid.len_le
  have hb : readByte (pushFreqEntriesAux (pre.push (UInt8.ofNat (entries.length - 1))) entries ++ suf) pre.size =
      .ok (UInt8.ofNat (entries.length - 1), pre.size + 1) := by
    rw [pushFreqEntriesAux_append, ByteArray.append_assoc]
    exact readByte_push_append pre _ _
  rw [hb]
  simp only [bind, Except.bind]
  have hCnt : (UInt8.ofNat (entries.length - 1)).toNat + 1 = entries.length := by
    rw [UInt8.toNat_ofNat']; omega
  rw [hCnt]
  have hsz : (pre.push (UInt8.ofNat (entries.length - 1))).size = pre.size + 1 := ByteArray.size_push
  rw [← hsz]
  rw [readFreqEntriesAux_pushFreqEntriesAux _ entries none [] hValid.sorted hValid.pos_le suf]
  simp [hValid.sum_eq]

/-! ### Part D: Single-Step rANS Bijection -/

theorem ransEncStep_bounds (tbl : RansTable) (hValid : RansTable.Valid tbl)
    (sym : UInt8) (hSymPos : tbl.freq[sym.toNat]'(by have := sym.toNat_lt; have := tbl.hFreqSz; omega) > 0)
    (x : Nat) (hxLo : ransL ≤ x) (hxHi : x < ransL * ransB)
    (words : List Nat) (hWords : ∀ w ∈ words, w < ransB) :
    let (xNew, words') := ransEncStep tbl sym x words
    ransL ≤ xNew ∧ xNew < ransL * ransB ∧ (∀ w ∈ words', w < ransB) ∧
    words'.length ≤ words.length + 1 := by
  unfold ransEncStep
  have hInv := hValid sym hSymPos
  let f := tbl.freq[sym.toNat]'(by have := sym.toNat_lt; have := tbl.hFreqSz; omega)
  let c := tbl.cum[sym.toNat]'(by have := sym.toNat_lt; have := tbl.hCumSz; omega)
  have hM : ransM = 1024 := rfl
  have hL : ransL = 65536 := rfl
  have hB : ransB = 65536 := rfl
  have hLM : ransLDivM = 64 := rfl
  have hCf : c + f ≤ 1024 := hInv.2.1
  change (match (if x ≥ ransLDivM * ransB * f then (x / ransB, x % ransB :: words) else (x, words)) with
    | (x', words') =>
      let xNew := (x' / f) * ransM + c + (x' % f)
      ransL ≤ xNew ∧ xNew < ransL * ransB ∧ (∀ w ∈ words', w < ransB) ∧
      words'.length ≤ words.length + 1)
  by_cases hRenorm : x ≥ ransLDivM * ransB * f
  · simp only [hRenorm, ↓reduceIte]
    have hLo' : 64 * f ≤ x / 65536 := by
      have : 64 * f * 65536 ≤ x := by simp only [hLM, hB] at hRenorm; omega
      exact (Nat.le_div_iff_mul_le (by decide)).mpr this
    have hHi' : x / 65536 < 65536 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simp only [hL, hB] at hxHi; omega)
    have hHiMax : x / 65536 < 64 * 65536 * f := by
      have h1 : 1 ≤ f := hSymPos
      have h2 : 65536 ≤ 64 * 65536 * f := by
        calc 65536 ≤ 64 * 65536 := by omega
        _ = 64 * 65536 * 1 := by omega
        _ ≤ 64 * 65536 * f := Nat.mul_le_mul_left _ h1
      omega
    have hDivLo : 64 ≤ (x / 65536) / f :=
      (Nat.le_div_iff_mul_le hSymPos).mpr hLo'
    have hDivHi : (x / 65536) / f < 64 * 65536 :=
      (Nat.div_lt_iff_lt_mul hSymPos).mpr hHiMax
    have hModLt : (x / 65536) % f < f := Nat.mod_lt _ hSymPos
    refine ⟨?_, ?_, ?_, by simp⟩
    · simp only [hL, hM, hB]; omega
    · simp only [hL, hM, hB]; omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact Nat.mod_lt x (by decide)
      · exact hWords w hmem
  · simp only [hRenorm, ↓reduceIte]
    have hLo' : 64 * f ≤ x := by
      have hfLe : f ≤ 1024 := hInv.1
      have : 64 * f ≤ 64 * 1024 := Nat.mul_le_mul_left 64 hfLe
      simp only [hL] at hxLo
      omega
    have hDivLo : 64 ≤ x / f :=
      (Nat.le_div_iff_mul_le hSymPos).mpr hLo'
    have hDivHi : x / f < 64 * 65536 :=
      (Nat.div_lt_iff_lt_mul hSymPos).mpr (by simp only [hLM, hB] at hRenorm; omega)
    have hModLt : x % f < f := Nat.mod_lt _ hSymPos
    refine ⟨?_, ?_, hWords, by omega⟩
    · simp only [hL, hM]; omega
    · simp only [hL, hM, hB]; omega

theorem ransDecStep_ransEncStep (tbl : RansTable) (hValid : RansTable.Valid tbl)
    (sym : UInt8) (hSymPos : tbl.freq[sym.toNat]'(by have := sym.toNat_lt; have := tbl.hFreqSz; omega) > 0)
    (x : Nat) (hxLo : ransL ≤ x) (hxHi : x < ransL * ransB)
    (words : List Nat) (hWords : ∀ w ∈ words, w < ransB)
    (pre suf : ByteArray) (wPrefix : List Nat) (hWPre : ∀ w ∈ wPrefix, w < ransB) :
    let (xNew, words') := ransEncStep tbl sym x words
    let allWords := wPrefix ++ words'
    let src := pushU16List pre allWords ++ suf
    ransDecStep tbl xNew src pre.size allWords.length wPrefix.length =
      .ok (sym, x, wPrefix.length + (words'.length - words.length)) := by
  have hInv := hValid sym hSymPos
  let f := tbl.freq[sym.toNat]'(by have := sym.toNat_lt; have := tbl.hFreqSz; omega)
  let c := tbl.cum[sym.toNat]'(by have := sym.toNat_lt; have := tbl.hCumSz; omega)
  have hM : ransM = 1024 := rfl
  have hL : ransL = 65536 := rfl
  have hB : ransB = 65536 := rfl
  have hCf : c + f ≤ 1024 := hInv.2.1
  have hHelper : ∀ (x' : Nat),
      let xNew := (x' / f) * ransM + c + (x' % f)
      xNew % ransM = c + x' % f ∧ xNew / ransM = x' / f := by
    intro x'
    have hrem : c + x' % f < ransM := by
      have : x' % f < f := Nat.mod_lt _ hSymPos
      omega
    have hrew : (x' / f) * ransM + c + x' % f = (c + x' % f) + ransM * (x' / f) := by
      rw [Nat.mul_comm (x' / f) ransM]; omega
    constructor
    · rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
    · rw [hrew, Nat.add_mul_div_left _ _ (by decide : 0 < ransM), Nat.div_eq_of_lt hrem, Nat.zero_add]
  unfold ransEncStep
  change (match (if x ≥ ransLDivM * ransB * f then (x / ransB, x % ransB :: words) else (x, words)) with
    | (x', words') =>
      let xNew := (x' / f) * ransM + c + (x' % f)
      let allWords := wPrefix ++ words'
      let src := pushU16List pre allWords ++ suf
      ransDecStep tbl xNew src pre.size allWords.length wPrefix.length =
        .ok (sym, x, wPrefix.length + (words'.length - words.length)))
  by_cases hRenorm : x ≥ ransLDivM * ransB * f
  · simp only [hRenorm, ↓reduceIte]
    have ⟨hMod, hDiv⟩ := hHelper (x / ransB)
    have hSymRec : tbl.symOfSlot[((x / ransB / f) * ransM + c + (x / ransB) % f) % ransM]'(by
        have := tbl.hSlotSz; have := Nat.mod_lt ((x / ransB / f) * ransM + c + (x / ransB) % f) (by decide : 0 < ransM); omega) = sym := by
      have hModLt : (x / ransB) % f < f := Nat.mod_lt _ hSymPos
      have hSlotBound : c + (x / ransB) % f < tbl.symOfSlot.size := by
        have := tbl.hSlotSz; omega
      have hSpec := hInv.2.2 ((x / ransB) % f) hModLt hSlotBound
      simpa [hMod] using hSpec
    have hx'Rec : f * (((x / ransB / f) * ransM + c + (x / ransB) % f) / ransM) +
        (((x / ransB / f) * ransM + c + (x / ransB) % f) % ransM - c) = x / ransB := by
      rw [hDiv, hMod]
      have hSub : c + (x / ransB) % f - c = (x / ransB) % f := by omega
      rw [hSub]
      exact Nat.div_add_mod (x / ransB) f
    have hx'Lt : x / ransB < ransL := by
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < ransB)).mpr (by simpa [Nat.mul_comm] using hxHi)
    unfold ransDecStep
    simp only [hSymRec]
    have hx'Rec2 : tbl.freq[sym.toNat]'(by have := sym.toNat_lt; have := tbl.hFreqSz; omega) *
        (((x / ransB / f) * ransM + c + (x / ransB) % f) / ransM) +
        (((x / ransB / f) * ransM + c + (x / ransB) % f) % ransM -
          tbl.cum[sym.toNat]'(by have := sym.toNat_lt; have := tbl.hCumSz; omega)) = x / ransB := hx'Rec
    simp only [hx'Rec2, hx'Lt, ↓reduceIte]
    have hIdxLt : wPrefix.length < (wPrefix ++ (x % ransB) :: words).length := by simp
    simp only [hIdxLt, ↓reduceIte]
    have hAllLt : ∀ w ∈ (wPrefix ++ (x % ransB) :: words), w < 65536 := by
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · exact hWPre w h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Nat.mod_lt x (by decide)
        · exact hWords w h3
    rw [readU16LE_pushU16List_get pre (wPrefix ++ (x % ransB) :: words) hAllLt wPrefix.length hIdxLt suf]
    have hGet : (wPrefix ++ (x % ransB) :: words)[wPrefix.length]'hIdxLt = x % ransB := by
      simp
    rw [hGet]
    have hxFull : (x / ransB) * ransB + x % ransB = x := by
      rw [Nat.mul_comm (x / ransB) ransB]
      exact Nat.div_add_mod x ransB
    simp [hxFull]
  · simp only [hRenorm, ↓reduceIte]
    have ⟨hMod, hDiv⟩ := hHelper x
    have hSymRec : tbl.symOfSlot[((x / f) * ransM + c + x % f) % ransM]'(by
        have := tbl.hSlotSz; have := Nat.mod_lt ((x / f) * ransM + c + x % f) (by decide : 0 < ransM); omega) = sym := by
      have hModLt : x % f < f := Nat.mod_lt _ hSymPos
      have hSlotBound : c + x % f < tbl.symOfSlot.size := by
        have := tbl.hSlotSz; omega
      have hSpec := hInv.2.2 (x % f) hModLt hSlotBound
      simpa [hMod] using hSpec
    have hxRec : f * (((x / f) * ransM + c + x % f) / ransM) +
        (((x / f) * ransM + c + x % f) % ransM - c) = x := by
      rw [hDiv, hMod]
      have hSub : c + x % f - c = x % f := by omega
      rw [hSub]
      exact Nat.div_add_mod x f
    have hxNotLt : ¬ (x < ransL) := by omega
    unfold ransDecStep
    simp only [hSymRec]
    have hxRec2 : tbl.freq[sym.toNat]'(by have := sym.toNat_lt; have := tbl.hFreqSz; omega) *
        (((x / f) * ransM + c + x % f) / ransM) +
        (((x / f) * ransM + c + x % f) % ransM -
          tbl.cum[sym.toNat]'(by have := sym.toNat_lt; have := tbl.hCumSz; omega)) = x := hxRec
    simp only [hxRec2, hxNotLt, ↓reduceIte]
    simp

/-! ### Part E: Multi-Lane (`lanes > 0`) Loop Round-Trip -/

theorem decodeRansLoop_split (lanes : Nat) (hLanes : lanes > 0) (tbl : RansTable)
    (n : Nat) (src : ByteArray) (wordsBase numWords : Nat)
    (i : Nat) (hi : i ≤ n) (states : Array Nat) (hSt : states.size = lanes)
    (wordIdx : Nat) (out : ByteArray)
    (outN : ByteArray) (stN : Array Nat) (wN : Nat)
    (hFirst : decodeRansLoop lanes hLanes tbl n src wordsBase numWords i states hSt wordIdx out =
      .ok (outN, stN, wN)) :
    ∃ (hStN : stN.size = lanes),
      decodeRansLoop lanes hLanes tbl (n + 1) src wordsBase numWords i states hSt wordIdx out =
        let lane := n % lanes
        have hLane : lane < stN.size := by have := Nat.mod_lt n hLanes; omega
        match ransDecStep tbl (stN[lane]'hLane) src wordsBase numWords wN with
        | .error e => .error e
        | .ok (sym, xPrev, wN') =>
          .ok (outN.push sym, stN.set lane xPrev hLane, wN') := by
  by_cases hlt : i < n
  · unfold decodeRansLoop at hFirst
    simp only [hlt, ↓reduceDIte] at hFirst
    have hlt1 : i < n + 1 := by omega
    cases hStep : ransDecStep tbl (states[i % lanes]'(by have := Nat.mod_lt i hLanes; omega)) src wordsBase numWords wordIdx with
    | error e =>
      simp [hStep] at hFirst
    | ok res =>
      rcases res with ⟨sym, xPrev, wNext⟩
      simp only [hStep] at hFirst
      have ⟨hStN, hRec⟩ := decodeRansLoop_split lanes hLanes tbl n src wordsBase numWords
        (i + 1) (by omega)
        (states.set (i % lanes) xPrev (by have := Nat.mod_lt i hLanes; omega))
        (by simp [hSt]) wNext (out.push sym) outN stN wN hFirst
      refine ⟨hStN, ?_⟩
      rw [decodeRansLoop]
      simp only [hlt1, ↓reduceDIte, hStep]
      exact hRec
  · have hEq : i = n := by omega
    subst hEq
    unfold decodeRansLoop at hFirst
    simp only [Nat.lt_irrefl, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hFirst
    rcases hFirst with ⟨rfl, rfl, rfl⟩
    refine ⟨hSt, ?_⟩
    rw [decodeRansLoop]
    have hlt1 : i < i + 1 := Nat.lt_succ_self i
    simp only [hlt1, ↓reduceDIte]
    cases hStep : ransDecStep tbl (states[i % lanes]'(by have := Nat.mod_lt i hLanes; omega)) src wordsBase numWords wordIdx with
    | error e => rfl
    | ok res =>
      rcases res with ⟨sym, xPrev, wNext⟩
      unfold decodeRansLoop
      simp only [Nat.lt_irrefl, ↓reduceDIte]
termination_by n - i

theorem encodeRansLoop_invariants (lanes : Nat) (hLanes : lanes > 0) (tbl : RansTable)
    (hValid : RansTable.Valid tbl) (data : ByteArray)
    (hCov : ∀ j, (hj : j < data.size) →
      tbl.freq[data[j].toNat]'(by have := data[j].toNat_lt; have := tbl.hFreqSz; omega) > 0)
    (idx : Nat) (hIdx : idx ≤ data.size)
    (states : Array Nat) (hSt : states.size = lanes)
    (hStBounds : ∀ v ∈ states.toList, ransL ≤ v ∧ v < ransL * ransB)
    (words : List Nat) (hWords : ∀ w ∈ words, w < ransB) :
    let res := encodeRansLoop lanes hLanes tbl data idx hIdx states hSt words
    (∀ v ∈ res.1.val.toList, ransL ≤ v ∧ v < ransL * ransB) ∧
    (∀ w ∈ res.2, w < ransB) ∧
    ∃ newWords, res.2 = newWords ++ words ∧ newWords.length ≤ idx := by
  induction idx generalizing states words with
  | zero =>
    simp only [encodeRansLoop]
    exact ⟨hStBounds, hWords, [], by simp, Nat.le_refl 0⟩
  | succ k ih =>
    simp only [encodeRansLoop]
    have hkLt : k < data.size := by omega
    have hLane : k % lanes < states.size := by have := Nat.mod_lt k hLanes; omega
    have hxBounds := hStBounds _ (Array.getElem_mem_toList hLane)
    have hStep := ransEncStep_bounds tbl hValid (data[k]'hkLt) (hCov k hkLt)
      (states[k % lanes]'hLane) hxBounds.1 hxBounds.2 words hWords
    generalize hStepEq : ransEncStep tbl (data[k]'hkLt) (states[k % lanes]'hLane) words = step at hStep ⊢
    rcases step with ⟨xNew, words1⟩
    simp only at hStep
    have hSt'Bounds : ∀ v ∈ (states.set (k % lanes) xNew hLane).toList, ransL ≤ v ∧ v < ransL * ransB := by
      intro v hv
      rw [Array.mem_toList_iff] at hv
      rcases Array.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
      by_cases hEq : k % lanes = j
      · subst hEq
        simp only [Array.getElem_set_self]
        exact ⟨hStep.1, hStep.2.1⟩
      · rw [Array.getElem_set_ne hLane (by simp at hj; exact hj) hEq]
        exact hStBounds _ (Array.getElem_mem_toList (by simp at hj; exact hj))
    have hRes := ih (by omega) (states.set (k % lanes) xNew hLane) (by simp [hSt]) hSt'Bounds words1 hStep.2.2.1
    refine ⟨hRes.1, hRes.2.1, ?_⟩
    rcases hRes.2.2 with ⟨nw, hNwEq, hNwLen⟩
    have hStepSuffix : ∃ pref, words1 = pref ++ words ∧ pref.length ≤ 1 := by
      have h2 := congrArg Prod.snd hStepEq
      simp only [ransEncStep] at h2
      split at h2
      · exact ⟨[(states[k % lanes]'hLane) % ransB], by rw [← h2]; simp, by simp⟩
      · exact ⟨[], by rw [← h2]; simp, by simp⟩
    rcases hStepSuffix with ⟨pref, hPrefEq, hPrefLen⟩
    refine ⟨nw ++ pref, ?_, ?_⟩
    · rw [hNwEq, hPrefEq, List.append_assoc]
    · simp; omega

theorem decodeRansLoop_encodeRansLoop (lanes : Nat) (hLanes : lanes > 0) (tbl : RansTable)
    (hValid : RansTable.Valid tbl) (data : ByteArray)
    (hCov : ∀ j, (hj : j < data.size) →
      tbl.freq[data[j].toNat]'(by have := data[j].toNat_lt; have := tbl.hFreqSz; omega) > 0)
    (idx : Nat) (hIdx : idx ≤ data.size)
    (states : Array Nat) (hSt : states.size = lanes)
    (hStBounds : ∀ v ∈ states.toList, ransL ≤ v ∧ v < ransL * ransB)
    (words : List Nat) (hWords : ∀ w ∈ words, w < ransB)
    (pre suf : ByteArray) :
    let res := encodeRansLoop lanes hLanes tbl data idx hIdx states hSt words
    let src := pushU16List pre res.2 ++ suf
    decodeRansLoop lanes hLanes tbl idx src pre.size res.2.length 0 res.1.val res.1.property 0 ByteArray.empty =
      .ok (data.extract 0 idx, states, res.2.length - words.length) := by
  induction idx generalizing states words with
  | zero =>
    simp only [encodeRansLoop]
    unfold decodeRansLoop
    simp
  | succ k ih =>
    simp only [encodeRansLoop]
    have hkLt : k < data.size := by omega
    have hLane : k % lanes < states.size := by have := Nat.mod_lt k hLanes; omega
    have hxBounds := hStBounds _ (Array.getElem_mem_toList hLane)
    have hStep := ransEncStep_bounds tbl hValid (data[k]'hkLt) (hCov k hkLt)
      (states[k % lanes]'hLane) hxBounds.1 hxBounds.2 words hWords
    have hStepDecRaw := ransDecStep_ransEncStep tbl hValid (data[k]'hkLt) (hCov k hkLt)
      (states[k % lanes]'hLane) hxBounds.1 hxBounds.2 words hWords pre suf
    let xNew := (ransEncStep tbl (data[k]'hkLt) (states[k % lanes]'hLane) words).1
    let words1 := (ransEncStep tbl (data[k]'hkLt) (states[k % lanes]'hLane) words).2
    let states1 := states.set (k % lanes) xNew hLane
    have hSt1 : states1.size = lanes := by simp [states1, hSt]
    have hSt1Bounds : ∀ v ∈ states1.toList, ransL ≤ v ∧ v < ransL * ransB := by
      intro v hv
      rw [Array.mem_toList_iff] at hv
      rcases Array.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
      by_cases hEq : k % lanes = j
      · subst hEq; simp only [states1, Array.getElem_set_self]; exact ⟨hStep.1, hStep.2.1⟩
      · simp only [states1]
        rw [Array.getElem_set_ne hLane (by simp [states1] at hj; exact hj) hEq]
        exact hStBounds _ (Array.getElem_mem_toList (by simp [states1] at hj; exact hj))
    have hInv := encodeRansLoop_invariants lanes hLanes tbl hValid data hCov k (by omega)
      states1 hSt1 hSt1Bounds words1 hStep.2.2.1
    rcases hInv.2.2 with ⟨wPrefix, hWordsEq, _⟩
    have hFirst := ih (by omega) states1 hSt1 hSt1Bounds words1 hStep.2.2.1
    let res := encodeRansLoop lanes hLanes tbl data k (by omega) states1 hSt1 words1
    have ⟨_, hSplit⟩ := decodeRansLoop_split lanes hLanes tbl k
      (pushU16List pre res.2 ++ suf) pre.size res.2.length 0 (Nat.zero_le k)
      res.1.val res.1.property 0 ByteArray.empty
      (data.extract 0 k) states1 (res.2.length - words1.length) hFirst
    change decodeRansLoop lanes hLanes tbl (k + 1) (pushU16List pre res.2 ++ suf)
      pre.size res.2.length 0 res.1.val res.1.property 0 ByteArray.empty =
      .ok (data.extract 0 (k + 1), states, res.2.length - words.length)
    rw [hSplit]
    have hWPreLt : ∀ w ∈ wPrefix, w < ransB := by
      intro w hw
      exact hInv.2.1 w (by rw [hWordsEq]; exact List.mem_append_left _ hw)
    have hLenDiff : res.2.length - words1.length = wPrefix.length := by
      rw [hWordsEq]; simp
    have hStepDec := hStepDecRaw wPrefix hWPreLt
    have hLaneSt1 : states1[k % lanes]'(by simp [states1]; exact hLane) = xNew := by
      simp [states1, Array.getElem_set_self]
    have hStepDec' : ransDecStep tbl (states1[k % lanes]'(by have := Nat.mod_lt k hLanes; omega))
        (pushU16List pre res.2 ++ suf) pre.size res.2.length (res.2.length - words1.length) =
        .ok (data[k]'hkLt, states[k % lanes]'hLane, wPrefix.length + (words1.length - words.length)) := by
      rw [hLaneSt1, hLenDiff]
      simpa [res, xNew, words1, hWordsEq] using hStepDec
    dsimp only
    rw [hStepDec']
    simp only
    have hRestore : states1.set (k % lanes) (states[k % lanes]'hLane)
        (by have := Nat.mod_lt k hLanes; omega) = states := by
      apply Array.ext
      · simp [states1]
      · intro j hj1 hj2
        by_cases hEq : k % lanes = j
        · subst hEq; simp [Array.getElem_set_self]
        · rw [Array.getElem_set_ne (by simp [states1]; exact hLane) (by simp [states1]; exact hj2) hEq]
          simp only [states1]
          rw [Array.getElem_set_ne hLane hj2 hEq]
    have hWordsLenLe : words.length ≤ words1.length := by
      simp only [words1, ransEncStep]
      split <;> simp
    have hFinalWIdx : wPrefix.length + (words1.length - words.length) = res.2.length - words.length := by
      rw [hWordsEq]; simp; omega
    rw [ByteArray.extract_push_next data k hkLt, hRestore, hFinalWIdx]

theorem checkFinalStates_go_rep (lanes i : Nat) :
    checkFinalStates.go (Array.replicate lanes ransL) i = true := by
  unfold checkFinalStates.go
  by_cases hlt : i < (Array.replicate lanes ransL).size
  · simp only [hlt, ↓reduceDIte, Array.getElem_replicate, beq_self_eq_true, ↓reduceIte]
    exact checkFinalStates_go_rep lanes (i + 1)
  · simp only [hlt, ↓reduceDIte]
termination_by lanes - i
decreasing_by
  simp at hlt
  omega

theorem checkFinalStates_replicate (lanes : Nat) :
    checkFinalStates (Array.replicate lanes ransL) = true :=
  checkFinalStates_go_rep lanes 0

/-- Master theorem for `lanes`-way interleaved rANS (covers both `RANS16` and `RANS32`). -/
theorem decodeRansPayload_encodeRansPayload (lanes : Nat) (hLanes : lanes > 0)
    (data : ByteArray) (hSize : data.size < 4294967296) (pre suf : ByteArray) :
    decodeRansPayload lanes hLanes data.size
      (pre ++ encodeRansPayload lanes hLanes data ++ suf) pre.size =
      .ok (data, pre.size + (encodeRansPayload lanes hLanes data).size) := by
  unfold decodeRansPayload encodeRansPayload
  by_cases hZero : data.size = 0
  · have hEmpty : data = ByteArray.empty := by
      apply ByteArray.ext; apply Array.ext <;> simp [hZero]
    simp [hEmpty]
  · have hPos : data.size > 0 := Nat.pos_of_ne_zero hZero
    have hBeqFalse : (data.size == 0) = false := by
      cases h : data.size == 0 with
      | false => rfl
      | true => exact absurd (eq_of_beq h) hZero
    simp only [hBeqFalse, Bool.false_eq_true, ↓reduceIte]
    let entries := buildFreqEntries data
    let tbl := RansTable.ofEntries entries
    have ⟨hEntriesValid, hEntriesCov⟩ := buildFreqEntries_valid data hPos
    have ⟨hTblValid, hTblFreq⟩ := ransTable_ofEntries_valid entries hEntriesValid
    have hDataCov : ∀ j, (hj : j < data.size) →
        tbl.freq[data[j].toNat]'(by have := data[j].toNat_lt; have := tbl.hFreqSz; omega) > 0 := by
      intro j hj
      rcases hEntriesCov j hj with ⟨f, hfMem⟩
      have hEq : tbl.freq[data[j].toNat]'(by have := data[j].toNat_lt; have := tbl.hFreqSz; omega) = f :=
        hTblFreq (data[j], f) hfMem
      have hPosF := (hEntriesValid.pos_le (data[j], f) hfMem).1
      omega
    let initStates := Array.replicate lanes ransL
    have hInitBounds : ∀ v ∈ initStates.toList, ransL ≤ v ∧ v < ransL * ransB := by
      intro v hv
      have hEq : v = ransL := by
        rw [Array.mem_toList_iff] at hv
        rcases Array.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
        simp [initStates]
      subst hEq
      constructor <;> decide
    let loopRes := encodeRansLoop lanes hLanes tbl data data.size (Nat.le_refl _) initStates (by simp [initStates]) []
    have hLoopInv := encodeRansLoop_invariants lanes hLanes tbl hTblValid data hDataCov
      data.size (Nat.le_refl _) initStates (by simp [initStates]) hInitBounds [] (fun _ h => by simp at h)
    have hWordsLenLt : loopRes.2.length < 4294967296 := by
      rcases hLoopInv.2.2 with ⟨nw, hEq, hLe⟩
      simp at hEq
      change loopRes.2.length < 4294967296
      rw [hEq]; omega
    let p1 := pushFreqTable pre entries
    let p2 := pushU32List p1 loopRes.1.val.toList
    let p3 := pushU32LE p2 loopRes.2.length
    let p4 := pushU16List p3 loopRes.2
    let payload := pushU16List (pushU32LE (pushU32List (pushFreqTable ByteArray.empty entries)
        loopRes.1.val.toList) loopRes.2.length) loopRes.2
    have hBufEq : pre ++ payload ++ suf = p4 ++ suf := by
      simp only [p4, p3, p2, p1, payload]
      rw [pushU16List_append, pushU16List_append (pushU32LE _ _)]
      rw [pushU32LE_append, pushU32LE_append (pushU32List _ _)]
      rw [pushU32List_append, pushU32List_append (pushFreqTable _ _)]
      rw [pushFreqTable_append pre entries]
      simp only [ByteArray.append_assoc]
    have hP4Size : p4.size = pre.size + payload.size := by
      have h1 : pre ++ payload = p4 := by
        have h2 : pre ++ payload ++ ByteArray.empty = p4 ++ ByteArray.empty := by
          simp only [p4, p3, p2, p1, payload]
          rw [pushU16List_append, pushU16List_append (pushU32LE _ _)]
          rw [pushU32LE_append, pushU32LE_append (pushU32List _ _)]
          rw [pushU32List_append, pushU32List_append (pushFreqTable _ _)]
          rw [pushFreqTable_append pre entries]
          simp only [ByteArray.append_assoc]
        simpa using h2
      rw [← h1, ByteArray.size_append]
    have hReadTbl : readFreqTable (p4 ++ suf) pre.size = .ok (entries, p1.size) := by
      have hrew : p4 ++ suf = p1 ++ (pushU32List ByteArray.empty loopRes.1.val.toList ++
          pushU32LE ByteArray.empty loopRes.2.length ++ pushU16List ByteArray.empty loopRes.2 ++ suf) := by
        simp only [p4, p3, p2]
        rw [pushU16List_append, pushU32LE_append, pushU32List_append]
        simp only [ByteArray.append_assoc]
      rw [hrew]
      exact readFreqTable_pushFreqTable pre entries hEntriesValid _
    have hReadSt : readInitStates (p4 ++ suf) p1.size lanes = .ok (loopRes.1, p2.size) := by
      have hrew : p4 ++ suf = p2 ++ (pushU32LE ByteArray.empty loopRes.2.length ++
          pushU16List ByteArray.empty loopRes.2 ++ suf) := by
        simp only [p4, p3]
        rw [pushU16List_append, pushU32LE_append]
        simp only [ByteArray.append_assoc]
      have hStSz : loopRes.1.val.size = lanes := loopRes.1.property
      have hBounds32 : ∀ v ∈ loopRes.1.val.toList, ransL ≤ v ∧ v < 4294967296 := by
        intro v hv
        have hb := hLoopInv.1 v hv
        exact ⟨hb.1, hb.2⟩
      rw [hrew]
      have hP2Sz : p2.size = p1.size + 4 * lanes := by
        simp [p2, pushU32List_size, hStSz]
      rw [hP2Sz]
      cases hLR : loopRes.1 with
      | mk val prop =>
        subst prop
        have hB : ∀ v ∈ val.toList, ransL ≤ v ∧ v < 4294967296 := by
          simpa [hLR] using hBounds32
        have hR := readInitStates_pushU32List p1 val hB
          (pushU32LE ByteArray.empty loopRes.2.length ++ pushU16List ByteArray.empty loopRes.2 ++ suf)
        simpa [p2, hLR] using hR
    have hReadNW : readU32LE (p4 ++ suf) p2.size = .ok (loopRes.2.length, p3.size) := by
      have hrew : p4 ++ suf = p3 ++ (pushU16List ByteArray.empty loopRes.2 ++ suf) := by
        simp only [p4]
        rw [pushU16List_append, ByteArray.append_assoc]
      rw [hrew]
      have hP3Sz : p3.size = p2.size + 4 := pushU32LE_size p2 _
      rw [hP3Sz]
      exact readU32LE_pushU32LE p2 loopRes.2.length hWordsLenLt _
    have hDecLoop := decodeRansLoop_encodeRansLoop lanes hLanes tbl hTblValid data hDataCov
      data.size (Nat.le_refl _) initStates (by simp [initStates]) hInitBounds [] (fun _ h => by simp at h) p3 suf
    have hWordsEnd : p3.size + 2 * loopRes.2.length = p4.size := by
      simp [p4, pushU16List_size]
    have hWordsEndLe : p3.size + 2 * loopRes.2.length ≤ (p4 ++ suf).size := by
      rw [hWordsEnd]; simp
    change (do
      let (entries', pos1) ← readFreqTable (pre ++ payload ++ suf) pre.size
      let tbl' := RansTable.ofEntries entries'
      let (⟨st', hSt'⟩, pos2) ← readInitStates (pre ++ payload ++ suf) pos1 lanes
      let (numWords, pos3) ← readU32LE (pre ++ payload ++ suf) pos2
      let wordsEnd := pos3 + 2 * numWords
      if wordsEnd ≤ (pre ++ payload ++ suf).size then
        let (out, finalStates, wordsUsed) ←
          decodeRansLoop lanes hLanes tbl' data.size (pre ++ payload ++ suf) pos3 numWords 0 st' hSt' 0 ByteArray.empty
        if wordsUsed != numWords then .error .ransTrailingWords
        else if !checkFinalStates finalStates then .error .ransFinalStateMismatch
        else .ok (out, wordsEnd)
      else .error .ransTruncatedWords) = .ok (data, pre.size + payload.size)
    rw [hBufEq]
    simp only [bind, Except.bind, hReadTbl, hReadSt, hReadNW, hWordsEndLe, ↓reduceIte]
    have hDecLoop' : decodeRansLoop lanes hLanes tbl data.size (p4 ++ suf) p3.size loopRes.2.length
        0 loopRes.1.val loopRes.1.property 0 ByteArray.empty =
        .ok (data, initStates, loopRes.2.length) := by
      simpa [p4, loopRes, ByteArray.extract_full] using hDecLoop
    rw [hDecLoop']
    have hChk : checkFinalStates initStates = true := checkFinalStates_replicate lanes
    simp [hChk, hWordsEnd, hP4Size]

/-! ### Part F: Unified `decodeStream` / `encodeStream` Round-Trip -/

theorem decodeStream_encodeStream (data : ByteArray) (hSize : data.size < 4294967296)
    (pre suf : ByteArray) :
    let (mode, payload) := encodeStream data
    decodeStream mode data.size (pre ++ payload ++ suf) pre.size =
      .ok (data, pre.size + payload.size) := by
  unfold encodeStream
  by_cases hZero : data.size = 0
  · have hEmpty : data = ByteArray.empty := by
      apply ByteArray.ext; apply Array.ext <;> simp [hZero]
    simp only [hEmpty, ByteArray.size_empty, beq_self_eq_true, ↓reduceDIte, decodeStream]
    simpa using readBytes_append pre ByteArray.empty suf
  · have hBeqFalse : (data.size == 0) = false := by
      cases h : data.size == 0 with
      | false => rfl
      | true => exact absurd (eq_of_beq h) hZero
    have hPos : data.size > 0 := Nat.pos_of_ne_zero hZero
    simp only [hBeqFalse, Bool.false_eq_true, ↓reduceDIte]
    by_cases hRle : data.size ≥ 2 ∧ allEqualByte data (data[0]'hPos) = true
    · simp only [hRle.1, hRle.2, decide_true, Bool.and_self, ↓reduceIte, decodeStream, hBeqFalse,
        Bool.false_eq_true]
      have hPush : pre ++ ByteArray.empty.push (data[0]'hPos) ++ suf =
          pre.push (data[0]'hPos) ++ suf := by
        rw [← ByteArray.push_eq_append]
      rw [hPush, readByte_push_append]
      simp only [bind, Except.bind]
      rw [replicateByte_eq_of_allEqualByte data (data[0]'hPos) hRle.2]
      simp
    · have hRleBool : (decide (data.size ≥ 2) && allEqualByte data (data[0]'hPos)) = false := by
        cases h1 : decide (data.size ≥ 2)
        · rfl
        · cases h2 : allEqualByte data (data[0]'hPos)
          · rfl
          · exfalso
            have hge : data.size ≥ 2 := of_decide_eq_true h1
            exact hRle ⟨hge, h2⟩
      simp only [hRleBool, Bool.false_eq_true, ↓reduceIte]
      by_cases hBig : data.size ≥ 2048
      · simp only [hBig, ↓reduceIte]
        by_cases hSmall : (encodeRansPayload rans32Lanes (by decide) data).size < data.size
        · simp only [hSmall, ↓reduceIte, decodeStream]
          exact decodeRansPayload_encodeRansPayload rans32Lanes (by decide) data hSize pre suf
        · simp only [hSmall, ↓reduceIte, decodeStream]
          exact readBytes_append pre data suf
      · simp only [hBig, ↓reduceIte]
        by_cases hMed : data.size ≥ 128
        · simp only [hMed, ↓reduceIte]
          by_cases hSmall : (encodeRansPayload rans16Lanes (by decide) data).size < data.size
          · simp only [hSmall, ↓reduceIte, decodeStream]
            exact decodeRansPayload_encodeRansPayload rans16Lanes (by decide) data hSize pre suf
          · simp only [hSmall, ↓reduceIte, decodeStream]
            exact readBytes_append pre data suf
        · simp only [hMed, ↓reduceIte, decodeStream]
          exact readBytes_append pre data suf

end NeonZ5
