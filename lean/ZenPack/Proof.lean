import ZenPack.Codec

namespace ZenPack

/-! ## 1. Bytes: "`s` occurs in `a` at offset `i`" -/

theorem byteAt_eq {a : ByteArray} {i : Nat} (h : i < a.size) : byteAt a i = a[i] := by
  simp [byteAt, h]

theorem ext_byteAt {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ i, i < a.size → byteAt a i = byteAt b i) : a = b := by
  apply ByteArray.ext_getElem hs
  intro i hi hi'
  have := h i hi
  rwa [byteAt_eq hi, byteAt_eq hi'] at this

def At (a : ByteArray) (i : Nat) (s : ByteArray) : Prop := a.extract i (i + s.size) = s

theorem At.append {a : ByteArray} {i : Nat} {s t : ByteArray} (h : At a i (s ++ t)) :
    At a i s ∧ At a (i + s.size) t := by
  unfold At at h ⊢
  rw [ByteArray.size_append] at h
  constructor
  · have := congrArg (·.extract 0 s.size) h
    simp only [ByteArray.extract_extract, ByteArray.extract_append_eq_left rfl] at this
    rwa [Nat.add_zero, Nat.min_eq_left (by omega)] at this
  · have := congrArg (·.extract s.size (s.size + t.size)) h
    simp only [ByteArray.extract_extract, ByteArray.extract_append_eq_right rfl rfl] at this
    rwa [Nat.min_eq_left (by omega), ← Nat.add_assoc] at this

theorem at_mid (p s t : ByteArray) : At (p ++ (s ++ t)) p.size s := by
  unfold At
  have := @ByteArray.extract_append_size_add p (s ++ t) 0 s.size
  rw [Nat.add_zero] at this
  rw [this, ByteArray.extract_append_eq_left rfl]

theorem At.bound {a : ByteArray} {i : Nat} {s : ByteArray} (h : At a i s) (h0 : 0 < s.size) :
    i + s.size ≤ a.size := by
  have := congrArg ByteArray.size h
  rw [ByteArray.size_extract] at this
  omega

theorem At.byteAt {a : ByteArray} {i : Nat} {s : ByteArray} (h : At a i s) {k : Nat}
    (hk : k < s.size) : ZenPack.byteAt a (i + k) = ZenPack.byteAt s k := by
  have hb := h.bound (by omega)
  rw [byteAt_eq (by omega), byteAt_eq hk]
  have h2 : k < (a.extract i (i + s.size)).size := by rw [ByteArray.size_extract]; omega
  rw [← ByteArray.getElem_extract h2]
  congr 1

theorem rd_of_at {a : ByteArray} {i : Nat} {b : UInt8} (h : At a i [b].toByteArray) :
    rd a i = .ok b.toNat := by
  have hs : ([b].toByteArray).size = 1 := by simp
  have hb := h.bound (by omega)
  have := h.byteAt (k := 0) (by omega)
  rw [Nat.add_zero, byteAt_eq (by omega), byteAt_eq (by omega)] at this
  unfold rd
  rw [dite_eq_left (by omega), this]
  simp

@[simp] theorem size_le (w v : Nat) : (le w v).size = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [le, ih]; omega

theorem rdLE_of_at {a : ByteArray} : ∀ {w i v : Nat}, At a i (le w v) →
    rdLE a w i = .ok (v % 256 ^ w)
  | 0, i, v, _ => by simp [rdLE, Nat.mod_one]
  | w + 1, i, v, h => by
    rw [le] at h
    have ⟨h1, h2⟩ := h.append
    have hs : ([UInt8.ofNat v].toByteArray).size = 1 := by simp
    rw [hs] at h2
    simp only [rdLE, rd_of_at h1, rdLE_of_at h2, bind, Except.bind, pure, Except.pure]
    rw [UInt8.toNat_ofNat', show 256 ^ (w + 1) = 256 * 256 ^ w by rw [Nat.pow_succ, Nat.mul_comm],
      Nat.mod_mul]

@[simp] theorem size_chunk (mode raw : Nat) (p : ByteArray) :
    (chunk mode raw p).size = 8 + p.size := by
  simp [chunk]; omega

theorem readChunk_of_at {a : ByteArray} {i mode raw : Nat} {p : ByteArray}
    (h : At a i (chunk mode raw p)) (hm : mode < 256) (hr : raw ≤ blockMax)
    (hp : p.size < 2 ^ 24) : readChunk a i = .ok ⟨mode, raw, p⟩ := by
  have hb := h.bound (by simp; omega)
  rw [size_chunk] at hb
  have ⟨h1, h⟩ := At.append h
  have ⟨h2, h⟩ := h.append
  have ⟨h3, h4⟩ := h.append
  simp only [size_le] at h2 h3 h4
  unfold At at h4
  simp only [readChunk, rdLE_of_at h1, rdLE_of_at h2, rdLE_of_at h3, bind, Except.bind, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw]
  rw [Nat.mod_eq_of_lt (a := raw) (by simp only [blockMax] at hr; omega),
    Nat.mod_eq_of_lt (a := p.size) (by omega), Nat.mod_eq_of_lt (a := mode) (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [show i + 1 + 3 + 4 = i + 8 by omega] at h4
  rw [h4]

/-! ## 2. rANS -/

theorem start_mono (f : Nat → Nat) {s n : Nat} (h : s < n) : start f s + f s ≤ start f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [start]
    by_cases hs : s = n
    · subst hs; omega
    · have := ih (by omega); omega

theorem size_slots (f : Nat → Nat) (n : Nat) : (slots f n).size = start f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [slots, start, ih]

theorem slots_getD (f : Nat → Nat) {s n r : Nat} (h : s < n) (hr : r < f s) :
    (slots f n).getD (start f s + r) 0 = s := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hsz := size_slots f n
    by_cases hs : s = n
    · subst hs
      simp [slots, Array.getD_eq_getD_getElem?, hsz, hr]
    · have h1 := start_mono f (show s < n by omega)
      have := ih (by omega)
      rw [Array.getD_eq_getD_getElem?] at this ⊢
      rwa [slots, Array.getElem?_append_left (by omega)]

theorem getD_table (g : Nat → Nat) {i n : Nat} (h : i < n) :
    ((Array.range n).map g).getD i 0 = g i := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- One symbol: decoding undoes encoding, and the decoder refills exactly when the encoder spilled.
`f` is the symbol's frequency, `b` its first slot, `x` the lane state before encoding. -/
theorem rans_step {f b x : Nat} (hf : 0 < f) (hb : f + b ≤ 256) (hx : 256 ≤ x) (hx' : x < 65536) :
    let y := if 256 * f ≤ x then x / 256 else x
    let z := y / f * 256 + (y % f + b)
    (256 ≤ z ∧ z < 65536) ∧ z % 256 = b + y % f ∧ f * (z / 256) + (z % 256 - b) = y ∧
      (y < 256 ↔ 256 * f ≤ x) ∧ (256 * f ≤ x → y * 256 + x % 256 = x) := by
  intro y z
  have hy : f ≤ y ∧ y < 256 * f := by
    simp only [y]; split
    · constructor
      · rw [Nat.le_div_iff_mul_le (by omega)]; omega
      · have : x / 256 < 256 := by omega
        omega
    · omega
  have hm : y % f < f := Nat.mod_lt _ hf
  have hd1 : 1 ≤ y / f := by rw [Nat.le_div_iff_mul_le hf]; omega
  have hd2 : y / f < 256 := by rw [Nat.div_lt_iff_lt_mul hf]; exact hy.2
  have hz1 : z % 256 = b + y % f := by simp only [z]; omega
  have hz2 : z / 256 = y / f := by simp only [z]; omega
  refine ⟨⟨by simp only [z]; omega, by simp only [z]; omega⟩, hz1, ?_, ?_, ?_⟩
  · rw [hz1, hz2, Nat.add_sub_cancel_left, Nat.div_add_mod]
  · simp only [y]; split <;> omega
  · intro h; simp only [y, ite_eq_left h]; omega

/-- All 64 lane states are in the normalised interval. -/
def StOK (st : Array Nat) : Prop :=
  st.size = lanes ∧ ∀ j, j < lanes → 256 ≤ st.getD j 0 ∧ st.getD j 0 < 65536

/-- `a` ends with the reversal of `rev`. -/
def EndsRev (a rev : ByteArray) : Prop :=
  rev.size ≤ a.size ∧ ∀ t, t < rev.size → byteAt a (a.size - 1 - t) = byteAt rev t

theorem getD_set (st : Array Nat) {i : Nat} (j v : Nat) (h : i < st.size) :
    (st.setIfInBounds i v).getD j 0 = if i = j then v else st.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split <;> simp_all

theorem set_getD_self (st : Array Nat) (j : Nat) : st.setIfInBounds j (st.getD j 0) = st := by
  apply Array.ext (by simp)
  intro i h1 h2
  rw [Array.getElem_setIfInBounds h2]
  split
  · subst_vars; simp [Array.getD_eq_getD_getElem?, h2]
  · rfl

theorem StOK.set {st : Array Nat} (h : StOK st) (j : Nat) {v : Nat} (hj : j < lanes)
    (hv : 256 ≤ v ∧ v < 65536) : StOK (st.setIfInBounds j v) := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  rw [getD_set _ _ _ (by rw [h.1]; exact hj)]
  split
  · exact hv
  · exact h.2 k hk

theorem byteAt_push (a : ByteArray) (b : UInt8) (i : Nat) :
    byteAt (a.push b) i = if i = a.size then b else byteAt a i := by
  by_cases h : i < a.size
  · rw [byteAt_eq (by simp; omega), byteAt_eq h, ite_eq_right (by omega)]
    exact Array.getElem_push_lt h
  · by_cases h2 : i = a.size
    · subst h2
      rw [byteAt_eq (by simp), ite_eq_left rfl]
      exact Array.getElem_push_eq
    · rw [ite_eq_right h2, byteAt, byteAt, dite_eq_right (by simp; omega), dite_eq_right h]

theorem EndsRev.pop {a rev : ByteArray} {b : UInt8} (h : EndsRev a (rev.push b)) :
    EndsRev a rev ∧ a.size - (rev.push b).size < a.size ∧
      a.size - (rev.push b).size + 1 = a.size - rev.size ∧
      byteAt a (a.size - (rev.push b).size) = b := by
  have h1 := h.1
  simp only [ByteArray.size_push] at h1 ⊢
  refine ⟨⟨by omega, fun t ht => ?_⟩, by omega, by omega, ?_⟩
  · rw [h.2 t (by simp; omega), byteAt_push, ite_eq_right (by omega)]
  · have := h.2 rev.size (by simp)
    rwa [byteAt_push, ite_eq_left rfl, show a.size - 1 - rev.size = a.size - (rev.size + 1) by omega]
      at this

theorem extract_succ {d : ByteArray} {p n : Nat} (hp : p ≤ n) (h : n < d.size) :
    d.extract p (n + 1) = (d.extract p n).push (byteAt d n) := by
  rw [ByteArray.extract_eq_extract_append_extract n hp (by omega),
    ByteArray.extract_add_one (by omega), byteAt_eq h, ByteArray.append_toByteArray_singleton]

theorem append_push (a b : ByteArray) (c : UInt8) : a ++ b.push c = (a ++ b).push c := by
  rw [← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton,
    ByteArray.append_assoc]

/-- Encoding symbols `i-1, …, 0` and then decoding `i + k` symbols is the same as decoding only
the last `k` symbols from the state the encoder started from. -/
theorem ransPush_spec (fs d : ByteArray) (hsum : start (freqOf fs) 256 = 256) :
    ∀ (i : Nat) (st : Array Nat) (rev : ByteArray), i ≤ d.size → allCoded fs d i = true →
      StOK st → ∀ r, ransPush (.ofFreqs fs) d i st rev = r →
      StOK r.1 ∧ ∀ a, EndsRev a r.2 → EndsRev a rev ∧ ∀ k out,
        ransLoop (.ofFreqs fs) a (i + k) 0 (a.size - r.2.size) r.1 out =
          ransLoop (.ofFreqs fs) a k i (a.size - rev.size) st (out ++ d.extract 0 i)
  | 0, st, rev, _, _, hst, r, hr => by
    subst hr
    exact ⟨hst, fun a ha => ⟨ha, fun k out => by simp [ransPush]⟩⟩
  | i + 1, st, rev, hi, hc, hst, r, hr => by
    simp only [allCoded, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    generalize hs : (byteAt d i).toNat = s at hc
    have hs256 : s < 256 := by rw [← hs]; exact (byteAt d i).toNat_lt
    generalize hf : freqOf fs s = f at hc
    generalize hb : start (freqOf fs) s = b
    have hfb : f + b ≤ 256 := by
      have := start_mono (freqOf fs) hs256
      omega
    have hj : i % lanes < lanes := Nat.mod_lt _ (by decide)
    generalize hj' : i % lanes = j at hj
    generalize hx : st.getD j 0 = x
    have hxr := hst.2 j hj
    rw [hx] at hxr
    have hfreq : (Model.ofFreqs fs).freq.getD s 0 = f := by rw [← hf]; exact getD_table _ hs256
    have hstart : (Model.ofFreqs fs).start.getD s 0 = b := by rw [← hb]; exact getD_table _ hs256
    have hstep := rans_step (by omega) hfb hxr.1 hxr.2
    simp only [ransPush, hs, hfreq, hstart, hj', hx] at hr
    -- what one decoder step does to the state written by the encoder
    have key : ∀ (y : Nat), y = (if 256 * f ≤ x then x / 256 else x) →
        ∀ a p k out, ransLoop (.ofFreqs fs) a (k + 1) i p
          (st.setIfInBounds j (y / f * 256 + (y % f + b))) out =
        if y < 256 then
          if h : p < a.size then
            ransLoop (.ofFreqs fs) a k (i + 1) (p + 1) (st.setIfInBounds j (y * 256 + a[p].toNat))
              (out.push (byteAt d i))
          else .error .truncated
        else ransLoop (.ofFreqs fs) a k (i + 1) p (st.setIfInBounds j y) (out.push (byteAt d i)) := by
      intro y hy a p k out
      subst hy
      generalize hy : (if 256 * f ≤ x then x / 256 else x) = y at hstep ⊢
      obtain ⟨-, hz1, hz2, -, -⟩ := hstep
      have hslot : (Model.ofFreqs fs).slot.getD (b + y % f) 0 = s := by
        rw [← hb]
        exact slots_getD _ hs256 (by rw [hf]; exact Nat.mod_lt _ (by omega))
      have hjs : j < st.size := by rw [hst.1]; exact hj
      simp only [ransLoop, hj', getD_set _ _ _ hjs, ite_true, hz1, hslot, hfreq, hstart]
      rw [hz1] at hz2
      simp only [hz2, Array.setIfInBounds_setIfInBounds, ← hs, UInt8.ofNat_toNat]
    split at hr
    · next hsp =>
      rw [ite_eq_left hsp] at hstep key
      have ih := ransPush_spec fs d hsum i _ _ (by omega) hc.2 (hst.set j hj hstep.1) r hr
      refine ⟨ih.1, fun a ha => ?_⟩
      have ⟨h1, h2⟩ := ih.2 a ha
      have ⟨h3, h4, h5, h6⟩ := h1.pop
      refine ⟨h3, fun k out => ?_⟩
      rw [show i + 1 + k = i + (k + 1) by omega, h2, key _ rfl,
        ite_eq_left (hstep.2.2.2.1.2 hsp), dite_eq_left h4, ← byteAt_eq h4, h6, h5,
        UInt8.toNat_ofNat', hstep.2.2.2.2 hsp, ← hx, set_getD_self,
        extract_succ (by omega) (by omega), append_push]
    · next hsp =>
      rw [ite_eq_right hsp] at hstep key
      have ih := ransPush_spec fs d hsum i _ _ (by omega) hc.2 (hst.set j hj hstep.1) r hr
      refine ⟨ih.1, fun a ha => ?_⟩
      have ⟨h1, h2⟩ := ih.2 a ha
      refine ⟨h1, fun k out => ?_⟩
      rw [show i + 1 + k = i + (k + 1) by omega, h2, key _ rfl,
        ite_eq_right (by have := hstep.2.2.2.1; omega), ← hx, set_getD_self,
        extract_succ (by omega) (by omega), append_push]

/-! ### rANS payload layout -/

@[simp] theorem size_tabulate (g : Nat → UInt8) (n : Nat) : (tabulate g n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tabulate, ih]

theorem byteAt_tabulate (g : Nat → UInt8) {n i : Nat} (h : i < n) :
    byteAt (tabulate g n) i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tabulate, byteAt_push, size_tabulate]
    split
    · subst_vars; rfl
    · exact ih (by omega)

theorem testBit_bitmapByte (f : Nat → Nat) (b : Nat) {k : Nat} (hk : k < 8) :
    (bitmapByte f b).toNat.testBit k = (f (8 * b + k) != 0) := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      (UInt8.ofNat (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat
        + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat)).toNat.testBit k =
      [b0, b1, b2, b3, b4, b5, b6, b7].getD k false := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> subst h <;> decide
  rw [bitmapByte, key]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> rfl

/-- The frequency table survives serialisation as bitmap + non-zero entries. -/
theorem readFreqs_spec {a fs : ByteArray} {q : Nat} (hfs : fs.size = 256)
    (hbm : At a 0 (tabulate (bitmapByte (freqOf fs)) 32)) (hq : At a q (packFreqs (freqOf fs) 256)) :
    ∀ n s, n + s = 256 →
      At a q (packFreqs (freqOf fs) s) →
      readFreqs a n s (q + (packFreqs (freqOf fs) s).size) (fs.extract 0 s) =
        .ok (fs, q + (packFreqs (freqOf fs) 256).size) := by
  -- every prefix of the packed table is also in place
  have hpre : ∀ n s, n + s = 256 → At a q (packFreqs (freqOf fs) s) := by
    intro n
    induction n with
    | zero => intro s h; rw [show s = 256 by omega]; exact hq
    | succ n ih =>
      intro s h
      have := ih (s + 1) (by omega)
      rw [packFreqs] at this
      split at this
      · exact this
      · rw [← ByteArray.append_toByteArray_singleton] at this; exact this.append.1
  intro n
  induction n with
  | zero =>
    intro s h _
    obtain rfl : s = 256 := by omega
    rw [readFreqs, ← hfs, ByteArray.extract_zero_size]
  | succ n ih =>
    intro s h _
    have hbit : (byteAt a (s / 8)).toNat.testBit (s % 8) = (freqOf fs s != 0) := by
      have := hbm.byteAt (k := s / 8) (by rw [size_tabulate]; omega)
      rw [Nat.zero_add] at this
      rw [this, byteAt_tabulate _ (by omega), testBit_bitmapByte _ _ (Nat.mod_lt _ (by decide)),
        Nat.div_add_mod]
    have hnext := hpre n (s + 1) (by omega)
    have ih := ih (s + 1) (by omega) hnext
    rw [extract_succ (by omega) (by omega)] at ih
    rw [readFreqs, hbit]
    rw [packFreqs] at ih hnext
    by_cases h0 : freqOf fs s = 0
    · rw [ite_eq_left h0] at ih
      have hz : byteAt fs s = 0 := by
        apply UInt8.toNat_inj.1; exact h0
      rw [hz] at ih
      simp only [h0, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact ih
    · rw [ite_eq_right h0] at ih hnext
      rw [← ByteArray.append_toByteArray_singleton] at hnext
      have hof : UInt8.ofNat (freqOf fs s) = byteAt fs s := UInt8.ofNat_toNat
      simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ite_true, rd_of_at hnext.append.2, bind,
        Except.bind, hof]
      rw [ByteArray.size_push] at ih
      exact ih

theorem readStates_spec {a : ByteArray} {p : Nat} {st : Array Nat} (hst : StOK st)
    (h1 : At a p (tabulate (fun j => UInt8.ofNat (st.getD j 0)) lanes))
    (h2 : At a (p + lanes) (tabulate (fun j => UInt8.ofNat (st.getD j 0 / 256)) lanes)) :
    readStates a p = st := by
  apply Array.ext (by simp [readStates, hst.1])
  intro j hj hj'
  have hj : j < lanes := by simpa [readStates] using hj
  have hr := hst.2 j hj
  have e1 := h1.byteAt (k := j) (by simpa using hj)
  have e2 := h2.byteAt (k := j) (by simpa using hj)
  rw [byteAt_tabulate _ hj] at e1 e2
  have hg : st.getD j 0 = st[j] := by simp [Array.getD_eq_getD_getElem?, hj']
  simp only [readStates, Array.getElem_map, Array.getElem_range, e1, e2, UInt8.toNat_ofNat']
  omega

theorem endsRev_reverse (h r : ByteArray) : EndsRev (h ++ ⟨r.data.reverse⟩) r := by
  have hs : (ByteArray.mk r.data.reverse).size = r.size := by
    simp [← ByteArray.size_data]
  refine ⟨by simp [hs], fun t ht => ?_⟩
  rw [ByteArray.size_append, hs, byteAt_eq (by simp [hs]; omega), byteAt_eq ht,
    ByteArray.getElem_append_right (by omega)]
  simp only [ByteArray.getElem_eq_getElem_data, Array.getElem_reverse, ByteArray.size_data]
  congr 1
  omega

theorem stOK_init : StOK (Array.replicate lanes 256) := by
  refine ⟨by simp, fun j hj => ?_⟩
  simp [Array.getD_eq_getD_getElem?, hj]

/-- **rANS round trip**, for any usable frequency table. -/
theorem ransDecode_encode {fs d : ByteArray} (h : Usable fs d) :
    ransDecode (ransEncodeWith fs d) d.size = .ok d := by
  obtain ⟨hfs, hsum, hall⟩ := h
  generalize hr : ransPush (.ofFreqs fs) d d.size (Array.replicate lanes 256) .empty = r
  obtain ⟨hst, hdec⟩ := ransPush_spec fs d hsum d.size _ _ (Nat.le_refl _) hall stOK_init r hr
  generalize ha : ransEncodeWith fs d = a
  have ha' : At a 0 a := by unfold At; rw [Nat.zero_add]; exact ByteArray.extract_zero_size
  have ha2 := ha
  simp only [ransEncodeWith, hr] at ha ha2
  rw (occs := .pos [2]) [← ha] at ha'
  have ⟨hbm, h⟩ := ha'.append
  have ⟨hpk, h⟩ := h.append
  have ⟨hlo, h⟩ := h.append
  have ⟨hhi, h⟩ := h.append
  simp only [size_tabulate, Nat.zero_add] at hpk hlo hhi h
  have hrev : EndsRev a r.2 := by
    rw [← ha2]; simp only [← ByteArray.append_assoc]; exact endsRev_reverse _ _
  have hsz : a.size - r.2.size = 32 + (packFreqs (freqOf fs) 256).size + 2 * lanes ∧
      32 + (packFreqs (freqOf fs) 256).size + 2 * lanes ≤ a.size := by
    have : (ByteArray.mk r.2.data.reverse).size = r.2.size := by simp [← ByteArray.size_data]
    rw [← ha2]; simp [this]; omega
  have hfreq := readFreqs_spec hfs hbm hpk 256 0 rfl
    (by unfold At; simp [packFreqs])
  have hloop := (hdec a hrev).2 0 (.emptyWithCapacity d.size)
  rw [hsz.1, Nat.add_zero] at hloop
  have he : ByteArray.emptyWithCapacity d.size = ByteArray.empty := rfl
  rw [ByteArray.extract_same] at hfreq
  change readFreqs a 256 0 32 .empty = _ at hfreq
  simp only [ransDecode, hfreq, bind, Except.bind, hsum, ne_eq, not_true_eq_false, ite_false,
    pure, Except.pure, readStates_spec hst hlo hhi, hloop]
  rw [ite_eq_right (by omega)]
  simp [ransLoop, he]

/-! ### Leaf chunks -/

theorem encodeLeaf_spec (d : ByteArray) : ∃ mode p, encodeLeaf d = chunk mode d.size p ∧
    mode < 256 ∧ mode ≠ modeLz ∧ p.size ≤ d.size ∧ decodeLeaf ⟨mode, d.size, p⟩ = .ok d := by
  have hraw : ∃ mode p, chunk modeRaw d.size d = chunk mode d.size p ∧
      mode < 256 ∧ mode ≠ modeLz ∧ p.size ≤ d.size ∧ decodeLeaf ⟨mode, d.size, p⟩ = .ok d :=
    ⟨modeRaw, d, rfl, by decide, by decide, Nat.le_refl _, by simp [decodeLeaf]⟩
  simp only [encodeLeaf]
  split
  · exact hraw
  · split
    · next hu =>
      split
      · next hlt =>
        exact ⟨modeRans, _, rfl, by decide, by decide, by omega, by
          simp [decodeLeaf, ransDecode_encode hu]⟩
      · exact hraw
    · exact hraw

/-- **Leaf round trip** (raw and rANS chunks), wherever the chunk sits in the file. -/
theorem readLeaf_of_at {a : ByteArray} {i : Nat} {d : ByteArray} (h : At a i (encodeLeaf d))
    (hd : d.size ≤ blockMax) : ∃ c, readChunk a i = .ok c ∧ decodeLeaf c = .ok d ∧
      c.mode ≠ modeLz ∧ c.next i = i + (encodeLeaf d).size := by
  obtain ⟨mode, p, he, hm, hm', hp, hdec⟩ := encodeLeaf_spec d
  rw [he] at h ⊢
  have hd' := hd
  simp only [blockMax] at hd'
  exact ⟨_, readChunk_of_at h hm hd (by omega), hdec, hm', by simp [Chunk.next]; omega⟩

/-! ## 3. LZ

`Parses b qs p` says that the sequences `qs` describe exactly the first `p` bytes of `b`. It places
no condition on `dist` versus `len`, so overlapping matches are included. -/

/-- Sequence `q`, whose literals start at position `p`, is encodable and reproduces `b`. -/
structure Seq.OK (b : ByteArray) (p : Nat) (q : Seq) : Prop where
  lit_le : q.lit ≤ maxLit
  len_ok : q.len = 0 ∨ (minMatch ≤ q.len ∧ q.len ≤ maxLen)
  progress : 2 ≤ q.lit + q.len
  dist_pos : 1 ≤ q.dist
  dist_le : q.dist ≤ 65536
  dist_ok : q.dist ≤ p + q.lit
  tail : p + q.lit + q.len + tailMin ≤ b.size
  same : ∀ k, k < q.len → byteAt b (p + q.lit + k) = byteAt b (p + q.lit + k - q.dist)

inductive Parses (b : ByteArray) : Array Seq → Nat → Prop
  | nil : tailMin ≤ b.size → Parses b #[] 0
  | snoc {qs p q} : Parses b qs p → q.OK b p → Parses b (qs.push q) (p + q.lit + q.len)

theorem Parses.bound {b : ByteArray} {qs : Array Seq} {p : Nat} (h : Parses b qs p) :
    p + tailMin ≤ b.size := by
  cases h with
  | nil h => omega
  | snoc _ h => exact h.tail

theorem byteAt_prefix {b : ByteArray} {i p : Nat} (hi : i < p) (hp : p ≤ b.size) :
    byteAt (b.extract 0 p) i = byteAt b i := by
  rw [byteAt_eq (by rw [ByteArray.size_extract]; omega), byteAt_eq (by omega),
    ByteArray.getElem_extract]
  simp

/-- **Match copy**, overlapping or not: if `b` repeats itself at distance `dist` from `p` on, for
`len` bytes, then the byte-by-byte copy extends the prefix of length `p` by `len` bytes. -/
theorem copyMatch_spec {b : ByteArray} {dist : Nat} (hd : 1 ≤ dist) :
    ∀ (len p : Nat), dist ≤ p → p + len ≤ b.size →
      (∀ k, k < len → byteAt b (p + k) = byteAt b (p + k - dist)) →
      copyMatch (b.extract 0 p) dist len = b.extract 0 (p + len)
  | 0, p, _, _, _ => rfl
  | len + 1, p, hp, hb, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    have hs : (b.extract 0 p).size = p := by rw [ByteArray.size_extract]; omega
    rw [copyMatch, hs, byteAt_prefix (by omega) (by omega), ← h0,
      ← extract_succ (by omega) (by omega),
      copyMatch_spec hd len (p + 1) (by omega) (by omega) fun k hk => ?_]
    · congr 1; omega
    · have := h (k + 1) (by omega)
      rwa [show p + (k + 1) = p + 1 + k by omega] at this

theorem readLen_spec {a : ByteArray} {x v : Nat} (hv : v ≤ maxLit) (h : At a x (lenExtra v)) :
    readLen a (lenNibble v) x = .ok (v, x + (lenExtra v).size) := by
  simp only [maxLit] at hv
  unfold readLen lenNibble
  unfold lenExtra at h ⊢
  by_cases h15 : v < 15
  · rw [ite_eq_left (by omega), ite_eq_left h15, Nat.min_eq_left (by omega)]; rfl
  · rw [ite_eq_right h15] at h ⊢
    rw [ite_eq_right (by omega), rd_of_at h]
    simp only [bind, Except.bind, pure, Except.pure, UInt8.toNat_ofNat', List.size_toByteArray,
      List.length_cons, List.length_nil]
    rw [show 15 + (v - 15) % 2 ^ 8 = v by omega]

theorem size_lenExtra (v : Nat) : (lenExtra v).size = if v < 15 then 0 else 1 := by
  unfold lenExtra; split <;> simp

theorem emitAll_push (b : ByteArray) (qs : Array Seq) (q : Seq) :
    emitAll b (qs.push q) = ((emitAll b qs).1.emit b (emitAll b qs).2 q,
      (emitAll b qs).2 + q.lit + q.len) := by
  simp [emitAll]

/-- Stream sizes, and the position tracked by the emitter. -/
theorem emitAll_sizes {b : ByteArray} {qs : Array Seq} {p : Nat} (h : Parses b qs p) :
    (emitAll b qs).2 = p ∧ (emitAll b qs).1.toks.size = qs.size ∧
      (emitAll b qs).1.offs.size = 2 * qs.size ∧ (emitAll b qs).1.exts.size ≤ p ∧
      (emitAll b qs).1.lits.size ≤ p ∧ 2 * qs.size ≤ p := by
  induction h with
  | nil _ => simp [emitAll]
  | @snoc qs p q h hq ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have := hq.progress
    have := hq.tail
    rw [emitAll_push]
    refine ⟨by simp [h1], by simp [Streams.emit, h2], by simp [Streams.emit, h3]; omega, ?_, ?_,
      by simp; omega⟩
    · simp only [Streams.emit, ByteArray.size_append, size_lenExtra, Seq.code]
      split <;> split <;> omega
    · simp only [Streams.emit, ByteArray.size_append, ByteArray.size_extract, h1]; omega

/-- Running a valid parse from the start of any streams that begin with its serialisation: after
the parse's sequences, the output is the prefix of `b` that the parse covers. -/
theorem execLoop_spec {b : ByteArray} {qs : Array Seq} {p : Nat} (h : Parses b qs p) (S : Streams) :
    At S.toks 0 (emitAll b qs).1.toks → At S.offs 0 (emitAll b qs).1.offs →
    At S.exts 0 (emitAll b qs).1.exts → At S.lits 0 (emitAll b qs).1.lits → ∀ k,
      execLoop S (qs.size + k) 0 0 0 .empty = execLoop S k qs.size (emitAll b qs).1.exts.size
        (emitAll b qs).1.lits.size (b.extract 0 p) := by
  induction h with
  | nil _ => intro _ _ _ _ k; simp [emitAll]
  | @snoc qs p q h hq ih =>
    obtain ⟨hp, hts, hos, -⟩ := emitAll_sizes h
    rw [emitAll_push, hp]
    generalize (emitAll b qs).1 = s at ih hts hos ⊢
    intro ht ho hx hl k
    simp only [Streams.emit] at ht ho hx hl ⊢
    rw [← ByteArray.append_toByteArray_singleton] at ht
    have ⟨ht1, ht2⟩ := ht.append
    have ⟨ho1, ho2⟩ := ho.append
    have ⟨hx1, hx2⟩ := hx.append
    have ⟨hx2, hx3⟩ := hx2.append
    have ⟨hl1, hl2⟩ := hl.append
    rw [Nat.zero_add] at ht2 ho2 hx2 hx3 hl2
    have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq
    simp only [maxLit, minMatch, maxLen, tailMin] at h1 h2 h7
    rw [Array.size_push, show qs.size + 1 + k = qs.size + (k + 1) by omega, ih ht1 ho1 hx1 hl1]
    have hln : lenNibble q.lit < 16 := by unfold lenNibble; omega
    have hcn : lenNibble q.code < 16 := by unfold lenNibble; omega
    have htok : (lenNibble q.lit * 16 + lenNibble q.code) % 2 ^ 8 =
      lenNibble q.lit * 16 + lenNibble q.code := by omega
    have hls : (b.extract p (p + q.lit)).size = q.lit := by rw [ByteArray.size_extract]; omega
    have hlb : s.lits.size + q.lit ≤ S.lits.size := by
      by_cases h0 : q.lit = 0
      · by_cases h0' : s.lits.size = 0
        · omega
        · have := hl1.bound (by omega); omega
      · have := hl2.bound (by omega); omega
    have hlx : S.lits.extract s.lits.size (s.lits.size + q.lit) = b.extract p (p + q.lit) := by
      unfold At at hl2; rwa [hls] at hl2
    have hout : b.extract 0 p ++ b.extract p (p + q.lit) = b.extract 0 (p + q.lit) :=
      (ByteArray.extract_eq_extract_append_extract p (by omega) (by omega)).symm
    have hos' : (b.extract 0 (p + q.lit)).size = p + q.lit := by
      rw [ByteArray.size_extract]; omega
    have hlen : (if q.code = 0 then 0 else q.code + 3) = q.len := by
      unfold Seq.code; split <;> omega
    rw [hts] at ht2
    rw [hos] at ho2
    simp only [execLoop, rd_of_at ht2, rdLE_of_at ho2, UInt8.toNat_ofNat', htok, bind, Except.bind]
    rw [show (lenNibble q.lit * 16 + lenNibble q.code) / 16 = lenNibble q.lit by omega,
      show (lenNibble q.lit * 16 + lenNibble q.code) % 16 = lenNibble q.code by omega,
      readLen_spec h1 hx2]
    simp only []
    rw [readLen_spec (by unfold Seq.code; simp only [maxLit]; omega) hx3]
    simp only [hlx, hout, hos', hlen]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show (q.dist - 1) % 256 ^ 2 + 1 = q.dist by omega,
      copyMatch_spec h4 q.len (p + q.lit) h6 (by omega) h8]
    simp only [ByteArray.size_append, hls, Nat.add_assoc]

/-- **LZ round trip**: every valid parse of a block of at most 256 KiB, whoever computed it,
serialises to a payload that decodes to the block. -/
theorem decodeLz_encode {b : ByteArray} {qs : Array Seq} {p : Nat} (h : Parses b qs p)
    (hb : b.size ≤ blockMax) : decodeLz (lzPayload b qs) b.size = .ok b := by
  have hrun := execLoop_spec h
  obtain ⟨hp, hts, hos, hxs, hls, hn⟩ := emitAll_sizes h
  have hbd := h.bound
  simp only [blockMax, tailMin] at hb hbd
  simp only [lzPayload, hp]
  generalize (emitAll b qs).1 = s at hrun hts hos hxs hls
  have htl : (b.extract p b.size).size = b.size - p := by rw [ByteArray.size_extract]; omega
  generalize ha : (encodeLeaf s.toks ++ (encodeLeaf s.offs ++ (encodeLeaf s.exts ++
    encodeLeaf (s.lits ++ b.extract p b.size)))) = a
  have ha' : At a 0 a := by unfold At; rw [Nat.zero_add]; exact ByteArray.extract_zero_size
  rw (occs := .pos [2]) [← ha] at ha'
  have ⟨a1, h'⟩ := ha'.append
  have ⟨a2, h'⟩ := h'.append
  have ⟨a3, a4⟩ := h'.append
  have hsz := congrArg ByteArray.size ha
  simp only [ByteArray.size_append] at hsz
  obtain ⟨c1, r1, d1, -, n1⟩ := readLeaf_of_at a1 (by simp only [blockMax]; omega)
  obtain ⟨c2, r2, d2, -, n2⟩ := readLeaf_of_at a2 (by simp only [blockMax]; omega)
  obtain ⟨c3, r3, d3, -, n3⟩ := readLeaf_of_at a3 (by simp only [blockMax]; omega)
  obtain ⟨c4, r4, d4, -, n4⟩ := readLeaf_of_at a4
    (by simp only [blockMax, ByteArray.size_append, htl]; omega)
  have hself : ∀ x : ByteArray, At x 0 x := fun x => by
    unfold At; rw [Nat.zero_add]; exact ByteArray.extract_zero_size
  have hrun := hrun ⟨s.toks, s.offs, s.exts, s.lits ++ b.extract p b.size⟩ (hself _) (hself _)
    (hself _) (by have := at_mid .empty s.lits (b.extract p b.size); simpa using this) 0
  simp only [Nat.add_zero, execLoop, ← hts] at hrun
  have hexec : execStreams ⟨s.toks, s.offs, s.exts, s.lits ++ b.extract p b.size⟩ b.size = .ok b := by
    have he : ByteArray.emptyWithCapacity b.size = ByteArray.empty := rfl
    simp only [execStreams, hos, ← hts, he, hrun, bind, Except.bind, pure, Except.pure, ne_eq,
      not_true_eq_false, ite_false, ByteArray.size_append, htl, tailMin]
    rw [ite_eq_right (by omega), ByteArray.extract_append_eq_right rfl (by rw [htl]),
      ← ByteArray.extract_eq_extract_append_extract p (by omega) (by omega),
      ByteArray.extract_zero_size]
  simp only [decodeLz, bind, Except.bind, r1, n1, r2, n2, r3, n3, r4, n4, d1, d2, d3, d4, hexec,
    pure, Except.pure, ne_eq, not_true_eq_false, ite_false]
  rw [ite_eq_right (by omega)]

/-! ### The greedy parser only produces valid parses -/

theorem matchLen_spec (b : ByteArray) : ∀ (n p q : Nat), matchLen b p q n ≤ n ∧
    ∀ k, k < matchLen b p q n → byteAt b (p + k) = byteAt b (q + k)
  | 0, p, q => ⟨Nat.le_refl _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, p, q => by
    have ih := matchLen_spec b n (p + 1) (q + 1)
    rw [matchLen]
    split
    · next he =>
      refine ⟨by omega, fun k hk => ?_⟩
      cases k with
      | zero => exact he
      | succ k =>
        have := ih.2 k (by omega)
        rwa [show p + (k + 1) = p + 1 + k by omega, show q + (k + 1) = q + 1 + k by omega]
    · exact ⟨by omega, fun k hk => by omega⟩

theorem parseLoop_spec (b : ByteArray) : ∀ (fuel p a : Nat) (tbl : Array Nat) (qs : Array Seq),
    Parses b qs a → p ≤ a + maxLit →
      ∃ e, Parses b (parseLoop b (b.size - tailMin) fuel p a tbl qs) e
  | 0, _, a, _, _, h, _ => ⟨a, h⟩
  | fuel + 1, p, a, tbl, qs, h, hp => by
    have hbd := h.bound
    rw [parseLoop]
    simp only []
    split
    · exact ⟨a, h⟩
    split
    · exact parseLoop_spec b fuel _ _ _ _ h (by omega)
    split
    · next hlim _ heq =>
      have hlim : ¬ (b.size - 64 < p + 4) := hlim
      have heq : p = a + 270 := heq
      have hq : (⟨maxLit, 0, 1⟩ : Seq).OK b a :=
        ⟨Nat.le_refl _, .inl rfl, by decide, Nat.le_refl _, by decide,
          by show 1 ≤ a + 270; omega,
          by show a + 270 + 0 + 64 ≤ b.size; omega, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      have := Parses.snoc h hq
      simp only [Nat.add_zero, maxLit, ← heq] at this
      exact parseLoop_spec b fuel _ _ _ _ this (by omega)
    next hlim hpa hne =>
    generalize tbl.getD (hash4 b p tbl.size) 0 = cand
    generalize hl : (if cand = 0 ∨ p + 1 - cand = 0 ∨ 65536 < p + 1 - cand then 0
      else matchLen b p (p - (p + 1 - cand)) (min maxLen (b.size - tailMin - p))) = len
    split
    · exact parseLoop_spec b fuel _ _ _ _ h (by omega)
    · next hlen =>
      simp only [minMatch, maxLen, tailMin] at hlen hlim hl
      split at hl
      · omega
      · next hc =>
        have hm := matchLen_spec b (min 273 (b.size - 64 - p)) p (p - (p + 1 - cand))
        rw [hl] at hm
        have hq : (⟨p - a, len, p + 1 - cand⟩ : Seq).OK b a := by
          refine ⟨by simp only []; omega, .inr ⟨by simp only [minMatch]; omega,
            by simp only [maxLen]; omega⟩, by simp only []; omega, by simp only []; omega,
            by simp only []; omega, by simp only []; omega, by simp only [tailMin]; omega,
            fun k hk => ?_⟩
          simp only [] at hk ⊢
          have := hm.2 k hk
          rwa [show a + (p - a) + k = p + k by omega,
            show p + k - (p + 1 - cand) = p - (p + 1 - cand) + k by omega]
        have := Parses.snoc h hq
        simp only [show a + (p - a) = p by omega] at this
        exact parseLoop_spec b fuel _ _ _ _ this (by omega)

theorem parse_spec {b : ByteArray} (h : tailMin ≤ b.size) : ∃ p, Parses b (parse b) p :=
  parseLoop_spec b _ _ _ _ _ (.nil h) (by omega)

/-! ## 4. Blocks and files -/

/-- **Block round trip**, whichever of raw, rANS or LZ the encoder picked. -/
theorem readBlock_of_at {a : ByteArray} {i : Nat} {b : ByteArray} (h : At a i (encodeBlock b))
    (hb : b.size ≤ blockMax) : ∃ c, readChunk a i = .ok c ∧ decodeBlock c = .ok b ∧
      c.next i = i + (encodeBlock b).size := by
  have hleaf : At a i (encodeLeaf b) → ∃ c, readChunk a i = .ok c ∧ decodeBlock c = .ok b ∧
      c.next i = i + (encodeLeaf b).size := fun h => by
    obtain ⟨c, h1, h2, h3, h4⟩ := readLeaf_of_at h hb
    exact ⟨c, h1, by rw [decodeBlock, ite_eq_right h3, h2], h4⟩
  simp only [encodeBlock] at h ⊢
  split at h
  · next hs => rw [ite_eq_left hs]; exact hleaf h
  · next hs =>
    rw [ite_eq_right hs]
    split at h
    · next hlt =>
      rw [ite_eq_left hlt]
      obtain ⟨p, hp⟩ := parse_spec (Nat.le_of_not_lt hs)
      obtain ⟨m, l, he, -, -, hl, -⟩ := encodeLeaf_spec b
      rw [he, size_chunk] at hlt
      have hb' := hb
      simp only [blockMax] at hb'
      refine ⟨_, readChunk_of_at h (by decide) hb (by omega), ?_, by simp [Chunk.next]; omega⟩
      rw [decodeBlock, ite_eq_left rfl]
      exact decodeLz_encode hp hb
    · next hlt => rw [ite_eq_right hlt]; exact hleaf h

theorem size_encodeBlock_pos (b : ByteArray) : 0 < (encodeBlock b).size := by
  obtain ⟨m, l, he, -⟩ := encodeLeaf_spec b
  simp only [encodeBlock]
  split
  · rw [he, size_chunk]; omega
  · split
    · rw [size_chunk]; omega
    · rw [he, size_chunk]; omega

/-- Decoding consumes the first `n` encoded blocks and reproduces the first `n * blockMax` bytes. -/
theorem decodeBlocks_spec (a input : ByteArray) (i : Nat) : ∀ n, At a i (encodeBlocks input n) →
    decodeBlocks a i 0 .empty =
      decodeBlocks a (i + (encodeBlocks input n).size) n (input.extract 0 (n * blockMax))
  | 0, _ => by simp [encodeBlocks]
  | n + 1, h => by
    rw [encodeBlocks] at h ⊢
    have ⟨h1, h2⟩ := h.append
    have hpos := size_encodeBlock_pos (input.extract (n * blockMax) ((n + 1) * blockMax))
    have hbd := h2.bound hpos
    obtain ⟨c, hr, hd, hn⟩ := readBlock_of_at h2 (by
      rw [ByteArray.size_extract, Nat.succ_mul]; omega)
    rw [decodeBlocks_spec a input i n h1, decodeBlocks, ite_eq_right (by omega), hr]
    simp only [hd, hn, ByteArray.size_append, Nat.add_assoc]
    rw [← ByteArray.extract_eq_extract_append_extract (n * blockMax) (by omega)
      (Nat.mul_le_mul_right _ (by omega))]

theorem decode_of_parts {a out : ByteArray} {n : Nat} (hm : a.extract 0 4 = magic)
    (hv : a.extract 4 8 = version) (hs : rdLE a 8 8 = .ok (out.size % 2 ^ 64))
    (hc : rdLE a 4 16 = .ok (n % 2 ^ 32)) (hrun : decodeBlocks a 20 0 .empty = .ok (n, out)) :
    decode a = .ok out := by
  unfold decode
  rw [hm, hv, hs, hc, hrun]
  simp [bind, Except.bind, pure, Except.pure]

/-- **Main theorem.** Decoding the encoding of any byte string returns that byte string. -/
theorem decode_encode_roundtrip (input : ByteArray) : decode (encode input) = .ok input := by
  generalize ha : encode input = a
  have ha' : At a 0 a := by unfold At; rw [Nat.zero_add]; exact ByteArray.extract_zero_size
  simp only [encode, fileHeader] at ha
  rw (occs := .pos [2]) [← ha] at ha'
  have ⟨hh, hbl⟩ := ha'.append
  have ⟨hm, hh⟩ := hh.append
  have ⟨hv, hh⟩ := hh.append
  have ⟨hs, hc⟩ := hh.append
  have sm : magic.size = 4 := by simp [magic]
  have sv : version.size = 4 := by simp [version]
  simp only [ByteArray.size_append, sm, sv, size_le, Nat.zero_add, Nat.reduceAdd] at hbl hv hs hc
  unfold At at hm hv
  rw [sm] at hm
  rw [sv] at hv
  have hsz := congrArg ByteArray.size ha
  simp only [ByteArray.size_append, sm, sv, size_le, Nat.reduceAdd] at hsz
  have hall : input.extract 0 (blockCount input.size * blockMax) = input := by
    have hle : input.size ≤ blockCount input.size * blockMax := by
      simp only [blockCount, blockMax]; omega
    rw [← Nat.max_eq_left hle, ByteArray.extract_zero_max_size]
  have hrun := decodeBlocks_spec a input 20 _ hbl
  have hend : decodeBlocks a a.size (blockCount input.size) input =
      .ok (blockCount input.size, input) := by
    rw [decodeBlocks, ite_eq_left (Nat.le_refl _)]
  rw [hall, hsz, hend] at hrun
  exact decode_of_parts hm hv (rdLE_of_at hs) (rdLE_of_at hc) hrun

end ZenPack
