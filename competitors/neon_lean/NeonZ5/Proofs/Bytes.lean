import NeonZ5.Types
import NeonZ5.Stream

/-!
# ByteArray & Wire Primitive Round-Trip Lemmas

Prefix/suffix-composable proofs for all little-endian wire readers/writers,
bounded extra-length varints, stream mode packing, and byte replication.
-/

namespace NeonZ5

/-! ### Basic `ByteArray` Algebraic & Indexing Lemmas -/

theorem ByteArray.push_eq_append (a : ByteArray) (b : UInt8) :
    a.push b = a ++ ByteArray.empty.push b := by
  apply ByteArray.ext
  simp [ByteArray.data_push, ByteArray.data_append]

theorem ByteArray.getElem_push_lt (a : ByteArray) (b : UInt8) (i : Nat) (h : i < a.size) :
    (a.push b)[i]'(by simp; omega) = a[i] := by
  change (a.push b).data[i]'(by simp [ByteArray.data_push]; omega) = a.data[i]
  simp only [ByteArray.data_push]
  exact Array.getElem_push_lt h

theorem ByteArray.getElem_push_eq (a : ByteArray) (b : UInt8) :
    (a.push b)[a.size]'(by simp) = b := by
  change (a.push b).data[a.data.size]'(by simp [ByteArray.data_push]) = b
  simp only [ByteArray.data_push]
  exact Array.getElem_push_eq

theorem ByteArray.extract_append_mid (pre mid suf : ByteArray) :
    (pre ++ mid ++ suf).extract pre.size (pre.size + mid.size) = mid := by
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have h1 : i < ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size)).size := hi1
    have h2 : i < mid.size := hi2
    change ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size))[i]'h1 = mid[i]'h2
    rw [ByteArray.getElem_extract]
    rw [ByteArray.getElem_append_left (by simp; omega)]
    rw [ByteArray.getElem_append_right (by omega)]
    have hidx : pre.size + i - pre.size = i := by omega
    simp [hidx]

theorem ByteArray.extract_full (a : ByteArray) : a.extract 0 a.size = a := by
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have h1 : i < (a.extract 0 a.size).size := hi1
    have h2 : i < a.size := hi2
    change (a.extract 0 a.size)[i]'h1 = a[i]'h2
    rw [ByteArray.getElem_extract]
    simp

theorem ByteArray.extract_zero_empty (a : ByteArray) (p : Nat) : a.extract p p = ByteArray.empty := by
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro i hi1 _
    simp at hi1

theorem ByteArray.extract_append_extract (a : ByteArray) (p q r : Nat)
    (hpq : p ≤ q) (hqr : q ≤ r) (hr : r ≤ a.size) :
    a.extract p q ++ a.extract q r = a.extract p r := by
  apply ByteArray.ext
  apply Array.ext
  · simp; omega
  · intro i hi1 hi2
    have h1 : i < (a.extract p q ++ a.extract q r).size := hi1
    have h2 : i < (a.extract p r).size := hi2
    change (a.extract p q ++ a.extract q r)[i]'h1 = (a.extract p r)[i]'h2
    rw [ByteArray.getElem_extract]
    by_cases hlt : i < (a.extract p q).size
    · rw [ByteArray.getElem_append_left hlt, ByteArray.getElem_extract]
    · rw [ByteArray.getElem_append_right (Nat.le_of_not_lt hlt), ByteArray.getElem_extract]
      have hidx : q + (i - (a.extract p q).size) = p + i := by
        have hsz : (a.extract p q).size = q - p := by simp; omega
        omega
      congr 1

theorem ByteArray.extract_push_next (a : ByteArray) (p : Nat) (hp : p < a.size) :
    (a.extract 0 p).push (a[p]'hp) = a.extract 0 (p + 1) := by
  apply ByteArray.ext
  apply Array.ext
  · simp; omega
  · intro i hi1 hi2
    have h1 : i < ((a.extract 0 p).push (a[p]'hp)).size := hi1
    have h2 : i < (a.extract 0 (p + 1)).size := hi2
    change ((a.extract 0 p).push (a[p]'hp))[i]'h1 = (a.extract 0 (p + 1))[i]'h2
    rw [ByteArray.getElem_extract]
    have hsz : (a.extract 0 p).size = p := by simp; omega
    by_cases hlt : i < p
    · rw [ByteArray.getElem_push_lt _ _ _ (by omega), ByteArray.getElem_extract]
    · have heq : i = p := by simp [hsz] at h1; omega
      subst heq
      have hge := ByteArray.getElem_push_eq (a.extract 0 i) (a[i]'hp)
      simpa [hsz] using hge

/-! ### Wire Reader / Writer Round-Trip Lemmas -/

theorem readByte_push_append (pre : ByteArray) (b : UInt8) (suf : ByteArray) :
    readByte (pre.push b ++ suf) pre.size = .ok (b, pre.size + 1) := by
  unfold readByte
  have hlt : pre.size < (pre.push b ++ suf).size := by simp; omega
  simp only [hlt, ↓reduceDIte]
  have hidx : (pre.push b ++ suf)[pre.size]'hlt = b := by
    rw [ByteArray.getElem_append_left (by simp)]
    exact ByteArray.getElem_push_eq pre b
  rw [hidx]

theorem readBytes_append (pre mid suf : ByteArray) :
    readBytes (pre ++ mid ++ suf) pre.size mid.size = .ok (mid, pre.size + mid.size) := by
  unfold readBytes
  simp [ByteArray.extract_append_mid]

theorem pushU16LE_size (pre : ByteArray) (v : Nat) :
    (pushU16LE pre v).size = pre.size + 2 := by
  simp [pushU16LE]

theorem pushU32LE_size (pre : ByteArray) (v : Nat) :
    (pushU32LE pre v).size = pre.size + 4 := by
  simp [pushU32LE]

theorem pushU64LE_size (pre : ByteArray) (v : Nat) :
    (pushU64LE pre v).size = pre.size + 8 := by
  simp [pushU64LE, pushU32LE_size]

theorem pushU16LE_append (pre : ByteArray) (v : Nat) :
    pushU16LE pre v = pre ++ pushU16LE ByteArray.empty v := by
  apply ByteArray.ext
  apply Array.ext'
  simp [pushU16LE, ByteArray.data_push, ByteArray.data_append]

theorem pushU32LE_append (pre : ByteArray) (v : Nat) :
    pushU32LE pre v = pre ++ pushU32LE ByteArray.empty v := by
  apply ByteArray.ext
  apply Array.ext'
  simp [pushU32LE, ByteArray.data_push, ByteArray.data_append]

theorem readU16LE_pushU16LE (pre : ByteArray) (v : Nat) (hv : v < 65536) (suf : ByteArray) :
    readU16LE (pushU16LE pre v ++ suf) pre.size = .ok (v, pre.size + 2) := by
  unfold readU16LE
  have hle : pre.size + 2 ≤ (pushU16LE pre v ++ suf).size := by
    simp [pushU16LE_size]
  simp only [hle, ↓reduceDIte]
  have h0 : (pushU16LE pre v ++ suf)[pre.size]'(by omega) = UInt8.ofNat (v % 256) := by
    rw [ByteArray.getElem_append_left (by simp [pushU16LE_size])]
    unfold pushU16LE
    rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
    exact ByteArray.getElem_push_eq pre _
  have h1 : (pushU16LE pre v ++ suf)[pre.size + 1]'(by omega) = UInt8.ofNat ((v / 256) % 256) := by
    rw [ByteArray.getElem_append_left (by simp [pushU16LE_size])]
    unfold pushU16LE
    have hsz : (pre.push (UInt8.ofNat (v % 256))).size = pre.size + 1 := by simp
    simpa [hsz] using ByteArray.getElem_push_eq (pre.push (UInt8.ofNat (v % 256))) _
  rw [h0, h1]
  simp only [UInt8.toNat_ofNat']
  congr 1
  congr 1
  omega

theorem readU32LE_pushU32LE (pre : ByteArray) (v : Nat) (hv : v < 4294967296) (suf : ByteArray) :
    readU32LE (pushU32LE pre v ++ suf) pre.size = .ok (v, pre.size + 4) := by
  unfold readU32LE
  have hle : pre.size + 4 ≤ (pushU32LE pre v ++ suf).size := by
    simp [pushU32LE_size]
  simp only [hle, ↓reduceDIte]
  have hb0 : (pushU32LE pre v ++ suf)[pre.size]'(by omega) = UInt8.ofNat (v % 256) := by
    rw [ByteArray.getElem_append_left (by simp [pushU32LE_size])]
    unfold pushU32LE
    rw [ByteArray.getElem_push_lt _ _ _ (by simp; omega)]
    rw [ByteArray.getElem_push_lt _ _ _ (by simp; omega)]
    rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
    exact ByteArray.getElem_push_eq pre _
  have hb1 : (pushU32LE pre v ++ suf)[pre.size + 1]'(by omega) = UInt8.ofNat ((v / 256) % 256) := by
    rw [ByteArray.getElem_append_left (by simp [pushU32LE_size])]
    unfold pushU32LE
    rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
    rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
    have hsz : (pre.push (UInt8.ofNat (v % 256))).size = pre.size + 1 := by simp
    simpa [hsz] using ByteArray.getElem_push_eq (pre.push (UInt8.ofNat (v % 256))) _
  have hb2 : (pushU32LE pre v ++ suf)[pre.size + 2]'(by omega) = UInt8.ofNat ((v / 65536) % 256) := by
    rw [ByteArray.getElem_append_left (by simp [pushU32LE_size])]
    unfold pushU32LE
    rw [ByteArray.getElem_push_lt _ _ _ (by simp)]
    have hsz : ((pre.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))).size = pre.size + 2 := by
      simp
    simpa [hsz] using ByteArray.getElem_push_eq
      ((pre.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))) _
  have hb3 : (pushU32LE pre v ++ suf)[pre.size + 3]'(by omega) = UInt8.ofNat ((v / 16777216) % 256) := by
    rw [ByteArray.getElem_append_left (by simp [pushU32LE_size])]
    unfold pushU32LE
    have hsz : (((pre.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))).push
        (UInt8.ofNat ((v / 65536) % 256))).size = pre.size + 3 := by
      simp
    simpa [hsz] using ByteArray.getElem_push_eq
      (((pre.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat ((v / 256) % 256))).push
        (UInt8.ofNat ((v / 65536) % 256))) _
  rw [hb0, hb1, hb2, hb3]
  simp only [UInt8.toNat_ofNat']
  congr 1
  congr 1
  omega

theorem readU64LE_pushU64LE (pre : ByteArray) (v : Nat) (hv : v < 18446744073709551616) (suf : ByteArray) :
    readU64LE (pushU64LE pre v ++ suf) pre.size = .ok (v, pre.size + 8) := by
  unfold readU64LE pushU64LE
  have hrew : pushU32LE (pushU32LE pre (v % 4294967296)) (v / 4294967296) ++ suf =
      pushU32LE pre (v % 4294967296) ++ (pushU32LE ByteArray.empty (v / 4294967296) ++ suf) := by
    rw [pushU32LE_append (pushU32LE pre (v % 4294967296)), ByteArray.append_assoc]
  have h1 : readU32LE (pushU32LE (pushU32LE pre (v % 4294967296)) (v / 4294967296) ++ suf) pre.size =
      .ok (v % 4294967296, pre.size + 4) := by
    rw [hrew]
    exact readU32LE_pushU32LE pre (v % 4294967296) (Nat.mod_lt _ (by decide)) _
  rw [h1]
  have hsz : (pushU32LE pre (v % 4294967296)).size = pre.size + 4 := pushU32LE_size _ _
  have h2 : readU32LE (pushU32LE (pushU32LE pre (v % 4294967296)) (v / 4294967296) ++ suf)
      (pre.size + 4) = .ok (v / 4294967296, pre.size + 8) := by
    rw [← hsz]
    have hlt : v / 4294967296 < 4294967296 := by omega
    simpa [hsz, Nat.add_assoc] using readU32LE_pushU32LE (pushU32LE pre (v % 4294967296)) (v / 4294967296) hlt suf
  simp only [bind, Except.bind, h2]
  congr 1
  congr 1
  omega

theorem readExtraU16_pushExtraU16 (pre : ByteArray) (v : Nat) (hv : v < 65536) (suf : ByteArray) :
    readExtraU16 (pushExtraU16 pre v ++ suf) pre.size = .ok (v, (pushExtraU16 pre v).size) := by
  unfold readExtraU16 pushExtraU16
  by_cases hlt : v < 255
  · simp only [hlt, ↓reduceIte]
    rw [readByte_push_append]
    have hv' : (UInt8.ofNat v).toNat = v := by
      rw [UInt8.toNat_ofNat']; omega
    simp [bind, Except.bind, hv', hlt]
  · simp only [hlt, ↓reduceIte]
    have hrew : pushU16LE (pre.push 0xFF) v ++ suf =
        pre.push 0xFF ++ (pushU16LE ByteArray.empty v ++ suf) := by
      rw [pushU16LE_append (pre.push 0xFF), ByteArray.append_assoc]
    have hb : readByte (pushU16LE (pre.push 0xFF) v ++ suf) pre.size = .ok (0xFF, pre.size + 1) := by
      rw [hrew]
      exact readByte_push_append pre 0xFF _
    rw [hb]
    have hsz : (pre.push 0xFF).size = pre.size + 1 := ByteArray.size_push
    have hu : readU16LE (pushU16LE (pre.push 0xFF) v ++ suf) (pre.size + 1) = .ok (v, pre.size + 3) := by
      rw [← hsz]
      simpa [hsz, Nat.add_assoc] using readU16LE_pushU16LE (pre.push 0xFF) v hv suf
    have hge : v ≥ 255 := by omega
    have hsz2 : (pushU16LE (pre.push 0xFF) v).size = pre.size + 3 := by
      simp [pushU16LE_size]
    simp [bind, Except.bind, hu, hge, hsz2]

theorem pushExtraU16_append (pre : ByteArray) (v : Nat) :
    pushExtraU16 pre v = pre ++ pushExtraU16 ByteArray.empty v := by
  unfold pushExtraU16
  by_cases hlt : v < 255
  · simp only [hlt, ↓reduceIte]
    exact ByteArray.push_eq_append pre (UInt8.ofNat v)
  · simp only [hlt, ↓reduceIte]
    rw [pushU16LE_append, pushU16LE_append (ByteArray.empty.push 0xFF)]
    rw [ByteArray.push_eq_append pre 0xFF, ByteArray.append_assoc]

theorem unpackStreamModes_packStreamModes (mLit mTok mLo mHi : StreamMode) :
    unpackStreamModes (packStreamModes mLit mTok mLo mHi) = (mLit, mTok, mLo, mHi) := by
  cases mLit <;> cases mTok <;> cases mLo <;> cases mHi <;> rfl

theorem BlockType.fromUInt8_toUInt8 (bt : BlockType) :
    BlockType.fromUInt8 bt.toUInt8 = .ok bt := by
  cases bt <;> rfl

/-! ### `allEqualByte` and `replicateByte` Equivalence -/

theorem allEqualByte_go_true (bs : ByteArray) (b : UInt8) (i : Nat)
    (h : allEqualByte.go bs b i = true) :
    ∀ j, i ≤ j → (hj : j < bs.size) → bs[j] = b := by
  intro j hij hj
  unfold allEqualByte.go at h
  split at h
  · split at h
    · rename_i heq
      by_cases hji : j = i
      · subst hji; exact eq_of_beq heq
      · exact allEqualByte_go_true bs b (i + 1) h j (by omega) hj
    · contradiction
  · omega
termination_by bs.size - i

theorem replicateByte_eq_of_allEqualByte (bs : ByteArray) (b : UInt8)
    (h : allEqualByte bs b = true) :
    replicateByte bs.size b = bs := by
  apply ByteArray.ext
  apply Array.ext
  · simp [replicateByte]
  · intro i hi1 hi2
    have hlt : i < bs.size := hi2
    have heq := allEqualByte_go_true bs b 0 h i (Nat.zero_le i) hlt
    change (replicateByte bs.size b).data[i] = bs[i]
    rw [heq]
    simp [replicateByte]

theorem replicateByte_size (n : Nat) (b : UInt8) : (replicateByte n b).size = n := by
  change (Array.replicate n b).size = n
  simp

/-! ### `pushU32List` and `pushU16List` Lemmas -/

theorem pushU32List_append (pre : ByteArray) (vs : List Nat) :
    pushU32List pre vs = pre ++ pushU32List ByteArray.empty vs := by
  induction vs generalizing pre with
  | nil => simp [pushU32List]
  | cons v rest ih =>
    simp only [pushU32List]
    rw [ih (pushU32LE pre v), ih (pushU32LE ByteArray.empty v)]
    rw [pushU32LE_append pre v, ByteArray.append_assoc]

theorem pushU32List_size (pre : ByteArray) (vs : List Nat) :
    (pushU32List pre vs).size = pre.size + 4 * vs.length := by
  induction vs generalizing pre with
  | nil => simp [pushU32List]
  | cons v rest ih =>
    simp only [pushU32List, List.length_cons]
    rw [ih, pushU32LE_size]
    omega

theorem pushU16List_append (pre : ByteArray) (vs : List Nat) :
    pushU16List pre vs = pre ++ pushU16List ByteArray.empty vs := by
  induction vs generalizing pre with
  | nil => simp [pushU16List]
  | cons v rest ih =>
    simp only [pushU16List]
    rw [ih (pushU16LE pre v), ih (pushU16LE ByteArray.empty v)]
    rw [pushU16LE_append pre v, ByteArray.append_assoc]

theorem pushU16List_size (pre : ByteArray) (vs : List Nat) :
    (pushU16List pre vs).size = pre.size + 2 * vs.length := by
  induction vs generalizing pre with
  | nil => simp [pushU16List]
  | cons v rest ih =>
    simp only [pushU16List, List.length_cons]
    rw [ih, pushU16LE_size]
    omega

theorem readU16LE_pushU16List_get (pre : ByteArray) (vs : List Nat)
    (hAll : ∀ v ∈ vs, v < 65536) (idx : Nat) (hIdx : idx < vs.length) (suf : ByteArray) :
    readU16LE (pushU16List pre vs ++ suf) (pre.size + 2 * idx) =
      .ok (vs[idx]'hIdx, pre.size + 2 * idx + 2) := by
  induction vs generalizing pre idx with
  | nil => simp at hIdx
  | cons v rest ih =>
    cases idx with
    | zero =>
      simp only [pushU16List, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      rw [pushU16List_append (pushU16LE pre v) rest, ByteArray.append_assoc]
      exact readU16LE_pushU16LE pre v (hAll v (by simp)) _
    | succ k =>
      simp only [pushU16List, List.getElem_cons_succ]
      have hsz : (pushU16LE pre v).size = pre.size + 2 := pushU16LE_size pre v
      have hpos : pre.size + 2 * (k + 1) = (pushU16LE pre v).size + 2 * k := by omega
      rw [hpos]
      have hAll' : ∀ u ∈ rest, u < 65536 := fun u hu => hAll u (by simp [hu])
      have hres := ih (pushU16LE pre v) hAll' k (by simp at hIdx; omega)
      simpa [hsz, Nat.add_assoc, Nat.mul_add] using hres

theorem readInitStates_go_pushU32List (pre : ByteArray) (vs : List Nat) (acc : Array Nat)
    (count : Nat) (hCount : acc.size + vs.length = count)
    (hBounds : ∀ v ∈ vs, ransL ≤ v ∧ v < 4294967296) (suf : ByteArray) :
    readInitStates.go (pushU32List pre vs ++ suf) count vs.length pre.size acc hCount =
      .ok (⟨acc ++ vs.toArray, by simp; omega⟩, pre.size + 4 * vs.length) := by
  induction vs generalizing pre acc with
  | nil =>
    simp [readInitStates.go, pushU32List]
  | cons v rest ih =>
    simp only [List.length_cons, readInitStates.go, pushU32List]
    have hv := hBounds v (by simp)
    have hread : readU32LE (pushU32List (pushU32LE pre v) rest ++ suf) pre.size =
        .ok (v, pre.size + 4) := by
      rw [pushU32List_append (pushU32LE pre v) rest, ByteArray.append_assoc]
      exact readU32LE_pushU32LE pre v hv.2 _
    rw [hread]
    simp only [bind, Except.bind, hv.1, ↓reduceIte]
    have hsz : (pushU32LE pre v).size = pre.size + 4 := pushU32LE_size pre v
    have hCount' : (acc.push v).size + rest.length = count := by
      simp at hCount ⊢; omega
    have hBounds' : ∀ u ∈ rest, ransL ≤ u ∧ u < 4294967296 := fun u hu => hBounds u (by simp [hu])
    have hih := ih (pushU32LE pre v) (acc.push v) hCount' hBounds'
    simp only [hsz] at hih
    rw [hih]
    have harr : acc.push v ++ rest.toArray = acc ++ (v :: rest).toArray := by
      apply Array.ext'
      simp
    have hpos : pre.size + 4 + 4 * rest.length = pre.size + 4 * (rest.length + 1) := by omega
    simp [harr, hpos]

theorem readInitStates_pushU32List (pre : ByteArray) (states : Array Nat)
    (hBounds : ∀ v ∈ states.toList, ransL ≤ v ∧ v < 4294967296) (suf : ByteArray) :
    readInitStates (pushU32List pre states.toList ++ suf) pre.size states.size =
      .ok (⟨states, rfl⟩, pre.size + 4 * states.size) := by
  unfold readInitStates
  have hlen : states.toList.length = states.size := Array.length_toList
  have h1 := readInitStates_go_pushU32List pre states.toList #[] states.size
    (by simp [hlen]) hBounds suf
  have hEq : readInitStates.go (pushU32List pre states.toList ++ suf) states.size states.size pre.size #[] (by simp) =
      readInitStates.go (pushU32List pre states.toList ++ suf) states.size states.toList.length pre.size #[] (by simp [hlen]) := by
    cases hlen
    rfl
  rw [hEq, h1]
  simp [hlen]

end NeonZ5
