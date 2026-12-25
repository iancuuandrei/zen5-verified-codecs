import Astra.Stream

namespace Astra

/-- Extend in the original block. The comparison may cross the match start. -/
def stretch (b : ByteArray) (d : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel+1, i =>
    if octet b (i-d) = octet b i then stretch b d fuel (i+1) else i

private theorem copy_one {b : ByteArray} {i d : Nat} (hi : i < b.size)
    (hd : 0 < d) (hdi : d ≤ i) (eq : octet b (i-d) = octet b i) :
    (b.extract 0 i).push (octet (b.extract 0 i) ((b.extract 0 i).size - d)) =
      b.extract 0 (i+1) := by
  have sz : (b.extract 0 i).size = i := by rw [ByteArray.size_extract]; omega
  have h : i-d < (b.extract 0 i).size := by omega
  have e : octet (b.extract 0 i) (i-d) = octet b (i-d) := by
    rw [octet, dite_eq_left h, ByteArray.getElem_extract, octet, dite_eq_left (by omega)]
    simp
  rw [sz, e, eq, octet, dite_eq_left hi]
  apply ByteArray.ext
  rw [ByteArray.data_push, ByteArray.data_extract, ByteArray.data_extract,
    Array.extract_succ_right (by omega) (by simpa using hi), ByteArray.getElem_eq_getElem_data]

/-- At every distance, even one, a forward copy exactly reconstructs the
    prefix that the search extended. There is no upper bound of d on length. -/
theorem stretch_copy (b : ByteArray) (d fuel i : Nat)
    (hd : 0 < d) (hdi : d ≤ i) (room : i + fuel ≤ b.size) :
    let j := stretch b d fuel i
    i ≤ j ∧ j ≤ b.size ∧ copy d (j-i) (b.extract 0 i) = b.extract 0 j := by
  induction fuel generalizing i with
  | zero => simp [stretch, copy, show i ≤ b.size by omega]
  | succ k ih =>
    rw [stretch]
    split
    · rename_i h
      obtain ⟨hl, hu, he⟩ := ih (i+1) (by omega) (by omega)
      refine ⟨by omega, hu, ?_⟩
      rw [show stretch b d k (i+1) - i = stretch b d k (i+1) - (i+1) + 1 by omega,
          copy, copy_one (by omega) hd hdi h, he]
    · simp [copy, show i ≤ b.size by omega]

/-- Only confirmed matches reach the parser. All proof fields erase. -/
structure Hit (b : ByteArray) (i : Nat) where
  d : Nat
  stop : Nat
  positive : 0 < d
  inWindow : d ≤ i
  long : i + 4 ≤ stop
  fits : stop ≤ b.size
  exactCopy : copy d (stop-i) (b.extract 0 i) = b.extract 0 stop

def probe (b : ByteArray) (i d : Nat) : Option (Hit b i) :=
  if h : 0 < d ∧ d ≤ i ∧ i ≤ b.size then
    let j := stretch b d (b.size-i) i
    if long : i+4 ≤ j then
      have spec := stretch_copy b d (b.size-i) i h.1 h.2.1 (by omega)
      some ⟨d, j, h.1, h.2.1, long, spec.2.1, spec.2.2⟩
    else none
  else none

/- The search index is outside the correctness argument. Bucket links are
   1-based positions, zero means end of chain. All skipped positions are indexed. -/
private def key (b : ByteArray) (i : Nat) : Nat :=
  let v := (octet b i).toUInt32 ||| ((octet b (i+1)).toUInt32 <<< 8) |||
           ((octet b (i+2)).toUInt32 <<< 16) ||| ((octet b (i+3)).toUInt32 <<< 24)
  ((v * 2654435761) >>> 16).toNat % (min 16384 (b.size+1))

private def indexLoop (b : ByteArray) : Nat → Array Nat → Array Nat → Array Nat
  | 0, _, prev => prev
  | k+1, head, prev =>
    let bucket := key b prev.size
    let link := head[bucket]?.getD 0
    indexLoop b k (head.setIfInBounds bucket (prev.size+1)) (prev.push link)

private def gain {b i} (h : Hit b i) : Nat :=
  let m := h.stop - i
  m - (2 + wide h.d + (excess 15 (m-4)).length)

private def search (b : ByteArray) (prev : Array Nat) (i : Nat) :
    Nat → Nat → Option (Hit b i) → Option (Hit b i)
  | 0, _, best => best
  | _+1, 0, best => best
  | k+1, p+1, best =>
    let better := match probe b i (i-p) with
      | none => best
      | some found =>
        if gain found > (best.map gain).getD 0 then some found else best
    if (better.map (·.stop)).getD 0 = b.size then better
    else search b prev i k (prev[p]?.getD 0) better

private def choose (b : ByteArray) (prev : Array Nat) (i : Nat) : Option (Hit b i) :=
  let here := search b prev i 12 (prev[i]?.getD 0) none
  match here with
  | none => none
  | some h =>
    if h.stop-i ≥ 64 then here
    else
      let later := search b prev (i+1) 12 (prev[i+1]?.getD 0) none
      if (later.map gain).getD 0 > gain h then none else here

structure Log (b : ByteArray) where
  anchor : Nat
  rev : List Cmd
  bound : anchor ≤ b.size
  sound : History b.size rev (b.extract 0 anchor)

def Log.empty (b : ByteArray) : Log b :=
  ⟨0, [], Nat.zero_le _, by
    rw [ByteArray.extract_eq_empty_iff.mpr (by omega)]
    exact .start⟩

def Log.add {b i} (a : Log b) (h : Hit b i) (ha : a.anchor ≤ i) : Log b :=
  let c : Cmd := ⟨b.extract a.anchor i, h.stop-i, h.d⟩
  have hi := h.inWindow
  have hl := h.long
  have hf := h.fits
  have legal : Legal b.size (b.extract 0 a.anchor) c := by
    have := h.positive
    simp only [Legal, c, ByteArray.size_extract]
    omega
  have post : expand (b.extract 0 a.anchor) c = b.extract 0 h.stop := by
    simp only [expand, c, ByteArray.extract_append_extract, Nat.zero_min,
      Nat.max_eq_right ha]
    exact h.exactCopy
  ⟨h.stop, c :: a.rev, h.fits, by rw [← post]; exact .emit a.sound legal⟩

private def scan (b : ByteArray) (prev : Array Nat) : Nat → Nat → Log b → Log b
  | 0, _, a => a
  | k+1, i, a =>
    if h : a.anchor ≤ i ∧ i+4 ≤ b.size then
      match choose b prev i with
      | some hit => scan b prev k hit.stop (a.add hit h.1)
      | none => scan b prev k (i+1) a
    else a

def parse (b : ByteArray) : Log b :=
  let prev := indexLoop b (b.size-3) (Array.replicate (min 16384 (b.size+1)) 0)
    (Array.emptyWithCapacity b.size)
  scan b prev b.size 0 (Log.empty b)

def Log.plan {b} (a : Log b) : Plan :=
  a.rev.foldl prepend {side := {lit := items (b.extract a.anchor b.size)}}

theorem Log.replay {b} (a : Log b) (hn : b.size < 65536) :
    Astra.replay b.size a.plan = .ok b := by
  unfold plan
  rw [a.sound.replay hn]
  have h := a.bound
  simp only [Astra.replay, run, items_length, pack_items, ByteArray.size_extract]
  rw [ite_eq_left (by simp; omega),
    ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right h,
    ByteArray.extract_zero_size]

end Astra
