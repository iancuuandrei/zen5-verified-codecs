import Astra.Parse

namespace Astra

/-- Four word counts, then six concatenated planes. Literal count is implicit. -/
def Plan.payload (p : Plan) : ByteArray :=
  let s := p.side
  pack (word p.tags.length ++ word s.hi.length ++ word s.lx.length ++ word s.mx.length ++
        (p.tags ++ (s.lo ++ (s.hi ++ (s.lx ++ (s.mx ++ s.lit))))))

def readPlanes (n c h x y : Nat) (bs : Bytes) : Except DecodeError ByteArray :=
  if 2*c + h + x + y ≤ bs.length then
    let (tags, r₁) := bs.splitAt c
    let (lo, r₂) := r₁.splitAt c
    let (hi, r₃) := r₂.splitAt h
    let (lx, r₄) := r₃.splitAt x
    let (mx, lit) := r₄.splitAt y
    run n tags ⟨lo, hi, lx, mx, lit⟩ ByteArray.empty
  else .error .badPlanes

def decodeCompressed (n : Nat) (b : ByteArray) : Except DecodeError ByteArray :=
  match items b with
  | a::b::c::d::e::f::g::h::bs =>
    readPlanes n (join a b) (join c d) (join e f) (join g h) bs
  | _ => .error .badPlanes

/-- The extra streams use at most three bytes per match. Each match produces
    at least four, so every directory count fits even on the raw fallback. -/
def Fits (p : Plan) (budget : Nat) : Prop :=
  p.side.lo.length = p.tags.length ∧ p.tags.length ≤ budget ∧
  p.side.hi.length ≤ budget ∧ p.side.lx.length ≤ budget ∧ p.side.mx.length ≤ budget

private theorem high_bound (d : Nat) : (high d).length ≤ 1 := by
  unfold high
  split <;> simp

private theorem excess_bound (base x : Nat) : (excess base x).length ≤ 3 := by
  unfold excess
  split
  · decide
  · split <;> simp [word]

private theorem Fits.prepend {p : Plan} {k : Nat} (hp : Fits p k)
    (c : Cmd) (h : 4 ≤ c.len) : Fits (Astra.prepend p c) (k + c.literals.size + c.len) := by
  have := high_bound c.dist
  have := excess_bound 7 c.literals.size
  have := excess_bound 15 (c.len-4)
  unfold Fits at hp
  simp only [Fits, Astra.prepend, List.length_cons, List.length_append]
  omega

private theorem History.fits {n : Nat} {rev : List Cmd} {dst : ByteArray}
    (hist : History n rev dst) {p : Plan} {k : Nat} (hp : Fits p k) :
    Fits (rev.foldl prepend p) (k + dst.size) := by
  induction hist generalizing p k with
  | start => simpa
  | @emit _ dst c _ hc ih =>
    rw [List.foldl_cons, expand, copy_size, ByteArray.size_append,
      show k + (dst.size + c.literals.size + c.len) = k + c.literals.size + c.len + dst.size
        by omega]
    exact ih (hp.prepend c hc.2.2.1)

theorem Log.fits {b : ByteArray} (a : Log b) : Fits a.plan b.size := by
  have ha := a.bound
  have hp : Fits a.plan (0 + (b.extract 0 a.anchor).size) := a.sound.fits (by simp [Fits])
  simp only [ByteArray.size_extract, Fits] at hp
  unfold Fits
  omega

private theorem split_prefix (xs ys : Bytes) :
    (xs ++ ys).splitAt xs.length = (xs, ys) := by simp [List.splitAt_eq]

theorem decode_payload (n : Nat) (p : Plan) (hn : n < 65536) (hf : Fits p n) :
    decodeCompressed n p.payload = replay n p := by
  obtain ⟨lo, tags, hi, lx, mx⟩ := hf
  simp only [decodeCompressed, Plan.payload, items_pack, word,
    List.cons_append, List.nil_append, join_word p.tags.length (by omega),
    join_word p.side.hi.length (by omega), join_word p.side.lx.length (by omega),
    join_word p.side.mx.length (by omega), readPlanes]
  rw [ite_eq_left (by simp only [List.length_append]; omega), split_prefix]
  simp only [← lo, split_prefix]
  rfl

/-- Actual bytes through the compressed parser and growing-window LZ loop.
    This holds for *every* certified parse, without a size/selection guard. -/
theorem compressed_stream_roundtrip {b : ByteArray} (a : Log b) (hn : b.size < 65536) :
    decodeCompressed b.size a.plan.payload = .ok b :=
  (decode_payload _ _ hn a.fits).trans (a.replay hn)

def candidate (b : ByteArray) : ByteArray := (parse b).plan.payload

def encodeBlock (b : ByteArray) : ByteArray :=
  let z := candidate b
  if z.size < b.size then z else b

def decodeBlock (n : Nat) (payload : ByteArray) : Except DecodeError ByteArray :=
  if payload.size = n then .ok payload
  else if payload.size < n then decodeCompressed n payload
  else .error .badSize

private theorem run_size {n : Nat} {ts : Bytes} {s : Side} {dst out : ByteArray}
    (ok : run n ts s dst = .ok out) : out.size = n := by
  induction ts generalizing s dst with
  | nil =>
    rw [run] at ok
    split at ok
    · rename_i h
      cases ok
      rw [ByteArray.size_append, pack_size]
      exact h.2.2.2.2
    · contradiction
  | cons _ _ ih =>
    rw [run] at ok
    split at ok
    · contradiction
    · split at ok
      · exact ih ok
      · contradiction

/-- This also covers arbitrary externally produced payloads. -/
theorem decodeBlock_size {n : Nat} {payload out : ByteArray}
    (ok : decodeBlock n payload = .ok out) : out.size = n := by
  unfold decodeBlock at ok
  split at ok
  · cases ok
    assumption
  split at ok
  · unfold decodeCompressed at ok
    split at ok
    · unfold readPlanes at ok
      split at ok
      · exact run_size ok
      · contradiction
    · contradiction
  · contradiction

theorem compressed_block_roundtrip (b : ByteArray) (hn : b.size < 65536)
    (wins : (candidate b).size < b.size) :
    encodeBlock b = candidate b ∧ decodeBlock b.size (encodeBlock b) = .ok b := by
  have h : encodeBlock b = candidate b := ite_eq_left wins
  refine ⟨h, ?_⟩
  rw [h, decodeBlock, ite_eq_right (by omega), ite_eq_left wins]
  exact compressed_stream_roundtrip (parse b) hn

theorem block_roundtrip (b : ByteArray) (hn : b.size < 65536) :
    decodeBlock b.size (encodeBlock b) = .ok b := by
  by_cases wins : (candidate b).size < b.size
  · exact (compressed_block_roundtrip b hn wins).2
  · simp [encodeBlock, wins, decodeBlock]

theorem block_bound (b : ByteArray) : (encodeBlock b).size ≤ b.size := by
  unfold encodeBlock
  dsimp
  split <;> omega

/-- A whole family with guaranteed strict compression and overlap. For any
    nonempty seed and k, emit its last d bytes cyclically for d+k+18 bytes.
    Even the worst-case 17 bytes of metadata fit under this match length. -/
theorem overlapping_match_roundtrip (seed : ByteArray) (d k : Nat)
    (hd : 0 < d) (hw : d ≤ seed.size) (hn : seed.size + (d+k+18) < 65536) :
    let m := d+k+18
    let pay := (prepend {} ⟨seed, m, d⟩).payload
    d < m ∧ pay.size < seed.size + m ∧
      decodeBlock (seed.size + m) pay = .ok (copy d m seed) := by
  let m := d+k+18
  let n := seed.size + m
  let c : Cmd := ⟨seed, m, d⟩
  let p : Plan := prepend {} c
  have hm : 18 ≤ m := by unfold m; omega
  have legal : Legal n ByteArray.empty c := by
    simp only [Legal, ByteArray.size_empty, n, c]
    omega
  have fit : Fits p n := by
    have := Fits.prepend (p := {}) (k := 0) (by simp [Fits]) c legal.2.2.1
    simpa [n, p, c] using this
  have wins : p.payload.size < n := by
    have := high_bound d
    have := excess_bound 7 seed.size
    have := excess_bound 15 (m-4)
    simp only [Plan.payload, p, c, prepend, n, word, pack_size, List.length_append,
      items_length, List.length_cons, List.length_nil]
    omega
  refine ⟨by omega, wins, ?_⟩
  change decodeBlock n p.payload = .ok (copy d m seed)
  rw [decodeBlock, ite_eq_right (by omega), ite_eq_left wins, decode_payload _ _ hn fit]
  unfold p
  rw [replay_prepend hn legal]
  simp [replay, run, expand, c, copy_size, m, pack, show (⟨#[]⟩ : ByteArray) = ByteArray.empty
    from rfl]

/-- Kernel-evaluated reachability through the actual finder and block selector. -/
theorem overlap_witness :
    let b := pack (List.replicate 16 65)
    (parse b).rev.map (fun c => (c.literals.size, c.len, c.dist)) = [(1, 15, 1)] ∧
    (encodeBlock b).size = 11 ∧ decodeBlock b.size (encodeBlock b) = .ok b := by
  refine ⟨by decide +kernel, by decide +kernel, block_roundtrip _ ?_⟩
  decide +kernel

end Astra
