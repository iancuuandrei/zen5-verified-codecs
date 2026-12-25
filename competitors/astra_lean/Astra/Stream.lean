import Init

/-!
AS64 command model. The six planes are lists within a single block. Only the
block-local output and the frame use packed, randomly addressable byte arrays.
-/
namespace Astra

abbrev Bytes := List UInt8

def pack (xs : Bytes) : ByteArray := ⟨xs.toArray⟩
def items (b : ByteArray) : Bytes := b.data.toList

@[simp] theorem items_pack (xs : Bytes) : items (pack xs) = xs := rfl
@[simp] theorem pack_items (b : ByteArray) : pack (items b) = b := by simp [pack, items]
@[simp] theorem items_length (b : ByteArray) : (items b).length = b.size := rfl
@[simp] theorem pack_size (xs : Bytes) : (pack xs).size = xs.length := rfl

/-- All access is total. The decoder checks the offset before calling copy. -/
@[inline] def octet (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

def word (n : Nat) : Bytes := [UInt8.ofNat n, UInt8.ofNat (n / 256)]
@[inline] def join (lo hi : UInt8) : Nat := lo.toNat + 256 * hi.toNat

theorem join_word (n : Nat) (h : n < 65536) :
    join (UInt8.ofNat n) (UInt8.ofNat (n / 256)) = n := by
  simp only [join, UInt8.toNat_ofNat']
  omega

/-- Read from the growing output, including bytes just written by this match. -/
def copy (d : Nat) : Nat → ByteArray → ByteArray
  | 0, out => out
  | k+1, out => copy d k (out.push (octet out (out.size - d)))

theorem copy_size (d k : Nat) (out : ByteArray) : (copy d k out).size = out.size + k := by
  induction k generalizing out with
  | zero => rfl
  | succ k ih => rw [copy, ih, ByteArray.size_push]; omega

structure Cmd where
  literals : ByteArray
  len : Nat
  dist : Nat

def expand (dst : ByteArray) (c : Cmd) : ByteArray :=
  copy c.dist c.len (dst ++ c.literals)

abbrev Legal (n : Nat) (dst : ByteArray) (c : Cmd) : Prop :=
  0 < c.dist ∧ c.dist ≤ dst.size + c.literals.size ∧
  4 ≤ c.len ∧ dst.size + c.literals.size + c.len ≤ n

/-- The order on the spine is newest command first, as in the encoder. -/
inductive History (n : Nat) : List Cmd → ByteArray → Prop where
  | start : History n [] ByteArray.empty
  | emit {rev dst c} : History n rev dst → Legal n dst c →
      History n (c :: rev) (expand dst c)

/-- At the escape code store a byte, or 255 and a little-endian excess. -/
def excess (base x : Nat) : Bytes :=
  if x < base then []
  else if x < base + 255 then [UInt8.ofNat (x - base)]
  else 255 :: word (x - base - 255)

def readLen (base code : Nat) (xs : Bytes) : Option (Nat × Bytes) :=
  if code < base then some (code, xs)
  else match xs with
    | [] => none
    | x :: tail =>
      if x.toNat < 255 then some (base + x.toNat, tail)
      else match tail with
        | a :: b :: rest => some (base + 255 + join a b, rest)
        | _ => none

theorem read_excess (base x : Nat) (xs : Bytes) (h : x < 65536) :
    readLen base (min x base) (excess base x ++ xs) = some (x, xs) := by
  unfold readLen excess
  by_cases small : x < base
  · simp [small, Nat.min_eq_left (by omega : x ≤ base)]
  simp only [small, Nat.min_eq_right (by omega : base ≤ x), Nat.lt_irrefl, ite_false]
  by_cases mid : x < base + 255
  · simp only [mid, ite_true, List.cons_append, List.nil_append, UInt8.toNat_ofNat']
    rw [ite_eq_left (by omega)]
    congr 2
    omega
  · simp only [mid, ite_false, word, List.cons_append, List.nil_append]
    rw [ite_eq_right (by decide), join_word _ (by omega),
        show base + 255 + (x - base - 255) = x by omega]

def wide (d : Nat) : Nat := if d ≤ 256 then 0 else 1

def high (d : Nat) : Bytes :=
  if d ≤ 256 then [] else [UInt8.ofNat ((d - 1) / 256)]

def readDist (flag : Nat) (lo : UInt8) (xs : Bytes) : Option (Nat × Bytes) :=
  if flag = 0 then some (lo.toNat + 1, xs)
  else match xs with
    | [] => none
    | hi :: rest => if hi.toNat = 0 then none else some (join lo hi + 1, rest)

theorem read_distance (d : Nat) (xs : Bytes) (hp : 0 < d) (hb : d < 65536) :
    readDist (wide d) (UInt8.ofNat (d - 1)) (high d ++ xs) = some (d, xs) := by
  unfold readDist wide high
  split
  · simp only [↓reduceIte, List.nil_append, UInt8.toNat_ofNat']
    congr 2
    omega
  · simp only [Nat.one_ne_zero, ite_false, List.cons_append, List.nil_append,
      UInt8.toNat_ofNat']
    rw [ite_eq_right (by omega), join_word _ (by omega)]
    congr 2
    omega

def tag (l m d : Nat) : UInt8 :=
  UInt8.ofNat (min l 7 + 8 * min m 15 + 128 * wide d)

theorem tag_fields (l m d : Nat) :
    let t := (tag l m d).toNat
    t % 8 = min l 7 ∧ t / 8 % 16 = min m 15 ∧ t / 128 = wide d := by
  simp only [tag, wide, UInt8.toNat_ofNat']
  split <;> omega

structure Side where
  lo : Bytes := []
  hi : Bytes := []
  lx : Bytes := []
  mx : Bytes := []
  lit : Bytes := []

structure Plan where
  tags : Bytes := []
  side : Side := {}

def prepend (p : Plan) (c : Cmd) : Plan :=
  let l := c.literals.size
  let m := c.len - 4
  let d := c.dist
  ⟨tag l m d :: p.tags,
    ⟨UInt8.ofNat (d - 1) :: p.side.lo, high d ++ p.side.hi,
     excess 7 l ++ p.side.lx, excess 15 m ++ p.side.mx,
     items c.literals ++ p.side.lit⟩⟩

def next (t : UInt8) (s : Side) : Option (Cmd × Side) := do
  let low :: lo := s.lo | none
  let (d, hi) ← readDist (t.toNat / 128) low s.hi
  let (l, lx) ← readLen 7 (t.toNat % 8) s.lx
  let (m, mx) ← readLen 15 (t.toNat / 8 % 16) s.mx
  let (head, lit) := s.lit.splitAt l
  if head.length ≠ l then none
  else some (⟨pack head, m + 4, d⟩, ⟨lo, hi, lx, mx, lit⟩)

theorem next_prepend {n : Nat} {dst : ByteArray} {c : Cmd}
    (hn : n < 65536) (hc : Legal n dst c) (p : Plan) :
    next (tag c.literals.size (c.len - 4) c.dist) (prepend p c).side = some (c, p.side) := by
  obtain ⟨h₁, h₂, h₃⟩ := tag_fields c.literals.size (c.len - 4) c.dist
  unfold Legal at hc
  simp only [next, prepend, h₁, h₂, h₃, read_distance _ _ hc.1 (by omega),
    read_excess 7 c.literals.size _ (by omega), read_excess 15 (c.len - 4) _ (by omega),
    Option.bind_eq_bind, Option.bind_some, List.splitAt_eq, List.take_left' (items_length _),
    List.drop_left' (items_length _), items_length, pack_items, Nat.sub_add_cancel hc.2.2.1]
  simp

inductive DecodeError where
  | signature | truncated | trailing | badSize | badPlanes
  | badCommand | badMatch | badTail
  deriving Repr, DecidableEq

/-- Each iteration removes a control byte. Only trailing literals may remain. -/
def run (n : Nat) : Bytes → Side → ByteArray → Except DecodeError ByteArray
  | [], s, dst =>
    if s.lo = [] ∧ s.hi = [] ∧ s.lx = [] ∧ s.mx = [] ∧ dst.size + s.lit.length = n
    then .ok (dst ++ pack s.lit) else .error .badTail
  | t :: ts, s, dst =>
    match next t s with
    | none => .error .badCommand
    | some (c, r) =>
      if Legal n dst c then run n ts r (expand dst c) else .error .badMatch

def replay (n : Nat) (p : Plan) (dst : ByteArray := ByteArray.empty) :=
  run n p.tags p.side dst

/-- No disjointness premise. The very same step works for dist < len. -/
theorem replay_prepend {n : Nat} {dst : ByteArray} {c : Cmd}
    (hn : n < 65536) (hc : Legal n dst c) (p : Plan) :
    replay n (prepend p c) dst = replay n p (expand dst c) := by
  unfold replay
  rw [show (prepend p c).tags = _ :: p.tags from rfl, run, next_prepend hn hc p]
  simp [hc]

theorem History.replay {n : Nat} {rev : List Cmd} {dst : ByteArray}
    (hist : History n rev dst) (hn : n < 65536) (p : Plan) :
    Astra.replay n (rev.foldl prepend p) = Astra.replay n p dst := by
  induction hist generalizing p with
  | start => rfl
  | emit _ hc ih => rw [List.foldl_cons, ih, replay_prepend hn hc]

end Astra
