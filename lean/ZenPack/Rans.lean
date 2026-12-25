import ZenPack.Format

/-!
# 64-lane interleaved byte rANS with an 8-bit model

State `x` per lane is 16 bits, probabilities are multiples of 1/256, renormalisation is one byte.
Symbol `i` belongs to lane `i % 64`; all lanes refill from *one shared forward byte stream*, in
symbol order. With the state split into a high-byte and a low-byte ZMM register, one decoder step
is a handful of byte permutes and yields 64 symbols (see `SPEC.md` §6).

    payload = presence bitmap (32) | one frequency byte per present symbol
            | low state bytes (64) | high state bytes (64) | refill bytes
-/

namespace ZenPack

/-! ## The model -/

/-- First slot of symbol `s`: the sum of all smaller symbols' frequencies. -/
def start (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => start f s + f s

/-- Slot → symbol table for the symbols below `n`: symbol `s` fills `f s` consecutive slots. -/
def slots (f : Nat → Nat) : Nat → Array Nat
  | 0 => #[]
  | s + 1 => slots f s ++ Array.replicate (f s) s

/-- Frequencies as stored: 256 bytes, indexed by symbol. -/
abbrev freqOf (fs : ByteArray) (s : Nat) : Nat := (byteAt fs s).toNat

/-- Precomputed lookup tables. -/
structure Model where
  freq : Array Nat
  start : Array Nat
  slot : Array Nat

def Model.ofFreqs (fs : ByteArray) : Model where
  freq := (Array.range 256).map (freqOf fs)
  start := (Array.range 256).map (ZenPack.start (freqOf fs))
  slot := slots (freqOf fs) 256

/-! ## Decoder -/

/-- Read `n` frequencies, for symbols `s, s+1, …`; absent symbols (bitmap bit clear) get 0. -/
def readFreqs (a : ByteArray) : (n s p : Nat) → ByteArray → Res (ByteArray × Nat)
  | 0, _, p, fs => .ok (fs, p)
  | n + 1, s, p, fs =>
    if (byteAt a (s / 8)).toNat.testBit (s % 8) then do
      let f ← rd a p
      readFreqs a n (s + 1) (p + 1) (fs.push (UInt8.ofNat f))
    else readFreqs a n (s + 1) p (fs.push 0)

/-- Initial lane states: low bytes at `p`, high bytes at `p + 64`. -/
def readStates (a : ByteArray) (p : Nat) : Array Nat :=
  (Array.range lanes).map fun j =>
    (byteAt a (p + j)).toNat + 256 * (byteAt a (p + lanes + j)).toNat

/-- Decode `n` symbols, the first of which has index `i`; `p` is the refill cursor. -/
def ransLoop (m : Model) (a : ByteArray) :
    (n i p : Nat) → Array Nat → ByteArray → Res (Nat × Array Nat × ByteArray)
  | 0, _, p, st, out => .ok (p, st, out)
  | n + 1, i, p, st, out =>
    let j := i % lanes
    let x := st.getD j 0
    let s := m.slot.getD (x % 256) 0
    let y := m.freq.getD s 0 * (x / 256) + (x % 256 - m.start.getD s 0)
    if y < 256 then
      if h : p < a.size then
        ransLoop m a n (i + 1) (p + 1) (st.setIfInBounds j (y * 256 + a[p].toNat))
          (out.push (UInt8.ofNat s))
      else .error .truncated
    else ransLoop m a n (i + 1) p (st.setIfInBounds j y) (out.push (UInt8.ofNat s))

/-- Decode a rANS payload into exactly `n` bytes. Accepts only if the frequencies sum to 256, the
refill stream is used up exactly, and every lane ends in the encoder's initial state 256. -/
def ransDecode (a : ByteArray) (n : Nat) : Res ByteArray := do
  let (fs, p) ← readFreqs a 256 0 32 .empty
  if start (freqOf fs) 256 ≠ 256 then throw .badModel
  if a.size < p + 2 * lanes then throw .truncated
  let (p', st, out) ←
    ransLoop (.ofFreqs fs) a n 0 (p + 2 * lanes) (readStates a p) (.emptyWithCapacity n)
  if p' = a.size ∧ st = Array.replicate lanes 256 then return out else throw .badRans

/-! ## Encoder

rANS is last-in first-out: encode symbols from last to first, push refill bytes, then reverse. -/

/-- One byte of the presence bitmap: bit `k` is set iff symbol `8 * b + k` has non-zero frequency. -/
def bitmapByte (f : Nat → Nat) (b : Nat) : UInt8 :=
  let bit k := (f (8 * b + k) != 0).toNat
  UInt8.ofNat (bit 0 + 2 * bit 1 + 4 * bit 2 + 8 * bit 3 + 16 * bit 4 + 32 * bit 5 + 64 * bit 6
    + 128 * bit 7)

def tabulate (g : Nat → UInt8) : Nat → ByteArray
  | 0 => .empty
  | n + 1 => (tabulate g n).push (g n)

/-- The non-zero frequencies of the symbols below `n`, in order. -/
def packFreqs (f : Nat → Nat) : Nat → ByteArray
  | 0 => .empty
  | s + 1 => if f s = 0 then packFreqs f s else (packFreqs f s).push (UInt8.ofNat (f s))

/-- Encode symbols `n-1, …, 0` of `d`; refill bytes are pushed in reverse order. -/
def ransPush (m : Model) (d : ByteArray) : (n : Nat) → Array Nat → ByteArray → Array Nat × ByteArray
  | 0, st, rev => (st, rev)
  | i + 1, st, rev =>
    let s := (byteAt d i).toNat
    let f := m.freq.getD s 0
    let j := i % lanes
    let x := st.getD j 0
    if 256 * f ≤ x then
      let y := x / 256
      ransPush m d i (st.setIfInBounds j (y / f * 256 + (y % f + m.start.getD s 0)))
        (rev.push (UInt8.ofNat x))
    else ransPush m d i (st.setIfInBounds j (x / f * 256 + (x % f + m.start.getD s 0))) rev

/-- Do all of the first `n` bytes of `d` have non-zero frequency? -/
def allCoded (fs d : ByteArray) : Nat → Bool
  | 0 => true
  | n + 1 => freqOf fs (byteAt d n).toNat != 0 && allCoded fs d n

/-- What a frequency table must satisfy to code `d`. Checked at run time, so the heuristic that
proposes the table (`proposeFreqs`) needs no proof. -/
def Usable (fs d : ByteArray) : Prop :=
  fs.size = 256 ∧ start (freqOf fs) 256 = 256 ∧ allCoded fs d d.size = true

instance (fs d : ByteArray) : Decidable (Usable fs d) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- rANS payload for `d` under the model `fs`. -/
def ransEncodeWith (fs d : ByteArray) : ByteArray :=
  let r := ransPush (.ofFreqs fs) d d.size (Array.replicate lanes 256) .empty
  tabulate (bitmapByte (freqOf fs)) 32 ++ (packFreqs (freqOf fs) 256 ++
    (tabulate (fun j => UInt8.ofNat (r.1.getD j 0)) lanes ++
      (tabulate (fun j => UInt8.ofNat (r.1.getD j 0 / 256)) lanes ++ ⟨r.2.data.reverse⟩)))

/-! ### Untrusted heuristic: scale byte counts to sum to 256 -/

def countBytes (d : ByteArray) : (n : Nat) → Array Nat → Array Nat
  | 0, c => c
  | n + 1, c => countBytes d n (c.modify (byteAt d n).toNat (· + 1))

/-- Fix the rounding error one unit at a time, where it costs the fewest bits. -/
def rebalance (c : Array Nat) : (fuel : Nat) → Array Nat → Array Nat
  | 0, f => f
  | fuel + 1, f =>
    let sum := f.foldl (· + ·) 0
    let pick (ok : Nat → Bool) (better : Nat → Nat → Bool) : Option Nat :=
      (List.range 256).foldl (init := none) fun best s =>
        if ok (f.getD s 0) then
          match best with
          | none => some s
          | some b => if better s b then some s else best
        else best
    let cost s k := c.getD s 0 * k
    if sum < 256 then
      match pick (fun v => 0 < v && v < 255) (fun s b => cost s (f.getD b 0) > cost b (f.getD s 0)) with
      | some s => rebalance c fuel (f.modify s (· + 1))
      | none => -- a single distinct byte: give the spare slot to an unused symbol
        rebalance c fuel (f.modify (if f.getD 0 0 = 0 then 0 else 1) (· + 1))
    else if 256 < sum then
      match pick (1 < ·) (fun s b => cost s (f.getD b 0 - 1) < cost b (f.getD s 0 - 1)) with
      | some s => rebalance c fuel (f.modify s (· - 1))
      | none => f
    else f

def proposeFreqs (d : ByteArray) : ByteArray :=
  let c := countBytes d d.size (Array.replicate 256 0)
  let f := c.map fun k => if k = 0 then 0 else min 255 (max 1 ((k * 256 + d.size / 2) / d.size))
  let f := rebalance c 512 f
  tabulate (fun s => UInt8.ofNat (f.getD s 0)) 256

end ZenPack
