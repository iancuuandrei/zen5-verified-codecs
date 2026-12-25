import NeonZ5.Types

/-!
# NeonZ5 Unified Columnar Entropy Streams (`RAW` / `RLE` / `RANS16` / `RANS32`)

Provides the single reusable stream codec used across all four SOA columns
(`literals`, `tokens`, `off_lo`, `off_hi`) in `BLOCK_LZ`.

- `RAW`    (`mode = 0`): Uncompressed byte slice (memcpy speed).
- `RLE`    (`mode = 1`): Single repeated byte (1 byte wire size; `vpbroadcastb`).
- `RANS16` (`mode = 2`): 16-way interleaved 32-bit rANS (`M = 1024`, `L = 2^16`, `B = 2^16`, 1 ZMM).
- `RANS32` (`mode = 3`): 32-way interleaved 32-bit rANS (`M = 1024`, `L = 2^16`, `B = 2^16`, 2 ZMMs).

All 16 or 32 lanes share ONE contiguous 16-bit refill stream so the Zen 5 AVX-512 decoder
uses a single branchless `VPEXPANDW` (`_mm512_maskz_expandloadu_epi16`) per ZMM.
-/

namespace NeonZ5

/-! ### Frequency Counting & Normalized Table Construction (`sum freq = 1024`) -/

/-- Exact byte histogram of `data` (always returns an `Array` of size `256`). -/
def countBytes (data : ByteArray) : { a : Array Nat // a.size = 256 } :=
  go 0 (Array.replicate 256 0) (by simp)
where
  go (i : Nat) (acc : Array Nat) (hSz : acc.size = 256) : { a : Array Nat // a.size = 256 } :=
    if hi : i < data.size then
      let idx := data[i].toNat
      have hIdx : idx < acc.size := by
        have hlt : data[i].toNat < 256 := data[i].toNat_lt
        omega
      let acc' := acc.set idx (acc[idx] + 1) hIdx
      go (i + 1) acc' (by simp [acc', hSz])
    else
      ⟨acc, hSz⟩
  termination_by data.size - i

/-- Collect active `(symbol, count)` entries in strictly increasing symbol order `0..255`. -/
def collectActiveAux (counts : Array Nat) (hSz : counts.size = 256) :
    (k : Nat) → k ≤ 256 → List (UInt8 × Nat) → List (UInt8 × Nat)
  | 0, _, acc => acc
  | k + 1, hk, acc =>
    let c := counts[k]'(by omega)
    let acc' := if c > 0 then (UInt8.ofNat k, c) :: acc else acc
    collectActiveAux counts hSz k (by omega) acc'

def collectActive (counts : Array Nat) (hSz : counts.size = 256) : List (UInt8 × Nat) :=
  collectActiveAux counts hSz 256 (Nat.le_refl 256) []

/-- Sum of frequencies in an entry list. -/
def sumFreqs : List (UInt8 × Nat) → Nat
  | [] => 0
  | (_, f) :: rest => f + sumFreqs rest

/-- Find index of entry with largest frequency (for absorbing the small rounding deficit). -/
def maxFreqIdx (entries : List (UInt8 × Nat)) : Nat :=
  go entries 0 0 0
where
  go : List (UInt8 × Nat) → Nat → Nat → Nat → Nat
    | [], _, bestIdx, _ => bestIdx
    | (_, f) :: rest, curIdx, bestIdx, bestVal =>
      if f > bestVal then
        go rest (curIdx + 1) curIdx f
      else
        go rest (curIdx + 1) bestIdx bestVal

/-- Add `delta` to the frequency of the entry at position `targetIdx`. -/
def addAtIdx (targetIdx delta : Nat) : List (UInt8 × Nat) → List (UInt8 × Nat)
  | [] => []
  | (s, f) :: rest =>
    match targetIdx with
    | 0 => (s, f + delta) :: rest
    | n + 1 => (s, f) :: addAtIdx n delta rest

/--
Build normalized frequency entries for non-empty `data` summing to exactly `ransM = 1024`.

Uses `f_i = 1 + (c_i * (1024 - k)) / N` where `k = active.length ≤ 256`, which guarantees:
1. Every active symbol gets `f_i ≥ 1`.
2. `sum f_i ≤ k + (1024 - k) = 1024` (never overshoots!).
3. Adding `deficit = 1024 - sum f_i` to the most frequent symbol yields exact `sum = 1024`.
-/
def buildFreqEntries (data : ByteArray) : List (UInt8 × Nat) :=
  let ⟨counts, hSz⟩ := countBytes data
  let active := collectActive counts hSz
  let k := active.length
  let rem := ransM - k
  let n := data.size
  let scaled := active.map (fun (s, c) => (s, 1 + (c * rem) / n))
  let deficit := ransM - sumFreqs scaled
  let bestIdx := maxFreqIdx scaled
  addAtIdx bestIdx deficit scaled

/-! ### rANS Lookup Table (`freq`, `cum`, `symOfSlot`) -/

/-- Decoded rANS table (`M = 1024` slots). -/
structure RansTable where
  freq : Array Nat        -- size 256
  cum  : Array Nat        -- size 256
  symOfSlot : Array UInt8 -- size 1024
  hFreqSz : freq.size = 256
  hCumSz  : cum.size = 256
  hSlotSz : symOfSlot.size = ransM

/-- Fill `symOfSlot[start .. start + count)` with byte `sym`. -/
def fillSlots (slots : Array UInt8) (hSz : slots.size = ransM)
    (sym : UInt8) (start count : Nat) : { a : Array UInt8 // a.size = ransM } :=
  match count with
  | 0 => ⟨slots, hSz⟩
  | c + 1 =>
    if h : start < ransM then
      let slots' := slots.set start sym (by omega)
      fillSlots slots' (by simp [slots', hSz]) sym (start + 1) c
    else
      ⟨slots, hSz⟩

/-- Build a `RansTable` deterministically from normalized frequency entries. -/
def RansTable.ofEntries (entries : List (UInt8 × Nat)) : RansTable :=
  go entries 0
    (Array.replicate 256 0) (by simp)
    (Array.replicate 256 0) (by simp)
    (Array.replicate ransM 0) (by simp [ransM])
where
  go : List (UInt8 × Nat) → Nat →
      (freq : Array Nat) → freq.size = 256 →
      (cum : Array Nat) → cum.size = 256 →
      (slots : Array UInt8) → slots.size = ransM →
      RansTable
    | [], _, freq, hf, cum, hc, slots, hs =>
      { freq := freq, cum := cum, symOfSlot := slots,
        hFreqSz := hf, hCumSz := hc, hSlotSz := hs }
    | (sym, f) :: rest, runCum, freq, hf, cum, hc, slots, hs =>
      let idx := sym.toNat
      have hIdxF : idx < freq.size := by have := sym.toNat_lt; omega
      have hIdxC : idx < cum.size := by have := sym.toNat_lt; omega
      let freq' := freq.set idx f hIdxF
      let cum' := cum.set idx runCum hIdxC
      let ⟨slots', hs'⟩ := fillSlots slots hs sym runCum f
      go rest (runCum + f)
        freq' (by simp [freq', hf])
        cum' (by simp [cum', hc])
        slots' hs'

/-! ### Wire Serialization of Frequency Tables -/

/-- Encode `f ∈ [1, 1024]` as 1 byte (`f ≤ 128`) or 2 bytes (`129 ≤ f ≤ 1024`). -/
def pushFreqVal (buf : ByteArray) (f : Nat) : ByteArray :=
  let v := f - 1
  if v < 128 then
    buf.push (UInt8.ofNat v)
  else
    buf
      |>.push (UInt8.ofNat (128 + (v % 128)))
      |>.push (UInt8.ofNat (v / 128))

/-- Decode `f ∈ [1, 1024]` from 1 or 2 bytes (canonical). -/
def readFreqVal (src : ByteArray) (pos : Nat) : Except DecodeError (Nat × Nat) := do
  let (b0, pos1) ← readByte src pos
  if b0.toNat < 128 then
    .ok (b0.toNat + 1, pos1)
  else
    let (b1, pos2) ← readByte src pos1
    let v := (b0.toNat - 128) + 128 * b1.toNat
    if 128 ≤ v ∧ v < ransM then
      .ok (v + 1, pos2)
    else
      .error .ransInvalidFreq

def pushFreqEntriesAux (buf : ByteArray) : List (UInt8 × Nat) → ByteArray
  | [] => buf
  | (s, f) :: rest =>
    pushFreqEntriesAux (pushFreqVal (buf.push s) f) rest

/-- Serialize a non-empty frequency table (`1 ≤ entries.length ≤ 256`). -/
def pushFreqTable (buf : ByteArray) (entries : List (UInt8 × Nat)) : ByteArray :=
  pushFreqEntriesAux (buf.push (UInt8.ofNat (entries.length - 1))) entries

def readFreqEntriesAux (src : ByteArray) :
    Nat → Option Nat → Nat → List (UInt8 × Nat) → Except DecodeError (List (UInt8 × Nat) × Nat)
  | 0, _, pos, acc => .ok (acc.reverse, pos)
  | rem + 1, prev, pos, acc => do
    let (sym, pos1) ← readByte src pos
    match prev with
    | some p =>
      if p < sym.toNat then pure ()
      else .error .ransUnsortedSymbols
    | none => pure ()
    let (f, pos2) ← readFreqVal src pos1
    readFreqEntriesAux src rem (some sym.toNat) pos2 ((sym, f) :: acc)

/-- Deserialize and validate a frequency table (`sum freq = 1024`, strictly ascending symbols). -/
def readFreqTable (src : ByteArray) (pos : Nat) : Except DecodeError (List (UInt8 × Nat) × Nat) := do
  let (cntMinus1, pos1) ← readByte src pos
  let cnt := cntMinus1.toNat + 1
  let (entries, pos2) ← readFreqEntriesAux src cnt none pos1 []
  if sumFreqs entries == ransM then
    .ok (entries, pos2)
  else
    .error .ransFreqSumMismatch

/-! ### Single-Step & Multi-Lane Interleaved rANS Codec -/

/--
Single-symbol rANS encode step (`M = 1024`, `L = 65536`, `B = 65536`).
Prepends `0` or `1` 16-bit refill word onto `words` (building forward wire order during reverse scan).
-/
def ransEncStep (tbl : RansTable) (sym : UInt8) (x : Nat) (words : List Nat) : Nat × List Nat :=
  let idx := sym.toNat
  let f := tbl.freq[idx]'(by have := sym.toNat_lt; have := tbl.hFreqSz; omega)
  let c := tbl.cum[idx]'(by have := sym.toNat_lt; have := tbl.hCumSz; omega)
  let xMax := ransLDivM * ransB * f
  let (x', words') :=
    if x ≥ xMax then
      (x / ransB, (x % ransB) :: words)
    else
      (x, words)
  let xNew := (x' / f) * ransM + c + (x' % f)
  (xNew, words')

/--
Single-symbol rANS decode step.
Matches Zen 5 AVX-512 lane logic bit-for-bit (`slot = x & 1023`, `x' = freq * (x >> 10) + (slot - cum)`).
-/
def ransDecStep (tbl : RansTable) (x : Nat) (src : ByteArray)
    (wordsBase numWords wordIdx : Nat) : Except DecodeError (UInt8 × Nat × Nat) :=
  let slot := x % ransM
  have hSlot : slot < tbl.symOfSlot.size := by
    have := tbl.hSlotSz
    have hlt : x % ransM < ransM := Nat.mod_lt x (by decide)
    omega
  let sym := tbl.symOfSlot[slot]'hSlot
  let idx := sym.toNat
  let f := tbl.freq[idx]'(by have := sym.toNat_lt; have := tbl.hFreqSz; omega)
  let c := tbl.cum[idx]'(by have := sym.toNat_lt; have := tbl.hCumSz; omega)
  let x' := f * (x / ransM) + (slot - c)
  if x' < ransL then
    if wordIdx < numWords then
      match readU16LE src (wordsBase + 2 * wordIdx) with
      | .ok (lo, _) => .ok (sym, x' * ransB + lo, wordIdx + 1)
      | .error e => .error e
    else
      .error .ransTruncatedWords
  else
    .ok (sym, x', wordIdx)

/-- Push a list of `Nat`s as little-endian `u32_le` values. -/
def pushU32List (buf : ByteArray) : List Nat → ByteArray
  | [] => buf
  | v :: rest => pushU32List (pushU32LE buf v) rest

/-- Push a list of `Nat`s as little-endian `u16_le` values. -/
def pushU16List (buf : ByteArray) : List Nat → ByteArray
  | [] => buf
  | v :: rest => pushU16List (pushU16LE buf v) rest

/-- Read `count` `u32_le` rANS initial states, verifying every state `≥ ransL`. -/
def readInitStates (src : ByteArray) (pos count : Nat) :
    Except DecodeError ({ a : Array Nat // a.size = count } × Nat) :=
  go count pos #[] (by simp)
where
  go : (rem : Nat) → Nat → (acc : Array Nat) → acc.size + rem = count →
      Except DecodeError ({ a : Array Nat // a.size = count } × Nat)
    | 0, p, acc, h => .ok (⟨acc, by omega⟩, p)
    | rem + 1, p, acc, h => do
      let (st, p1) ← readU32LE src p
      if st ≥ ransL then
        go rem p1 (acc.push st) (by simp; omega)
      else
        .error .ransInvalidInitState

/-- Verify all lanes returned to `ransL` at stream end (free integrity check). -/
def checkFinalStates (states : Array Nat) : Bool :=
  go 0
where
  go (i : Nat) : Bool :=
    if h : i < states.size then
      if states[i] == ransL then go (i + 1) else false
    else
      true
  termination_by states.size - i

/-- Tail-recursive reverse-order `lanes`-way rANS encoder loop. -/
def encodeRansLoop (lanes : Nat) (hLanes : lanes > 0) (tbl : RansTable) (data : ByteArray) :
    (idx : Nat) → idx ≤ data.size →
    (states : Array Nat) → states.size = lanes →
    List Nat →
    { a : Array Nat // a.size = lanes } × List Nat
  | 0, _, states, hSt, words => (⟨states, hSt⟩, words)
  | idx + 1, hIdx, states, hSt, words =>
    let sym := data[idx]'(by omega)
    let lane := idx % lanes
    have hLane : lane < states.size := by
      have := Nat.mod_lt idx hLanes; omega
    let x := states[lane]'hLane
    let (xNew, words') := ransEncStep tbl sym x words
    let states' := states.set lane xNew hLane
    encodeRansLoop lanes hLanes tbl data idx (by omega) states' (by simp [states', hSt]) words'

/-- Encode a non-empty `ByteArray` using `lanes`-way interleaved rANS (`lanes = 16` or `32`). -/
def encodeRansPayload (lanes : Nat) (hLanes : lanes > 0) (data : ByteArray) : ByteArray :=
  if data.size == 0 then
    ByteArray.empty
  else
    let entries := buildFreqEntries data
    let tbl := RansTable.ofEntries entries
    let initStates := Array.replicate lanes ransL
    let (⟨finalStates, _⟩, words) :=
      encodeRansLoop lanes hLanes tbl data data.size (Nat.le_refl _) initStates (by simp [initStates]) []
    let buf0 := pushFreqTable ByteArray.empty entries
    let buf1 := pushU32List buf0 finalStates.toList
    let buf2 := pushU32LE buf1 words.length
    pushU16List buf2 words

/-- Tail-recursive forward `lanes`-way rANS decoder loop. -/
def decodeRansLoop (lanes : Nat) (hLanes : lanes > 0) (tbl : RansTable)
    (outLen : Nat) (src : ByteArray) (wordsBase numWords : Nat) :
    (i : Nat) → (states : Array Nat) → states.size = lanes →
    Nat → ByteArray → Except DecodeError (ByteArray × Array Nat × Nat)
  | i, states, hSt, wordIdx, out =>
    if hi : i < outLen then
      let lane := i % lanes
      have hLane : lane < states.size := by
        have := Nat.mod_lt i hLanes; omega
      let x := states[lane]'hLane
      match ransDecStep tbl x src wordsBase numWords wordIdx with
      | .error e => .error e
      | .ok (sym, xPrev, wordIdx') =>
        let states' := states.set lane xPrev hLane
        decodeRansLoop lanes hLanes tbl outLen src wordsBase numWords
          (i + 1) states' (by simp [states', hSt]) wordIdx' (out.push sym)
    else
      .ok (out, states, wordIdx)
  termination_by i => outLen - i

/-- Decode a `lanes`-way interleaved rANS stream of exact decoded length `outLen`. -/
def decodeRansPayload (lanes : Nat) (hLanes : lanes > 0)
    (outLen : Nat) (src : ByteArray) (pos : Nat) : Except DecodeError (ByteArray × Nat) := do
  if outLen == 0 then
    .ok (ByteArray.empty, pos)
  else
    let (entries, pos1) ← readFreqTable src pos
    let tbl := RansTable.ofEntries entries
    let (⟨initStates, hSt⟩, pos2) ← readInitStates src pos1 lanes
    let (numWords, pos3) ← readU32LE src pos2
    let wordsEnd := pos3 + 2 * numWords
    if wordsEnd ≤ src.size then
      let (out, finalStates, wordsUsed) ←
        decodeRansLoop lanes hLanes tbl outLen src pos3 numWords 0 initStates hSt 0 ByteArray.empty
      if wordsUsed != numWords then
        .error .ransTrailingWords
      else if !checkFinalStates finalStates then
        .error .ransFinalStateMismatch
      else
        .ok (out, wordsEnd)
    else
      .error .ransTruncatedWords

/-! ### Unified Columnar Stream Encode & Decode -/

/--
Select the best `StreamMode` (`RAW`, `RLE`, `RANS16`, `RANS32`) for a columnar byte stream.
- Empty -> `RAW` (0 bytes)
- Constant (`size ≥ 2`) -> `RLE` (1 byte)
- Medium (`128 ≤ size < 2048`) -> try `RANS16` (1 ZMM, 64B state overhead), keep if strictly smaller
- Large (`size ≥ 2048`) -> try `RANS32` (2 ZMMs, 128B state overhead, 2x Zen 5 ILP), keep if strictly smaller
-/
def encodeStream (data : ByteArray) : StreamMode × ByteArray :=
  if h0 : data.size == 0 then
    (.raw, ByteArray.empty)
  else if data.size ≥ 2 && allEqualByte data (data[0]'(by
      have : data.size ≠ 0 := by intro h; simp [h] at h0
      omega)) then
    (.rle, ByteArray.empty.push (data[0]'(by
      have : data.size ≠ 0 := by intro h; simp [h] at h0
      omega)))
  else if data.size ≥ 2048 then
    let r32 := encodeRansPayload rans32Lanes (by decide) data
    if r32.size < data.size then (.rans32, r32) else (.raw, data)
  else if data.size ≥ 128 then
    let r16 := encodeRansPayload rans16Lanes (by decide) data
    if r16.size < data.size then (.rans16, r16) else (.raw, data)
  else
    (.raw, data)

/-- Decode a columnar stream of known decoded length `outLen` under `mode`. -/
def decodeStream (mode : StreamMode) (outLen : Nat)
    (src : ByteArray) (pos : Nat) : Except DecodeError (ByteArray × Nat) :=
  match mode with
  | .raw => readBytes src pos outLen
  | .rle =>
    if outLen == 0 then
      .ok (ByteArray.empty, pos)
    else do
      let (b, pos1) ← readByte src pos
      .ok (replicateByte outLen b, pos1)
  | .rans16 => decodeRansPayload rans16Lanes (by decide) outLen src pos
  | .rans32 => decodeRansPayload rans32Lanes (by decide) outLen src pos

end NeonZ5
