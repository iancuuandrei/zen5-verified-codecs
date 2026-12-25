import Astra

/- Reproducible, dependency-free AS64 fixtures. All JSON strings come from
   controlled ASCII identifiers. Integer fingerprints are FNV-1a/64 in hex. -/
namespace Fixtures
open Astra

def randomBytes (n : Nat) (seed : UInt32 := 0x9182ae71) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  let mut x := seed
  for _ in [:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 17)
    x := x ^^^ (x <<< 5)
    b := b.push x.toUInt8
  return b

def cycleBytes (seed : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [:n] do b := b.push (octet seed (i % seed.size))
  return b

def fnv (b : ByteArray) : String := Id.run do
  let mut h : UInt64 := 14695981039346656037
  for x in b do h := (h ^^^ x.toUInt64) * 1099511628211
  let ds := Nat.toDigits 16 h.toNat
  return String.ofList (List.replicate (16 - ds.length) '0' ++ ds)

structure Sample where
  name : String
  src : ByteArray
  kinds : String
  /-- Assert a particular first match, including its length. -/
  first : Option (Nat × Nat) := none

def periodic (name : String) (seed : ByteArray) (m : Nat) : Sample :=
  ⟨name, cycleBytes seed (seed.size + m), "C", some (seed.size,m)⟩

def story := "The notebooks in the tower held a century of coastal weather. Each morning the keeper read the brass gauge, tapped the glass and wrote a number in blue ink. The last line of the page was always left for a ship's name.\n\nWhen the tower closed, the notebooks went to the library. One winter I spent six weeks matching each name to the port records. Most made the crossing in three days. A few waited out the weather at anchor, and a single ship made the crossing twice under different names. The keeper had drawn the same tiny bird next to both entries.\n"

def samples : IO (List Sample) := do
  let code := (← IO.FS.readFile "Astra/Stream.lean").replace "\r\n" "\n"
  let random := randomBytes 65535
  let full := cycleBytes "0123456789ABCDEF".toUTF8 65535
  let alphabet := pack ((List.range 256).map UInt8.ofNat)
  let far := "ABCD".toUTF8 ++ cycleBytes (pack [0]) 65527 ++ "ABCD".toUTF8
  let mut dense := ByteArray.empty
  for i in [:3200] do
    dense := dense ++ "rec=".toUTF8 ++ pack (word i) ++ "/id\n".toUTF8
  return [
    { name := "empty", src := ByteArray.empty, kinds := "" },
    { name := "one_ff", src := pack [255], kinds := "R" },
    periodic "witness_16" (pack [65]) 15,
    periodic "rle_d1" (pack [0]) 65534,
    periodic "rle_d3" "abc".toUTF8 4096,
    periodic "rle_d16" "0123456789ABCDEF".toUTF8 8179,
    periodic "d256" alphabet 900,
    periodic "d257" (alphabet.push 129) 900,
    periodic "ll6_ml18" "abcdef".toUTF8 18,
    periodic "ll7_ml19" "abcdefg".toUTF8 19,
    periodic "ll261_ml273" (randomBytes 261) 273,
    periodic "ll262_ml274" (randomBytes 262) 274,
    { name := "d65531", src := far, kinds := "C" },
    { name := "random", src := random, kinds := "R" },
    { name := "block_plus_one", src := full.push 42, kinds := "CR" },
    { name := "multi", src := full ++ random ++ full ++ pack [0,255,1], kinds := "CRCR" },
    { name := "text", src := story.toUTF8, kinds := "C" },
    { name := "code", src := code.toUTF8, kinds := "C" },
    { name := "many_commands", src := dense, kinds := "C" }
  ]

def inspect (s : Sample) (z : ByteArray) : IO (List String) := do
  let mut off := magic.size
  let mut kinds := ""
  let mut blocks := #[]
  for _ in [:s.kinds.length] do
    let some (n, p) := peek z off | throw (IO.userError "missing header")
    let compressed := p < n
    kinds := kinds.push (if compressed then 'C' else 'R')
    let mut fields := s!"\"at\":{off},\"n\":{n},\"p\":{p}"
    if compressed then
      let some (c, h) := peek z (off+4) | throw (IO.userError "missing counts")
      let some (x, y) := peek z (off+8) | throw (IO.userError "missing sizes")
      let lit := p - 8 - 2*c - h - x - y
      fields := fields ++ s!",\"commands\":{c},\"high\":{h},\"lx\":{x},\"mx\":{y},\"lit\":{lit}"
      if off = magic.size then
        if let some expected := s.first then
          let i := off + 12
          let t := (octet z i).toNat
          let some (d, _) := readDist (t/128) (octet z (i+c))
            (items (z.extract (i+2*c) (i+2*c+h))) | throw (IO.userError "missing distance")
          let j := i+2*c+h+x
          let some (m, _) := readLen 15 (t/8%16) (items (z.extract j (j+y)))
            | throw (IO.userError "missing match length")
          unless c = 1 ∧ expected = (d,m+4) do
            throw (IO.userError s!"{s.name} expected one match {expected}, saw {c}, {(d,m+4)}")
          fields := fields ++ s!",\"distance\":{d},\"match\":{m+4}"
    blocks := blocks.push ("{" ++ fields ++ "}")
    off := off+4+p
  unless kinds = s.kinds ∧ off+4 = z.size ∧ peek z off = some (0,0) do
    throw (IO.userError s!"{s.name} unexpected block layout {kinds}")
  return blocks.toList

def writeSample (s : Sample) : IO String := do
  let bin := "vectors/" ++ s.name ++ ".bin"
  let zpk := "vectors/" ++ s.name ++ ".zpk"
  let z := encode s.src
  let blocks ← inspect s z
  IO.FS.writeBinFile bin s.src
  IO.FS.writeBinFile zpk z
  let original ← IO.FS.readBinFile bin
  let stored ← IO.FS.readBinFile zpk
  let .ok result := decode stored | throw (IO.userError s!"{s.name} decode failed")
  unless s.src = original ∧ z = stored ∧ result = original do
    throw (IO.userError s!"{s.name} byte mismatch")
  IO.println s!"ok  {s.name}  {s.src.size} -> {z.size}  {s.kinds}"
  return "    {" ++ s!"\"name\":\"{s.name}\",\"input\":\"{bin}\",\"frame\":\"{zpk}\"," ++
    s!"\"input_bytes\":{s.src.size},\"frame_bytes\":{z.size}," ++
    s!"\"input_fnv1a64\":\"{fnv original}\",\"frame_fnv1a64\":\"{fnv stored}\"," ++
    "\"blocks\":[" ++ String.intercalate "," blocks ++ "]}"

end Fixtures

def main : IO Unit := do
  IO.FS.createDirAll "vectors"
  let records ← (← Fixtures.samples).mapM Fixtures.writeSample
  IO.FS.writeFile "golden_vectors.json"
    ("{\n  \"format\":\"AS64\",\n  \"vectors\":[\n" ++
      String.intercalate ",\n" records ++ "\n  ]\n}\n")
  IO.println s!"Verified {records.length} pairs from disk."
