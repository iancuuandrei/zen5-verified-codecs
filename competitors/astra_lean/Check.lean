import Astra

/- Deterministic stress/error tests and a tiny binary file front end.
   These cases construct wire bytes independently of the block encoder. -/
namespace Tests
open Astra

def expectError (b : ByteArray) (wanted : DecodeError) : IO Unit := do
  match decode b with
  | .error e => unless e = wanted do
      throw (IO.userError s!"expected {repr wanted}, got {repr e}")
  | .ok _ => throw (IO.userError s!"accepted invalid frame ({repr wanted})")

def expectBytes (encoded plain : ByteArray) : IO Unit := do
  match decode encoded with
  | .error e => throw (IO.userError s!"unexpected error {repr e}")
  | .ok b => unless b = plain do throw (IO.userError "byte mismatch")

def checkRoundtrip (b : ByteArray) : IO Unit := expectBytes (encode b) b

def frame (n : Nat) (bs : Bytes) : ByteArray :=
  magic ++ header n bs.length ++ pack bs ++ header 0 0

def badCases : List (ByteArray × DecodeError) :=
  let term := header 0 0
  let dir := word 1 ++ word 0 ++ word 0 ++ word 0
  let matchAtStart := pack (dir ++ [96,0])
  [ (ByteArray.empty, .signature),
    (pack [0,83,54,52] ++ term, .signature),
    (magic, .truncated),
    (magic ++ header 12 12 ++ pack [1,2], .truncated),
    (magic ++ term ++ pack [0], .trailing),
    (magic ++ header 0 1, .badSize),
    (frame 1 [12,13], .badSize),
    (frame 16 [], .badPlanes),
    (frame 16 [0,0,0,0,1,1,0], .badPlanes),
    (frame 16 (word 65535 ++ word 0 ++ word 0 ++ word 0), .badPlanes),
    (frame 16 (dir ++ [89]), .badPlanes),
    (frame 16 (dir ++ [217,0,65]), .badCommand), -- missing high byte
    (frame 16 ([1,0,1,0,0,0,0,0,217,0,0,65]), .badCommand), -- zero high byte
    (frame 16 (dir ++ [7,0]), .badCommand), -- missing literal extension
    (frame 24 (dir ++ [121,0,65]), .badCommand), -- missing match extension
    (frame 32 [1,0,0,0,0,0,2,0,121,0,255,1,65], .badCommand),
    (frame 16 (dir ++ [89,0]), .badCommand), -- short literal plane
    (frame 16 (dir ++ [89,1,65]), .badMatch), -- distance exceeds history
    (frame 16 (dir ++ [97,0,65]), .badMatch), -- overrun
    (frame 16 (dir ++ [81,0,65]), .badTail), -- underrun
    (frame 16 [1,0,0,0,1,0,0,0,89,0,2,65], .badTail), -- unused excess
    (frame 16 [1,0,1,0,0,0,0,0,89,0,1,65], .badTail), -- unused high byte
    (frame 16 [1,0,0,0,0,0,0,0,89,0,65,66], .badTail), -- extra literal
    (frame 16 [0,0,0,0,0,0,0,0], .badTail),
    (magic ++ header 1 1 ++ pack [65] ++ header 16 10 ++ matchAtStart ++ term, .badMatch) ]

def stress : IO Unit := do
  for (b, e) in badCases do expectError b e
  -- A full block with the greatest legal command count, followed by two literals.
  let k := 16383
  let codes := 1 :: List.replicate (k-1) (0 : UInt8)
  let data := word k ++ List.replicate 6 0 ++ codes ++ List.replicate k 0 ++ [65,66,67]
  expectBytes (frame 65535 data) (pack (List.replicate 65533 65 ++ [66,67]))
  -- Never accept a proper prefix, including one ending exactly on a block boundary.
  let probe := encode (pack (List.replicate 65536 222))
  for i in [:probe.size] do
    if let .ok _ := decode (probe.extract 0 i) then
      throw (IO.userError s!"accepted truncation at byte {i}")
  -- Each possible byte substitution in a compressed frame must return a result.
  let small := frame 16 [1,0,0,0,0,0,0,0,89,0,65]
  let mut accepted := 0
  for i in [:small.size] do
    for v in [:256] do
      if let .ok b := decode (small.set! i (UInt8.ofNat v)) then
        checkRoundtrip b
        accepted := accepted + 1
  -- Every 0-, 1- and 2-byte input. Mixed data through and beyond a block.
  checkRoundtrip ByteArray.empty
  for x in [:256] do
    checkRoundtrip (pack [UInt8.ofNat x])
    for y in [:256] do checkRoundtrip (pack [UInt8.ofNat x, UInt8.ofNat y])
  let mut r : UInt32 := 0x37591a11
  let mut b := ByteArray.empty
  for i in [:262145] do
    r := r * 1664525 + 1013904223
    let x := if i % 151 < 87 then (r >>> 24).toUInt8 else UInt8.ofNat (i%7)
    b := b.push x
    if i < 250 ∨ i%8192 = 0 ∨ i%65535 ≥ 65532 then checkRoundtrip b
  checkRoundtrip b
  IO.println s!"ok  {badCases.length} named rejections, {probe.size} truncated prefixes, {small.size*256} substitutions ({accepted} valid)"
  IO.println "ok  65,793 short inputs, 16,383 commands in one block, mixed prefixes to 262,145 bytes"

end Tests

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => Tests.stress
  | ["encode", src, dst] => IO.FS.writeBinFile dst (encode (← IO.FS.readBinFile src))
  | ["decode", src, dst] =>
    match decode (← IO.FS.readBinFile src) with
    | .error e => IO.eprintln s!"invalid AS64 frame ({repr e})"; return 1
    | .ok b => IO.FS.writeBinFile dst b
  | ["verify", src] => Tests.checkRoundtrip (← IO.FS.readBinFile src)
  | _ =>
    IO.eprintln "usage: check [verify FILE | encode INPUT OUTPUT | decode INPUT OUTPUT]"
    return 2
  return 0
