import NeonZ5

def main (args : List String) : IO UInt32 := do
  let vecDir : System.FilePath := "D:/tri-model-blitz/01-codec-lean4-avx512/competitors/neon_lean/vectors"
  let ccDir  : System.FilePath := "D:/tri-model-blitz/01-codec-lean4-avx512/arena/island_neon/tmp/crosscheck"
  let names : List String := [
    "02_one_byte", "03_rle_const_block", "04_rle_offset_1_lz",
    "05_rle_offset_3_lz", "06_rle_offset_16_lz", "07_incompressible_random",
    "08_random_force_lz", "09_text_code_json", "10_rans32_skewed_literals",
    "11_short_offset_rle_hi", "12_multi_block_150k"
  ]
  let levels : List Nat := [1, 3, 6]
  let mut passed : Nat := 0
  let mut total  : Nat := 0
  for name in names do
    let orig ← IO.FS.readBinFile (vecDir / s!"{name}.bin")
    for lv in levels do
      total := total + 1
      let zpk ← IO.FS.readBinFile (ccDir / s!"{name}_L{lv}.zpk")
      match NeonZ5.decode zpk with
      | .error e =>
        IO.println s!"[FAIL lean-decode] {name}_L{lv}: {reprStr e}"
        return 1
      | .ok dec =>
        if dec != orig then
          IO.println s!"[FAIL lean-decode] {name}_L{lv}: byte mismatch! ({dec.size} vs {orig.size})"
          return 1
        passed := passed + 1
  IO.println s!"[PASS lean-crosscheck] {passed} / {total} C++-encoded Z5PK streams (L1/L3/L6) decoded BIT-EXACTLY by formally verified Lean 4 NeonZ5.decode!"
  return 0
