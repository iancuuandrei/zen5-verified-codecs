import ZenPack.Util

/-!
`lake exe zpk_vectors [OUTDIR]`: deterministic golden vectors for other ZPK1 implementations.

Writes `golden_vectors.json` and `golden/*.{bin,zpk}`. Every verdict in the JSON is computed by the
verified `decode`. Exits non-zero if any positive vector fails to round-trip, any malformed vector is
accepted, or a compressed mode ends up unused.
-/

open ZenPack

/-! ## Deterministic data -/

/-- SplitMix64. -/
structure Rng where
  s : UInt64

abbrev Gen := StateM Rng

def next64 : Gen UInt64 := modifyGet fun ⟨s⟩ =>
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

def below (n : Nat) : Gen Nat := return (← next64).toNat % n

def gen (seed : Nat) (g : Gen α) : α := (g.run ⟨UInt64.ofNat seed⟩).1

def randomInto (out : ByteArray) (n : Nat) (alphabet : Nat := 256) : Gen ByteArray := do
  let mut out := out
  for _ in [0:n] do out := out.push (UInt8.ofNat (← below alphabet))
  return out

def random (n : Nat) (alphabet : Nat := 256) : Gen ByteArray := randomInto .empty n alphabet

/-- Random filler between runs of period `d`: LZ is the only mode that compresses this. -/
def periodic (d runs : Nat) : Gen ByteArray := do
  let mut out ← random 100
  for i in [0:runs] do
    out ← randomInto out (d + i % 5)
    out := copyMatch out d (40 + 37 * i % 700)
    out ← randomInto out 20
  randomInto out 80

/-- Matches of every length in `4..300`, from a random dictionary at a fixed far distance. -/
def matchLengths : Gen ByteArray := do
  let mut out ← random 1000
  for n in [4:301] do
    out := copyMatch out 900 n
    out ← randomInto out 3
  randomInto out 100

/-- Literal runs of every length in `0..300` between 12-byte matches. -/
def literalLengths : Gen ByteArray := do
  let mut out ← random 1000
  for n in [0:301] do
    out ← randomInto out n
    out := copyMatch out (700 + n) 12
  randomInto out 100

/-- Repeats at every distance `1..80`: straddles the 64-byte vector width. -/
def shortDistances : Gen ByteArray := do
  let mut out ← random 100
  for d in [1:81] do
    out ← randomInto out (d + 1)
    out := copyMatch out d 200
  randomInto out 100

/-- Long enough a repeat that LZ pays off although everything before it is incompressible. -/
def farRepeat (dist : Nat) : Gen ByteArray := do
  let out ← random dist
  randomInto (copyMatch out dist 5000) 100

def words : Array String := #["the", "of", "decoder", "stream", "and", "literal", "match", "block",
  "a", "in", "vector", "lane", "is", "proof", "byte", "every", "state", "offset", "with", "token",
  "for", "table", "copy", "that", "kernel", "size", "at", "output", "frequency", "symbol", "Lean",
  "register", "overlap", "to", "sequence", "header", "it", "cursor", "refill", "exactly"]

def prose (n : Nat) : Gen String := do
  let mut s := ""
  let mut col := 0
  while s.utf8ByteSize < n do
    -- min of two draws: a Zipf-like skew
    let w := words[min (← below words.size) (← below words.size)]!
    s := s ++ w
    col := col + w.length + 1
    if (← below 9) = 0 then s := s ++ (if (← below 3) = 0 then "." else ",")
    if 80 < col then s := s ++ "\n"; col := 0 else s := s ++ " "
  return s

def code (n : Nat) : Gen String := do
  let mut s := "// generated\n#include <stdint.h>\n\n"
  while s.utf8ByteSize < n do
    let f := words[← below words.size]!
    let v := words[← below words.size]!
    let k ← below 1000
    s := s ++ s!"static inline uint32_t {f}_{v}_{k}(const uint8_t *src, size_t n) \{\n"
    for _ in [0:1 + (← below 5)] do
      s := s ++ s!"    uint32_t {words[← below words.size]!} = src[{← below 64}] + {← below 256};\n"
    s := s ++ s!"    if (n > {← below 4096}) return {v};\n    return {f}({v}, n);\n}\n\n"
  return s

def json (n : Nat) : Gen String := do
  let mut s := "["
  let mut i := 0
  while s.utf8ByteSize < n do
    s := s ++ s!"\{\"id\": {i}, \"name\": \"{words[← below words.size]!}\", \"value\": {← below 100000}, " ++
      s!"\"tags\": [\"{words[← below 8]!}\", \"{words[← below 8]!}\"], \"ok\": {decide ((← below 2) = 0)}},\n"
    i := i + 1
  return s ++ "null]\n"

/-- 16-byte little-endian records: counter, small field, noise, constant. -/
def records (n : Nat) : Gen ByteArray := do
  let mut out := ByteArray.empty
  for i in [0:n] do
    out := out ++ le 4 i ++ le 4 (← below 50) ++ le 4 (← below 65536) ++ le 4 0xDEAD
  return out

/-- Geometric byte distribution without repeats worth an LZ match. -/
def skewed (n : Nat) : Gen ByteArray := do
  let mut out := ByteArray.empty
  for _ in [0:n] do
    let r ← next64
    let mut k := 0
    while k < 40 && ((r >>> UInt64.ofNat k) &&& 1) = 1 do k := k + 1
    out := out.push (UInt8.ofNat (k * 4 + (← below 4)))
  return out

/-! ## Files -/

/-- A file with one block whose LZ payload is given explicitly. -/
def lzFile (raw : Nat) (payload : ByteArray) : ByteArray :=
  fileHeader raw 1 ++ chunk modeLz raw payload

/-- Random sequences no greedy encoder would choose: every nibble/extra combination, `len = 0`,
empty sequences, distances biased to 1..80. Returns the block and its parse. -/
def randomParse (count : Nat) : Gen (ByteArray × Array Seq) := do
  let mut out ← random 1
  let mut qs : Array Seq := #[⟨1, 0, 1⟩]
  for _ in [0:count] do
    let lit ← match ← below 8 with
      | 0 => below 271 | 1 => pure 15 | 2 => pure 14 | 3 => pure 0 | _ => below 12
    let len ← match ← below 8 with
      | 0 => pure 0 | 1 => pure 18 | 2 => pure 17 | 3 => (4 + ·) <$> below 270
      | _ => (4 + ·) <$> below 30
    out ← randomInto out lit 64
    let dist ← match ← below 4 with
      | 0 => below (min 65536 out.size) | 1 => below (min 4 out.size) | _ => below (min 80 out.size)
    let dist := dist + 1
    out := copyMatch out dist len
    qs := qs.push ⟨lit, len, dist⟩
  return (← randomInto out (64 + (← below 100)), qs)

structure Vec where
  name : String
  about : String
  raw : ByteArray
  zpk : ByteArray

def enc (name about : String) (raw : ByteArray) : Vec := ⟨name, about, raw, encode raw⟩

def synth (name : String) (seed count : Nat) : Vec :=
  let (b, qs) := gen seed (randomParse count)
  ⟨name, s!"{count + 1} random sequences serialised directly, not produced by the encoder", b,
    lzFile b.size (lzPayload b qs)⟩

def constant (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

def positives : List Vec := [
  enc "empty" "zero-length input, header only" .empty,
  enc "one_byte" "single byte" [0x41].toByteArray,
  enc "three_bytes" "three bytes" "abc".toUTF8,
  enc "zeros_63" "below the 64-byte LZ minimum" (constant 63 0),
  enc "zeros_64" "exactly the 64-byte tail" (constant 64 0),
  enc "period3_150" "smallest LZ block, one overlapping match (len 83, dist 3)"
    ((List.range 150).map fun i => UInt8.ofNat (i % 3)).toByteArray,
  enc "all_bytes" "0..255 repeated 20 times" ((List.range 5120).map UInt8.ofNat).toByteArray,
  enc "rle_offset1" "runs at distance 1 between random bytes" (gen 1 (periodic 1 200)),
  enc "rle_offset3" "runs at distance 3 between random bytes" (gen 3 (periodic 3 200)),
  enc "rle_offset16" "runs at distance 16 between random bytes" (gen 16 (periodic 16 200)),
  enc "short_distances" "runs at every distance 1..80" (gen 80 shortDistances),
  enc "match_lengths" "matches of every length 4..300" (gen 4 matchLengths),
  enc "literal_lengths" "literal runs of every length 0..300" (gen 5 literalLengths),
  enc "distance_65535" "repeat at distance 65535" (gen 6 (farRepeat 65535)),
  enc "distance_65536" "repeat at the maximum distance 65536" (gen 7 (farRepeat 65536)),
  enc "distance_65537" "repeat just out of reach" (gen 8 (farRepeat 65537)),
  enc "random_100" "incompressible" (gen 9 (random 100)),
  enc "random_65536" "incompressible" (gen 10 (random 65536)),
  enc "zeros_1000000" "constant data, four blocks" (constant 1000000 0),
  enc "two_symbols" "random bits stored as bytes" (gen 11 (random 50000 2)),
  enc "skewed" "geometric distribution: rANS without LZ" (gen 12 (skewed 100000)),
  enc "random_262143" "one byte less than a block" (gen 13 (random 262143)),
  enc "random_262144" "exactly one block" (gen 14 (random 262144)),
  enc "random_262145" "one byte more than a block" (gen 15 (random 262145)),
  enc "prose_600000" "word soup, three blocks" (gen 16 (prose 600000)).toUTF8,
  enc "prose_524288" "word soup, exactly two blocks"
    ((gen 17 (prose 524288)).toUTF8.extract 0 524288),
  enc "code_300000" "C-like source, two blocks" (gen 18 (code 300000)).toUTF8,
  enc "json_200000" "JSON records" (gen 19 (json 200000)).toUTF8,
  enc "records_160000" "16-byte binary records" (gen 20 (records 10000)),
  synth "synth_small" 21 40,
  synth "synth_medium" 22 1000,
  synth "synth_large" 23 4500]

/-! ## Malformed files -/

def set (a : ByteArray) (i : Nat) (b : UInt8) : ByteArray := a.set! i b

def lit (n : Nat) : ByteArray := chunk modeRaw n (constant n 7)

def raw (bs : List UInt8) : ByteArray := chunk modeRaw bs.length bs.toByteArray

/-- Hand-made LZ block from raw streams. -/
def lz (size : Nat) (toks offs exts : List UInt8) (lits : Nat) : ByteArray :=
  lzFile size (raw toks ++ raw offs ++ raw exts ++ lit lits)

def malformed : List (String × String × ByteArray) :=
  let rle := encode ((List.range 150).map fun i => UInt8.ofNat (i % 3)).toByteArray
  let sk := encode (gen 12 (skewed 1000))
  -- offset of the low state byte of lane 0: after two headers, the bitmap and the frequencies
  let stateAt := match readFreqs (sk.extract 28 sk.size) 256 0 32 .empty with
    | .ok (_, p) => 28 + p
    | .error _ => 0
  let rnd := encode (gen 9 (random 100))
  [("bad_empty_file", "no header", .empty),
   ("bad_magic", "first byte changed", set rle 0 0x5B),
   ("bad_version", "version 2", set rle 4 2),
   ("bad_reserved", "reserved byte non-zero", set rle 6 1),
   ("bad_short_header", "19 bytes", rle.extract 0 19),
   ("bad_truncated", "last byte missing", rle.extract 0 (rle.size - 1)),
   ("bad_trailing_byte", "one extra byte", rle.push 0),
   ("bad_orig_size", "orig_size off by one", set rle 8 151),
   ("bad_block_count", "block_count off by one", set rle 16 2),
   ("bad_block_mode", "mode 3", set rle 20 3),
   ("bad_raw_size_mismatch", "raw block: raw_size differs from payload_size", set rnd 24 101),
   ("bad_raw_size_limit", "raw_size = 262145",
     fileHeader 262145 1 ++ chunk modeRaw 262145 (constant 262145 0)),
   ("bad_nested_lz", "leaf chunk with LZ mode", set rle 28 1),
   ("bad_rans_model", "frequencies do not sum to 256", set sk 60 (byteAt sk 60 + 1)),
   ("bad_rans_state", "initial state of lane 0 changed, so it does not return to 256",
     set sk stateAt (byteAt sk stateAt ^^^ 1)),
   ("bad_rans_last_byte", "refill byte flipped", set sk (sk.size - 1) (byteAt sk (sk.size - 1) ^^^ 1)),
   ("ok_control", "well-formed control: 1 literal, 20 bytes at distance 1, 64 tail literals",
     lz 85 [0x1F] [0, 0] [2] 65),
   ("bad_distance_first", "distance 2 with one byte of history", lz 85 [0x1F] [1, 0] [2] 65),
   ("bad_distance_no_match", "distance is checked even when the match length is 0",
     lz 65 [0x10] [1, 0] [] 65),
   ("bad_distance_no_history", "empty sequence at position 0", lz 64 [0x00] [0, 0] [] 64),
   ("bad_tail", "only 63 tail literals", lz 84 [0x1F] [0, 0] [2] 64),
   ("bad_extras_missing", "extras byte missing", lz 85 [0x1F] [0, 0] [] 65),
   ("bad_extras_left", "unused extras byte", lz 85 [0x1F] [0, 0] [2, 0] 65),
   ("bad_offsets_short", "offset stream one byte short", lz 85 [0x1F] [0] [2] 65),
   ("bad_offsets_long", "offset stream one entry long", lz 85 [0x1F] [0, 0, 0, 0] [2] 65),
   ("bad_literals_short", "literal run longer than the stream", lz 85 [0xF1] [0, 0] [255] 100),
   ("bad_lz_size", "raw_size does not match the sequences", lz 86 [0x1F] [0, 0] [2] 65),
   ("bad_lz_trailing", "bytes after the fourth leaf",
     lzFile 85 (raw [0x1F] ++ raw [0, 0] ++ raw [2] ++ lit 65 ++ [0].toByteArray))]

/-! ## Output -/

def quote (s : String) : String := "\"" ++ s ++ "\""

def obj (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) => s!"{quote k}: {v}") ++ "}"

def arr (indent : String) (xs : List String) : String :=
  if xs.isEmpty then "[]" else
    "[\n" ++ ",\n".intercalate (xs.map (indent ++ "  " ++ ·)) ++ "\n" ++ indent ++ "]"

def verdict : Res ByteArray → List (String × String)
  | .ok b => [("result", quote "ok"), ("raw_size", s!"{b.size}"), ("raw_fnv1a64", quote (fnvHex b))]
  | .error e => [("result", quote "error"),
      ("reason", quote ((toString (repr e)).replace "ZenPack.DecodeError." ""))]

def main (args : List String) : IO UInt32 := do
  let root : System.FilePath := args.headD "."
  let dir := root / "golden"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let mut failures := 0
  let mut modes : List String := []
  let mut leafModes : List String := []
  let mut rows : List String := []
  let mut rawTotal := 0
  let mut zpkTotal := 0
  for v in positives do
    let good := match decode v.zpk with | .ok b => b == v.raw | .error _ => false
    if !good then
      IO.eprintln s!"FAIL {v.name}: decode does not reproduce the input"
      failures := failures + 1
    IO.FS.writeBinFile (dir / s!"{v.name}.bin") v.raw
    IO.FS.writeBinFile (dir / s!"{v.name}.zpk") v.zpk
    let blocks := inspect v.zpk
    modes := modes ++ blocks.map (·.1)
    leafModes := leafModes ++ blocks.flatMap (·.2.2.2)
    rawTotal := rawTotal + v.raw.size
    zpkTotal := zpkTotal + v.zpk.size
    let small := if v.raw.size ≤ 256 then
      [("raw_hex", quote (toHex v.raw)), ("zpk_hex", quote (toHex v.zpk))] else []
    rows := rows ++ [obj ([("name", quote v.name), ("description", quote v.about),
      ("raw_file", quote s!"golden/{v.name}.bin"), ("zpk_file", quote s!"golden/{v.name}.zpk"),
      ("raw_size", s!"{v.raw.size}"), ("zpk_size", s!"{v.zpk.size}"),
      ("raw_fnv1a64", quote (fnvHex v.raw)), ("zpk_fnv1a64", quote (fnvHex v.zpk)),
      ("blocks", "[" ++ ", ".intercalate (blocks.map fun (m, r, p, ls) =>
        obj ([("mode", quote m), ("raw_size", s!"{r}"), ("payload_size", s!"{p}")] ++
          if ls.isEmpty then [] else
            [("streams", "[" ++ ", ".intercalate (ls.map quote) ++ "]")])) ++ "]")] ++ small)]
    IO.println s!"{if good then "ok  " else "FAIL"} {v.name}: {v.raw.size} -> {v.zpk.size} {blocks.map (·.1) |>.eraseDups}"
  let mut badRows : List String := []
  for (name, about, bytes) in malformed do
    let r := decode bytes
    let accepted := match r with | .ok _ => true | .error _ => false
    if accepted != name.startsWith "ok_" then
      IO.eprintln s!"FAIL {name}: unexpected verdict"
      failures := failures + 1
    IO.FS.writeBinFile (dir / s!"{name}.zpk") bytes
    badRows := badRows ++ [obj ([("name", quote name), ("description", quote about),
      ("zpk_file", quote s!"golden/{name}.zpk"), ("zpk_size", s!"{bytes.size}")] ++ verdict r)]
  -- Single-byte mutations of three small files covering raw, LZ and rANS paths.
  let mut mutRows : List String := []
  let mut accepted := 0
  for (name, data, count) in [("mut_rle", gen 30 (periodic 3 6), 700),
      ("mut_prose", (gen 31 (prose 3000)).toUTF8, 700), ("mut_skewed", gen 32 (skewed 700), 700)] do
    let base := encode data
    IO.FS.writeBinFile (dir / s!"{name}.zpk") base
    let picks := gen 33 <| (List.range count).mapM fun i => do
      -- walk the whole file first, then hit random places
      let r ← below base.size
      return (if i < base.size then i else r, 1 + (← below 255))
    for (i, x) in picks do
      let r := decode (base.set! i (byteAt base i ^^^ UInt8.ofNat x))
      if r matches .ok _ then accepted := accepted + 1
      mutRows := mutRows ++ [obj ([("base", quote s!"golden/{name}.zpk"), ("offset", s!"{i}"),
        ("xor", s!"{x}")] ++ verdict r)]
  for m in ["raw", "lz", "rans"] do
    if !modes.contains m then
      IO.eprintln s!"FAIL no block uses mode {m}"; failures := failures + 1
  for m in ["raw", "rans"] do
    if !leafModes.contains m then
      IO.eprintln s!"FAIL no LZ stream uses mode {m}"; failures := failures + 1
  IO.FS.writeFile (root / "golden_vectors.json") <|
    "{\n  \"format\": \"ZPK1\",\n  \"generator\": \"lake exe zpk_vectors\",\n" ++
    "  \"note\": \"Verdicts come from the formally verified Lean decoder. Only ok/error is normative; reason is informative. Mutations: xor the byte at offset of the base file.\",\n" ++
    s!"  \"vectors\": {arr "  " rows},\n  \"malformed\": {arr "  " badRows},\n" ++
    s!"  \"mutations\": {arr "  " mutRows}\n}\n"
  let count (l : List String) (m : String) := (l.filter (· = m)).length
  IO.println s!"{positives.length} vectors ({rawTotal} -> {zpkTotal} bytes), {malformed.length} malformed, {mutRows.length} mutations ({accepted} still accepted)"
  IO.println s!"blocks: raw {count modes "raw"}, lz {count modes "lz"}, rans {count modes "rans"}; LZ streams: raw {count leafModes "raw"}, rans {count leafModes "rans"}"
  if failures = 0 then IO.println "all vectors verified"; return 0
  else IO.eprintln s!"{failures} failures"; return 1
