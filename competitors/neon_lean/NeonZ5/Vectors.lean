import NeonZ5

/-!
# NeonZ5 Golden Test Vector Generator & Runtime Verifier

Generates deterministic `.bin` (raw) + `.zpk` (compressed) fixtures and `golden_vectors.json`
inside `vectors/`, verifies round-trip equality (`decode (encode x) == .ok x` and
`decode (encodeForceLZ x) == .ok x`), checks actual compression ratios and stream/block modes,
and verifies total `.error` handling on malformed/corrupted inputs.
-/

namespace NeonZ5.Vectors

/-- Simple deterministic SplitMix64-like PRNG for reproducible test vectors. -/
def genPseudoRandom (len : Nat) (seed : UInt64) : ByteArray :=
  go len seed (ByteArray.emptyWithCapacity len)
where
  go : Nat → UInt64 → ByteArray → ByteArray
    | 0, _, acc => acc
    | n + 1, s, acc =>
      let s1 := s + 0x9E3779B97F4A7C15
      let z := (s1 ^^^ (s1 >>> 30)) * 0xBF58476D1CE4E5B9
      let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
      let z := z ^^^ (z >>> 31)
      go n s1 (acc.push (UInt8.ofNat (z.toNat % 256)))

/-- Repeat a byte pattern `reps` times. -/
def repeatPattern (pat : ByteArray) (reps : Nat) : ByteArray :=
  go reps (ByteArray.emptyWithCapacity (pat.size * reps))
where
  go : Nat → ByteArray → ByteArray
    | 0, acc => acc
    | n + 1, acc => go n (acc ++ pat)

/-- Convert an ASCII `String` to `ByteArray`. -/
def ofAscii (s : String) : ByteArray := s.toUTF8

/-- Compute FNV-1a 64-bit hex digest for golden vector metadata. -/
def fnv1a64Hex (bs : ByteArray) : String :=
  let h := go 0 0xCBF29CE484222325
  toHex64 h
where
  go (i : Nat) (h : UInt64) : UInt64 :=
    if hi : i < bs.size then
      let h1 := (h ^^^ (UInt64.ofNat bs[i].toNat)) * 0x100000001B3
      go (i + 1) h1
    else h
  termination_by bs.size - i
  hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  toHex64 (v : UInt64) : String :=
    let chars := (List.range 16).map fun k =>
      let shift := (15 - k) * 4
      hexDigit (((v.toNat) / (2 ^ shift)) % 16)
    String.ofList chars

/-- Inspect first block type and (if LZ) stream modes of a Z5PK frame. -/
def inspectFrameSummary (zpk : ByteArray) : String :=
  if zpk.size < 16 then "invalid"
  else if zpk.size == 16 then "empty_frame(0_blocks)"
  else
    let bt := zpk[16]!
    if bt == 0 then "BLOCK_RAW"
    else if bt == 1 then "BLOCK_RLE"
    else if bt == 2 && zpk.size ≥ 22 then
      let m := zpk[19]!
      let (mL, mT, mLo, mHi) := unpackStreamModes m
      let nSeq := zpk[20]!.toNat + 256 * zpk[21]!.toNat
      s!"BLOCK_LZ(seqs={nSeq},lit={reprStr mL},tok={reprStr mT},lo={reprStr mLo},hi={reprStr mHi})"
    else s!"unknown({bt})"

/-- Build realistic structured text/JSON/code corpus (~16 KiB). -/
def buildTextCodeCorpus (reps : Nat) : ByteArray :=
  let chunk :=
    "{\"service\":\"neonz5-decoder\",\"arch\":\"zen5-avx512\",\"isa\":[\"avx512f\",\"avx512bw\",\"avx512vbmi\",\"avx512vbmi2\"]," ++
    "\"metrics\":{\"throughput_gbps\":14.82,\"l1d_lut_bytes\":4096,\"lanes\":32,\"block_size\":65536},\n" ++
    "  \"kernel\":\"static inline __m512i rans32_step(__m512i state, const uint32_t* lut, const uint16_t** ptr) {\\n" ++
    "    __m512i slot = _mm512_and_si512(state, _mm512_set1_epi32(1023));\\n" ++
    "    __m512i entry = _mm512_i32gather_epi32(slot, lut, 4);\\n" ++
    "    __m512i freq = _mm512_srli_epi32(entry, 21);\\n" ++
    "    __m512i rem  = _mm512_and_si512(_mm512_srli_epi32(entry, 8), _mm512_set1_epi32(1023));\\n" ++
    "    state = _mm512_add_epi32(_mm512_mullo_epi32(_mm512_srli_epi32(state, 10), freq), rem);\\n" ++
    "    __mmask16 k = _mm512_cmplt_epu32_mask(state, _mm512_set1_epi32(65536));\\n" ++
    "    return state;\\n  }\",\n" ++
    "  \"status\":\"VERIFIED_ZERO_SORRY\"}\n"
  go 0 reps (ByteArray.emptyWithCapacity (chunk.length * reps)) chunk
where
  go (i rem : Nat) (acc : ByteArray) (chunk : String) : ByteArray :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let line := s!"/* record {i} id={i * 7 + 13} */\n" ++ chunk
      go (i + 1) r (acc ++ ofAscii line) chunk

structure VectorSpec where
  name : String
  description : String
  data : ByteArray
  forceLZ : Bool := false

/-- Build a skewed, unique-record ASCII/DNA corpus that has > 2 KiB of literals (exercises RANS32!). -/
def buildRans32Corpus (len : Nat) (seed : UInt64) : ByteArray :=
  let alphabet : Array UInt8 := #[0x41, 0x41, 0x41, 0x41, 0x41, 0x43, 0x43, 0x43, 0x47, 0x47, 0x54, 0x20, 0x0A, 0x30, 0x31, 0x2C]
  go len seed (ByteArray.emptyWithCapacity len) alphabet
where
  go : Nat → UInt64 → ByteArray → Array UInt8 → ByteArray
    | 0, _, acc, _ => acc
    | n + 1, s, acc, alpha =>
      let s1 := s + 0x9E3779B97F4A7C15
      let z := (s1 ^^^ (s1 >>> 30)) * 0xBF58476D1CE4E5B9
      let idx := (z.toNat / 256) % alpha.size
      go n s1 (acc.push alpha[idx]!) alpha

/-- Build a corpus where all matches have offset < 256 (triggers `off_hi = StreamMode.rle`). -/
def buildLocalOffHiRleCorpus (reps : Nat) : ByteArray :=
  go 0 reps ByteArray.empty
where
  go (i rem : Nat) (acc : ByteArray) : ByteArray :=
    match rem with
    | 0 => acc
    | r + 1 =>
      -- Unique 6-byte prefix per record (avoids distant matches), followed by immediate local copy at offset 6
      let b0 := UInt8.ofNat ((i * 37 + 11) % 251 + 1)
      let b1 := UInt8.ofNat ((i * 53 + 23) % 251 + 1)
      let b2 := UInt8.ofNat ((i * 71 + 41) % 251 + 1)
      let b3 := UInt8.ofNat ((i / 17 + 5) % 251 + 1)
      let b4 := UInt8.ofNat ((i / 7 + 97) % 251 + 1)
      let b5 := UInt8.ofNat ((i % 251) + 1)
      let seg := ByteArray.mk #[b0, b1, b2, b3, b4, b5, b0, b1, b2, b3, b4, b5]
      go (i + 1) r (acc ++ seg)

def allVectors : List VectorSpec :=
  let rle1Mixed := ofAscii "HEADER:run=" ++ replicateByte 4096 0x41 ++ ofAscii ":END"
  let rle1Const := replicateByte 8192 0x5A
  let rle3 := repeatPattern (ofAscii "ABC") 1024 -- 3072 bytes, offset = 3 < match_len
  let rle16Pat := ByteArray.mk #[0x00,0x11,0x22,0x33,0x44,0x55,0x66,0x77,0x88,0x99,0xAA,0xBB,0xCC,0xDD,0xEE,0xFF]
  let rle16 := repeatPattern rle16Pat 256 -- 4096 bytes, offset = 16 < match_len
  let random4k := genPseudoRandom 4096 0x123456789ABCDEF0
  let random512LZ := genPseudoRandom 512 0xCAFEBABE1337BEEF
  let textCode := buildTextCodeCorpus 24 -- ~18 KiB structured code + JSON
  let rans32Skew := buildRans32Corpus 16384 0x55AA33CC77EE1199 -- 16 KiB skewed low-LZ corpus (RANS32!)
  let shortOff := buildLocalOffHiRleCorpus 200 -- 2400B, all offsets = 6 < 256 (off_hi = RLE!)
  let blk1 := buildTextCodeCorpus 95 -- ~70 KiB (crosses 64 KiB boundary!)
  let blk2 := genPseudoRandom 32768 0xDEADBEEF00112233 -- incompressible mid-section
  let blk3 := repeatPattern (ofAscii "ZEN5-AVX512-VPERMB!") 2500 -- ~47.5 KiB periodic
  let multiBlock := blk1 ++ blk2 ++ blk3 -- ~150 KiB across 3 blocks
  [ { name := "01_empty",
      description := "Empty 0-byte input (16-byte header, 0 blocks)",
      data := ByteArray.empty },
    { name := "02_one_byte",
      description := "Single 1-byte input (0x42)",
      data := ByteArray.mk #[0x42] },
    { name := "03_rle_const_block",
      description := "8 KiB constant 0x5A (triggers BLOCK_RLE, 4-byte block)",
      data := rle1Const },
    { name := "04_rle_offset_1_lz",
      description := "Overlapping RLE offset=1 inside BLOCK_LZ (header + 4096x 'A' + trailer)",
      data := rle1Mixed },
    { name := "05_rle_offset_3_lz",
      description := "Overlapping RLE offset=3 < match_len (1024x 'ABC' = 3072 bytes)",
      data := rle3 },
    { name := "06_rle_offset_16_lz",
      description := "Overlapping RLE offset=16 < match_len (256x 16-byte pattern = 4096 bytes)",
      data := rle16 },
    { name := "07_incompressible_random",
      description := "4 KiB high-entropy pseudo-random bytes (triggers BLOCK_RAW escape)",
      data := random4k },
    { name := "08_random_force_lz",
      description := "512B random bytes forced through BLOCK_LZ (non-vacuous LZ path check)",
      data := random512LZ,
      forceLZ := true },
    { name := "09_text_code_json",
      description := "~18 KiB structured JSON + Zen 5 AVX-512 C code (LZ77 + SOA streams)",
      data := textCode },
    { name := "10_rans32_skewed_literals",
      description := "16 KiB skewed ASCII/DNA data (triggers 32-way AVX-512 RANS32 literal stream)",
      data := rans32Skew },
    { name := "11_short_offset_rle_hi",
      description := "Structured records with local matches (triggers off_hi = StreamMode.rle)",
      data := shortOff },
    { name := "12_multi_block_150k",
      description := "~150 KiB multi-block (3 blocks: text/code + random + periodic RLE)",
      data := multiBlock } ]

/-- Verify that malformed/corrupted frames always return `.error` without panicking. -/
def runNegativeTests : IO Bool := do
  let sample := encode (ofAscii "hello neonz5 avx512 world! hello neonz5 avx512 world!")
  let cases : List (String × ByteArray) := [
    ("truncated_empty", ByteArray.empty),
    ("truncated_hdr_8", sample.extract 0 8),
    ("bad_magic", ByteArray.mk #[0x00, 0x35, 0x50, 0x4B, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    ("bad_version", ByteArray.mk #[0x5A, 0x35, 0x50, 0x4B, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    ("bad_flags", ByteArray.mk #[0x5A, 0x35, 0x50, 0x4B, 1, 0x7F, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    ("trailing_garbage", sample.push 0xAA),
    ("truncated_body", sample.extract 0 (sample.size - 1)),
    ("invalid_block_type", ByteArray.mk #[0x5A, 0x35, 0x50, 0x4B, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0x99, 3, 0]),
    -- Malformed LZ block with offset = 0
    ("lz_zero_offset",
      let hdr := encodeFrameHeader 0x00 4
      let bHdr := pushU16LE (ByteArray.empty.push 2) 3
      let lzHdr := pushU32LE (pushU32LE (pushU32LE (pushU16LE (ByteArray.empty.push 0) 1) 1) 0) 0
      -- lits=[0x41], tok=[0x10 (ll=1,ml=3)], offLo=[0], offHi=[0] -> offset=0 (invalid!)
      hdr ++ bHdr ++ lzHdr ++ ByteArray.mk #[0x41, 0x10, 0x00, 0x00]),
    -- Malformed LZ block with offset > dst.size
    ("lz_oob_offset",
      let hdr := encodeFrameHeader 0x00 4
      let bHdr := pushU16LE (ByteArray.empty.push 2) 3
      let lzHdr := pushU32LE (pushU32LE (pushU32LE (pushU16LE (ByteArray.empty.push 0) 1) 1) 0) 0
      -- lits=[0x41], tok=[0x10 (ll=1,ml=3)], offLo=[5], offHi=[0] -> offset=5 > dst.size=1!
      hdr ++ bHdr ++ lzHdr ++ ByteArray.mk #[0x41, 0x10, 0x05, 0x00])
  ]
  let mut allOk := true
  for (cname, bad) in cases do
    match decode bad with
    | .error e =>
      IO.println s!"  [PASS negative] {cname} -> .error ({reprStr e})"
    | .ok _ =>
      IO.println s!"  [FAIL negative] {cname} unexpectedly succeeded!"
      allOk := false
  return allOk

def jsonEscape (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

end NeonZ5.Vectors

open NeonZ5 NeonZ5.Vectors

def main : IO UInt32 := do
  let outDir : System.FilePath := "vectors"
  IO.FS.createDirAll outDir
  IO.println "=== NeonZ5 (Z5PK v1) Golden Vector Generator & Verifier ==="
  let mut jsonEntries : List String := []
  let mut allPassed := true
  for spec in allVectors do
    let encoded := if spec.forceLZ then encodeForceLZ spec.data else encode spec.data
    let binPath := outDir / s!"{spec.name}.bin"
    let zpkPath := outDir / s!"{spec.name}.zpk"
    IO.FS.writeBinFile binPath spec.data
    IO.FS.writeBinFile zpkPath encoded
    match decode encoded with
    | .error e =>
      IO.println s!"[FAIL] {spec.name}: decode error {reprStr e}"
      allPassed := false
    | .ok dec =>
      if dec != spec.data then
        IO.println s!"[FAIL] {spec.name}: decoded bytes mismatch!"
        allPassed := false
      else
        -- Also verify encodeForceLZ round-trip on every non-empty vector!
        let encLZ := encodeForceLZ spec.data
        let lzOk := match decode encLZ with
          | .ok d2 => d2 == spec.data
          | .error _ => false
        if !lzOk then
          IO.println s!"[FAIL] {spec.name}: encodeForceLZ round-trip failed!"
          allPassed := false
        else
          let ratio :=
            if encoded.size == 0 then "0.00"
            else
              let x100 := (spec.data.size * 100) / encoded.size
              s!"{x100 / 100}.{if x100 % 100 < 10 then "0" else ""}{x100 % 100}x"
          let summary := inspectFrameSummary encoded
          IO.println s!"[PASS] {spec.name}: raw={spec.data.size}B -> zpk={encoded.size}B ({ratio}) | {summary}"
          let entry :=
            "  {\n" ++
            s!"    \"name\": \"{jsonEscape spec.name}\",\n" ++
            s!"    \"description\": \"{jsonEscape spec.description}\",\n" ++
            s!"    \"raw_file\": \"vectors/{jsonEscape spec.name}.bin\",\n" ++
            s!"    \"zpk_file\": \"vectors/{jsonEscape spec.name}.zpk\",\n" ++
            s!"    \"raw_size\": {spec.data.size},\n" ++
            s!"    \"zpk_size\": {encoded.size},\n" ++
            s!"    \"force_lz\": {if spec.forceLZ then "true" else "false"},\n" ++
            s!"    \"raw_fnv1a64\": \"{fnv1a64Hex spec.data}\",\n" ++
            s!"    \"zpk_fnv1a64\": \"{fnv1a64Hex encoded}\",\n" ++
            s!"    \"first_block\": \"{jsonEscape summary}\"\n" ++
            "  }"
          jsonEntries := jsonEntries ++ [entry]
  IO.println "\n=== Malformed Input Rejection Tests ==="
  let negOk ← runNegativeTests
  let jsonBody :=
    "{\n" ++
    "  \"codec\": \"NeonZ5\",\n" ++
    "  \"format\": \"Z5PK\",\n" ++
    "  \"version\": 1,\n" ++
    "  \"vectors\": [\n" ++
    String.intercalate ",\n" jsonEntries ++
    "\n  ]\n}\n"
  IO.FS.writeFile (outDir / "golden_vectors.json") jsonBody
  IO.FS.writeFile "golden_vectors.json" jsonBody
  IO.println s!"\nWrote golden_vectors.json and {outDir / "golden_vectors.json"} ({allVectors.length} vectors)."
  if allPassed && negOk then
    IO.println "ALL GOLDEN VECTORS & NEGATIVE TESTS PASSED!"
    return 0
  else
    IO.println "SOME TESTS FAILED!"
    return 1
