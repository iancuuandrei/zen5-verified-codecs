import ZenPack.Proof

/-!
# Audit

Run `lake env lean ZenPack/Audit.lean`. Expected: only `propext`, `Classical.choice`, `Quot.sound`;
in particular no `sorryAx` and no `Lean.ofReduceBool` (nothing is trusted to compiled code).
-/

open ZenPack

-- 1. The headline theorem: no hypotheses at all.
#check (decode_encode_roundtrip : ∀ input : ByteArray, decode (encode input) = .ok input)
#print axioms decode_encode_roundtrip

-- 2. Raw and rANS chunks round-trip at any file offset; rANS for *any* usable frequency table.
#check @readLeaf_of_at
#print axioms readLeaf_of_at
#check (@ransDecode_encode : ∀ {fs d : ByteArray}, Usable fs d →
  ransDecode (ransEncodeWith fs d) d.size = .ok d)
#print axioms ransDecode_encode

-- 3. LZ blocks round-trip for *any* valid parse (`Parses` allows `dist < len`), and the reference
-- parser always produces a valid parse, so the LZ path is live for every block of ≥ 64 bytes.
#check (@decodeLz_encode : ∀ {b : ByteArray} {qs : Array Seq} {p : Nat}, Parses b qs p →
  b.size ≤ blockMax → decodeLz (lzPayload b qs) b.size = .ok b)
#print axioms decodeLz_encode
#check (@parse_spec : ∀ {b : ByteArray}, tailMin ≤ b.size → ∃ p, Parses b (parse b) p)
#print axioms parse_spec

/-! ## The compressed paths are not vacuous

Concrete facts evaluated by the Lean kernel (`decide +kernel` adds no axioms). The golden vectors
(`lake exe zpk_vectors`) additionally record which modes the compiled encoder picks on real data. -/

/-- An overlapping copy: distance 3, length 10. -/
example : copyMatch [1, 2, 3].toByteArray 3 10 =
    [1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1].toByteArray := by decide +kernel

/-- 150 bytes of period 3. -/
def tiny : ByteArray := ((List.range 150).map fun i => UInt8.ofNat (i % 3)).toByteArray

/-- The reference parser emits an *overlapping* match for it: 3 literals, then 83 bytes copied from
3 bytes back. -/
example : (parse tiny).toList.map (fun q => (q.lit, q.len, q.dist)) = [(3, 83, 3)] := by
  decide +kernel

/-- The encoder really selects an LZ block (mode byte 1) here: 150 bytes become 111 with headers. -/
example : (encodeBlock tiny).size = 111 ∧ byteAt (encodeBlock tiny) 0 = 1 := by decide +kernel

/-- `Usable` is satisfiable, so the rANS theorem is not vacuous either. -/
example : Usable (tabulate (fun s => if s = 0 then 230 else if s = 1 then 26 else 0) 256)
    [0, 0, 1, 0, 0, 0, 1, 0].toByteArray := by decide +kernel
