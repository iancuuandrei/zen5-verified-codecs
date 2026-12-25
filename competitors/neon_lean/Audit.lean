import NeonZ5

/-!
# NeonZ5 Formal Verification Audit

Verifies exact theorem signatures and prints every axiom dependency.
Expected axioms ONLY from Lean 4 core: `[propext, Classical.choice, Quot.sound]`.
Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.
-/

-- Exact signature verification of required theorems:
example : ∀ (input : ByteArray), NeonZ5.decode (NeonZ5.encode input) = .ok input :=
  NeonZ5.decode_encode_roundtrip

example : ∀ (input : ByteArray), NeonZ5.decode (NeonZ5.encodeForceLZ input) = .ok input :=
  NeonZ5.decode_encodeForceLZ_roundtrip

example : ∀ (blk : ByteArray), 1 ≤ blk.size → blk.size ≤ NeonZ5.maxBlockSize →
    ∀ (pre suf : ByteArray),
      NeonZ5.decodeBlock (pre ++ NeonZ5.encodeBlockLZ blk ++ suf) pre.size =
        .ok (blk, pre.size + (NeonZ5.encodeBlockLZ blk).size) :=
  NeonZ5.decodeBlock_encodeBlockLZ

#print axioms NeonZ5.decode_encode_roundtrip
#print axioms NeonZ5.decode_encodeForceLZ_roundtrip
#print axioms NeonZ5.decodeBlock_encodeBlockLZ
#print axioms NeonZ5.compressed_lz_overlapping_rle_roundtrip
#print axioms NeonZ5.copyMatchLoop_periodic
#print axioms NeonZ5.decodeRansPayload_encodeRansPayload
