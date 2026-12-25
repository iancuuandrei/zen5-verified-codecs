import Astra.Block

/-! AS64 frame. Block-local resets, mandatory end marker, exact EOF. -/
namespace Astra

def magic : ByteArray := pack [0x41, 0x53, 0x36, 0x34]
def header (n p : Nat) : ByteArray := pack (word n ++ word p)
def packet (b : ByteArray) : ByteArray :=
  let z := encodeBlock b
  header b.size z.size ++ z

def write (src : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc ++ header 0 0
  | fuel+1, i, acc =>
    if i < src.size then
      let j := min (i + 65535) src.size
      write src fuel j (acc ++ packet (src.extract i j))
    else acc ++ header 0 0

def encode (input : ByteArray) : ByteArray := write input input.size 0 magic

def peek (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  match items (b.extract i (i+4)) with
  | [a, b, c, d] => some (join a b, join c d)
  | _ => none

/-- Fuel is bounded by the physical input size. Each step consumes at least
    four bytes. A match never reads output from a previous block. -/
def read (src : ByteArray) : Nat → Nat → ByteArray → Except DecodeError ByteArray
  | 0, _, _ => .error .truncated
  | k+1, i, dst =>
    match peek src i with
    | none => .error .truncated
    | some (n, p) =>
      if n = 0 then
        if p ≠ 0 then .error .badSize
        else if i+4 = src.size then .ok dst else .error .trailing
      else if i+4+p ≤ src.size then
        match decodeBlock n (src.extract (i+4) (i+4+p)) with
        | .error e => .error e
        | .ok chunk => read src k (i+4+p) (dst ++ chunk)
      else .error .truncated

def decode (input : ByteArray) : Except DecodeError ByteArray :=
  if input.extract 0 magic.size = magic then read input input.size magic.size ByteArray.empty
  else .error .signature

@[simp] theorem header_size (n p : Nat) : (header n p).size = 4 := rfl

theorem middle (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  rw [ByteArray.extract_append, ByteArray.extract_append, ByteArray.size_append,
      ByteArray.extract_eq_empty_iff.mpr (by omega), ByteArray.empty_append,
      Nat.sub_self, Nat.add_sub_cancel_left, ByteArray.extract_zero_size,
      ByteArray.extract_eq_empty_iff.mpr (by omega), ByteArray.append_empty]

theorem peek_header (a z : ByteArray) {n p : Nat} (hn : n < 65536) (hp : p < 65536) :
    peek (a ++ header n p ++ z) a.size = some (n,p) := by
  unfold peek
  rw [show (a ++ header n p ++ z).extract a.size (a.size + 4) = header n p
        from middle a (header n p) z]
  simp only [header, word, items_pack, List.cons_append, List.nil_append,
    join_word n hn, join_word p hp]

theorem read_end (a dst : ByteArray) (gas : Nat) (hg : 4 ≤ gas) :
    read (a ++ header 0 0) gas a.size dst = .ok dst := by
  cases gas with
  | zero => omega
  | succ k =>
    have peeked := peek_header a ByteArray.empty (n := 0) (p := 0) (by decide) (by decide)
    rw [ByteArray.append_empty] at peeked
    rw [read, peeked]
    simp

theorem read_packet (a b z dst : ByteArray) (gas : Nat)
    (pos : 0 < b.size) (hn : b.size < 65536) :
    read (a ++ packet b ++ z) (gas+1) a.size dst =
      read (a ++ packet b ++ z) gas (a ++ packet b).size (dst ++ b) := by
  have hp := block_bound b
  let hdr := header b.size (encodeBlock b).size
  have peeked : peek (a ++ packet b ++ z) a.size = some (b.size, (encodeBlock b).size) := by
    unfold packet
    rw [← ByteArray.append_assoc, ByteArray.append_assoc (a := a ++ hdr)]
    exact peek_header a _ hn (by omega)
  have pay : (a ++ packet b ++ z).extract (a.size+4) (a.size+4+(encodeBlock b).size) =
      encodeBlock b := by
    unfold packet
    rw [← ByteArray.append_assoc]
    simpa only [hdr, ByteArray.size_append, header_size] using middle (a ++ hdr) (encodeBlock b) z
  have sz : (a ++ packet b).size = a.size+4+(encodeBlock b).size := by
    simp [packet, Nat.add_assoc]
  have ok : a.size+4+(encodeBlock b).size ≤ (a ++ packet b ++ z).size := by
    rw [ByteArray.size_append, sz]; omega
  rw [read, peeked]
  simp only [Nat.ne_of_gt pos, ite_false, ok, ite_true, pay, block_roundtrip b hn, sz]

private theorem finished (src acc : ByteArray) :
    ∃ z, acc ++ header 0 0 = acc ++ z ∧ ∀ gas, z.size ≤ gas →
      read (acc ++ z) gas acc.size (src.extract 0 src.size) = .ok src := by
  exact ⟨header 0 0, rfl, fun gas hg => by rw [ByteArray.extract_zero_size]; exact read_end _ _ gas hg⟩

/-- Prefix invariant for the two tail-recursive loops. No assumption on the
    already written bytes or the number or contents of earlier blocks. -/
theorem write_read (src : ByteArray) (fuel i : Nat) (acc : ByteArray)
    (hi : i ≤ src.size) (room : src.size ≤ i+fuel) :
    ∃ z, write src fuel i acc = acc ++ z ∧ ∀ gas, z.size ≤ gas →
      read (acc ++ z) gas acc.size (src.extract 0 i) = .ok src := by
  induction fuel generalizing i acc with
  | zero =>
    rw [write, show i = src.size by omega]
    exact finished src acc
  | succ k ih =>
    rw [write]
    split
    · let j := min (i+65535) src.size
      let b := src.extract i j
      have hj : i < j ∧ j ≤ src.size ∧ j ≤ i+65535 := by unfold j; omega
      have size : b.size = j-i := by unfold b; rw [ByteArray.size_extract]; omega
      obtain ⟨z, eq, tail⟩ := ih j (acc ++ packet b) hj.2.1 (by omega)
      refine ⟨packet b ++ z, eq.trans ByteArray.append_assoc, ?_⟩
      intro gas hg
      have sz : (packet b).size = 4 + (encodeBlock b).size := by simp [packet]
      rw [ByteArray.size_append, sz] at hg
      cases gas with
      | zero => omega
      | succ g =>
        rw [← ByteArray.append_assoc, read_packet acc b z _ g (by omega) (by omega)]
        have cat : src.extract 0 i ++ b = src.extract 0 j := by
          unfold b
          rw [ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega)]
        rw [cat]
        exact tail g (by omega)
    · rw [show i = src.size by omega]
      exact finished src acc

theorem decode_encode_roundtrip (input : ByteArray) :
    decode (encode input) = .ok input := by
  obtain ⟨z, eq, tail⟩ := write_read input input.size 0 magic (by omega) (by omega)
  have sig : (magic ++ z).extract 0 magic.size = magic := by
    simpa using middle ByteArray.empty magic z
  rw [encode, eq, decode, ite_eq_left sig]
  have base := tail (magic ++ z).size (by simp)
  rwa [ByteArray.extract_eq_empty_iff.mpr (by omega)] at base

end Astra

export Astra (encode decode DecodeError decode_encode_roundtrip compressed_stream_roundtrip
  compressed_block_roundtrip)
