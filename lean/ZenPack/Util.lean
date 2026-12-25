import ZenPack.Codec

/-! Untrusted helpers shared by the command line tools: checksums, hex, block inspection. -/

namespace ZenPack

/-- 64-bit FNV-1a. -/
def fnv1a64 (a : ByteArray) : UInt64 :=
  a.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def hexDigits (n w : Nat) : String :=
  let ds := Nat.toDigits 16 n
  String.ofList (List.replicate (w - ds.length) '0' ++ ds)

def fnvHex (a : ByteArray) : String := hexDigits (fnv1a64 a).toNat 16

def toHex (a : ByteArray) : String := a.foldl (fun s b => s ++ hexDigits b.toNat 2) ""

def modeName : Nat → String
  | 0 => "raw" | 1 => "lz" | 2 => "rans" | n => s!"unknown{n}"

/-- One line per block: `(mode, raw size, payload size, leaf modes)`. -/
partial def inspect (a : ByteArray) (i : Nat := 20) : List (String × Nat × Nat × List String) :=
  if a.size ≤ i then [] else
    match readChunk a i with
    | .error _ => [("unreadable", 0, 0, [])]
    | .ok c =>
      let rec leaves (j : Nat) : List String :=
        if c.payload.size ≤ j then [] else
          match readChunk c.payload j with
          | .error _ => ["unreadable"]
          | .ok l => modeName l.mode :: leaves (l.next j)
      (modeName c.mode, c.raw, c.payload.size, if c.mode = modeLz then leaves 0 else [])
        :: inspect a (c.next i)

end ZenPack
