import ZenPack.Util

/-! `zpk_ref`: the verified reference codec on the command line. -/

open ZenPack

def usage : String :=
"zpk_ref encode IN OUT    compress with the reference encoder
zpk_ref decode IN OUT    decompress; exit code 1 and no output file if the input is rejected
zpk_ref check FILE...    print `ok SIZE FNV1A64 FILE` or `error REASON FILE` for each file
zpk_ref info FILE        list block and stream modes"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["encode", i, o] =>
    IO.FS.writeBinFile o (encode (← IO.FS.readBinFile i)); return 0
  | ["decode", i, o] =>
    match decode (← IO.FS.readBinFile i) with
    | .ok b => IO.FS.writeBinFile o b; return 0
    | .error e => IO.eprintln s!"rejected: {repr e}"; return 1
  | "check" :: files =>
    for f in files do
      match decode (← IO.FS.readBinFile f) with
      | .ok b => IO.println s!"ok {b.size} {fnvHex b} {f}"
      | .error e => IO.println s!"error {repr e} {f}"
    return 0
  | ["info", f] =>
    for (m, raw, payload, leaves) in inspect (← IO.FS.readBinFile f) do
      IO.println s!"{m} raw={raw} payload={payload} {leaves}"
    return 0
  | _ => IO.eprintln usage; return 2
