import Check

-- Execute the same Lean list and expectations as the reference check program.
#eval show IO Unit from do
  let mut i := 0
  for (wire, expected) in Tests.badCases do
    Tests.expectError wire expected
    IO.FS.writeBinFile s!"tmp/bad_{i}.as64" wire
    i := i + 1
  unless i == 25 do throw (IO.userError "unexpected number of rejection cases")
  IO.println s!"Lean confirmed and exported {i} named rejections."
