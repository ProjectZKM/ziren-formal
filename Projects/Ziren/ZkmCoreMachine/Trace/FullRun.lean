import Projects.Ziren.ZkmCoreMachine.Trace.Full

open Ziren.Trace.Full

/-- Read only the tagged raw main columns. No reference output is an input. -/
def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw <| IO.userError "expected a .main path and an output path"
  let out ← IO.FS.Handle.mk dst .write
  for line in ← IO.FS.lines src do
    let [tag, text] := line.splitOn " | " | throw <| IO.userError "bad record"
    let values ← (text.splitOn " ").mapM fun word => do
      let some x := word.toNat? | throw <| IO.userError s!"bad digit in {tag}"
      if x ≥ 2130706433 then throw <| IO.userError s!"noncanonical input in {tag}"
      pure x
    if values.length != 249 then throw <| IO.userError s!"bad width in {tag}"
    let words := (row values.toArray).words
    if words.length != 1391 then throw <| IO.userError "ShaCompress layout changed"
    out.putStrLn (tag ++ " | " ++ String.intercalate " " (words.map toString))
  out.flush
