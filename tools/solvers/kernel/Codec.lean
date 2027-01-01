import Lib.SmtEval

open Lib.SmtCodec

/-- The driver accepts a tab-separated manifest. Each row has an input path,
a canonical output path and zero or more complete integer assignments.
Variable order comes from declare-const in the actual parsed SMT-LIB. -/
def verifyRow (row : String) : IO Unit := do
  let src :: dst :: valuations := row.splitOn "\t" | throw (IO.userError "invalid row")
  let raw := (← IO.FS.readFile src).toList
  let some cs := read raw | throw (IO.userError s!"failed to parse {src}")
  unless validAll (lower cs) && cs.any (fun | .check _ => true | _ => false) do
    throw (IO.userError s!"ill-formed or empty query {src}")
  let printed := serialize cs
  unless read printed == some cs do throw (IO.userError s!"round trip {src}")
  IO.FS.writeFile dst (String.ofList printed)
  let names := cs.filterMap (fun | .input n => some (String.ofList n) | _ => none)
  for valueList in valuations do
    let some vs := (valueList.splitOn " ").mapM String.toInt? | throw (IO.userError "integer")
    unless vs.length == names.length do throw (IO.userError "length")
    let env := names.zip vs
    unless holds 256 (fun n => (env.lookup n).getD 0) cs == some true do
      throw (IO.userError s!"assignment fails original assertions {src}")

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "expected a manifest")
  let rows := (← IO.FS.readFile manifest).splitOn "\n" |>.filter (!·.isEmpty)
  if rows.isEmpty then throw (IO.userError "empty manifest")
  for row in rows do verifyRow row
  IO.println s!"PASS {rows.length} SMT-LIB command lists"
