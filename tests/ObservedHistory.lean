import Lib.Conformance
import Composition.BitVM.History.Profile

open Composition.BitVM.Execution Composition.BitVM.Execution.Fixture BitVMOffline
open Lib.Conformance
open Stake.Lifecycle.Example

abbrev Input := Nat × Nat

private def historyView : Lib.Execution.View (State Bank) Command Input (List Nat) where
  calls i := (BitVMOffline.calls i.1 i.2).getD []
  read _ out := measured (Result.ofRun out)

-- The caller first checks binding, order, evidence and field types. Reject
-- unknown commands even if their default empty call list happens to match.
def main : IO Unit := do
  let lines := (← (← IO.getStdin).readToEnd).trimAscii.toString.splitOn "\n"
  let first :: rest := lines | throw (IO.userError "empty fixture")
  let [total,locked,held,wallet,paid] ← fields first | throw (IO.userError "invalid initial state")
  let mut plan : List Input := []
  let mut log : List (Input × List Nat) := []
  for line in rest do
    let a :: b :: id :: amount :: observations ← fields line | throw (IO.userError "invalid row")
    unless observations.length == 8 do throw (IO.userError "invalid observation")
    plan := (a,b) :: plan
    log := ((id,amount),observations) :: log
  let source := initialState total locked held wallet paid
  let result := checkFull (executor env) historyView (fun _ i => (calls i.1 i.2).isSome)
    source plan.reverse log.reverse
  IO.println <| match result with
    | .matched => "matched"
    | .missing i => s!"missing {i}"
    | .differs i => s!"differs {i}"
