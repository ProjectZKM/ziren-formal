import Composition.BitVM.History.Profile

open Composition.BitVM.Execution Composition.BitVM.Execution.Fixture BitVMOffline

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let first :: rest := input.trimAscii.toString.splitOn "\n" | throw (IO.userError "empty history")
  let [total, locked, held, wallet, paid] ← fields first | throw (IO.userError "invalid prestate")
  let mut state := initialState total locked held wallet paid
  for line in rest do
    let [id, amount] ← fields line | throw (IO.userError "invalid call")
    let some actions := calls id amount | throw (IO.userError "unsupported call")
    let out := run env state actions
    state := out.state
    IO.println (measured out)
