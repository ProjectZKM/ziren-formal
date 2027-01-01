import Composition.BitVM.Execution.Generate

/-! Replay one normalized single-operator history. No observed outputs enter Lean. -/
open Composition.BitVM.Execution Composition.BitVM.Execution.Fixture
open Stake.Lifecycle.Example

namespace BitVMOffline

private def calls (id amount : Nat) : Option (List Command) :=
  let ordinary : List Generate.Action := [.request, .answer, .pegin, .graph, .init, .cancel, .proceed]
  match id with
  | 7 => some [entry .unlockOperatorStake, .stake .unlockStake ⟨3, args 4 amount, true⟩]
  | 8 => some [.stake .unstake ⟨4, args 4 amount, true⟩]
  | 9 => some [.stake .lockStake ⟨4, args 4 amount, true⟩]
  | _ => if amount = 0 then ordinary[id]?.map fun a => [a.input.2] else none

private def fields (line : String) : IO (List Nat) := do
  match (line.splitOn " ").mapM String.toNat? with
  | some ns => return ns
  | none => throw (IO.userError "invalid natural number")

end BitVMOffline

open BitVMOffline

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let first :: rest := input.trimAscii.toString.splitOn "\n" | throw (IO.userError "empty history")
  let [total, locked, held, wallet, paid] ← fields first | throw (IO.userError "invalid prestate")
  let storage := {deployed.storage with
    stakes := Stake.Lifecycle.update deployed.storage.stakes 4 total
    lockedStakes := Stake.Lifecycle.update deployed.storage.lockedStakes 4 locked}
  let bank : Bank := fun t a => if t != 2 then 0 else match a with
    | 1 => held | 3 => paid | 4 => wallet | _ => 0
  let mut state : State Bank := ⟨Composition.BitVM.Machine.initial world, ⟨storage, bank⟩⟩
  for line in rest do
    let [id, amount] ← fields line | throw (IO.userError "invalid call")
    let some actions := calls id amount | throw (IO.userError "unsupported call")
    let out := run env state actions
    let obs := observe env 0 0 4 out
    state := out.state
    IO.println (statusBytes obs ++ [obs.staked, obs.locked, obs.custody,
      state.stake.tokens 2 4, state.stake.tokens 2 3])
