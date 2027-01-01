import Composition.BitVM.Execution.Generate

/-! Shared input decoder and readout for single-operator histories. Predictions use only the plan. -/
open Composition.BitVM.Execution Composition.BitVM.Execution.Fixture
open Stake.Lifecycle.Example

namespace BitVMOffline

def calls (id amount : Nat) : Option (List Command) :=
  let ordinary : List Generate.Action := [.request, .answer, .pegin, .graph, .init, .cancel, .proceed]
  match id with
  | 7 => some [entry .unlockOperatorStake, .stake .unlockStake ⟨3, args 4 amount, true⟩]
  | 8 => some [.stake .unstake ⟨4, args 4 amount, true⟩]
  | 9 => some [.stake .lockStake ⟨4, args 4 amount, true⟩]
  | _ => if amount = 0 then ordinary[id]?.map fun a => [a.input.2] else none

def initialState (total locked held wallet paid : Nat) : State Bank :=
  let storage := {deployed.storage with
    stakes := Stake.Lifecycle.update deployed.storage.stakes 4 total
    lockedStakes := Stake.Lifecycle.update deployed.storage.lockedStakes 4 locked}
  let bank : Bank := fun t a => if t != 2 then 0 else match a with
    | 1 => held | 3 => paid | 4 => wallet | _ => 0
  ⟨Composition.BitVM.Machine.initial world, ⟨storage, bank⟩⟩

def measured (out : Result Bank) : List Nat :=
  let obs := observe env 0 0 4 out
  statusBytes obs ++ [obs.staked, obs.locked, obs.custody,
    out.state.stake.tokens 2 4, out.state.stake.tokens 2 3]

def fields (line : String) : IO (List Nat) := do
  match (line.splitOn " ").mapM String.toNat? with
  | some ns => return ns
  | none => throw (IO.userError "invalid natural number")

end BitVMOffline
