import Composition.BitVM.Execution.Fixture

/-! Deterministic differential traces. The adapters only encode inputs and read
observations. Every expected value comes from the executable product. -/
namespace Composition.BitVM.Execution.Generate
open Fixture Stake.Lifecycle.Example

def start : State Bank :=
  ⟨Machine.initial world, {deployed with tokens := fun t a => if t = 2 ∧ a = 4 then 120 else 0}⟩

inductive Action where
  | request | answer | pegin | graph | init | cancel | proceed | unlock | take1 | take2 | dispute

def Action.input : Action → Nat × Command
  | .request => (0, entry .postPeginRequest)
  | .answer => (1, entry .answerPeginRequest)
  | .pegin => (2, entry .postPeginData 0 1)
  | .graph => (3, entry .postGraphData)
  | .init => (4, entry .initWithdraw)
  | .cancel => (5, entry .committeeCancelWithdraw)
  | .proceed => (6, entry .proceedWithdraw 0 2)
  | .unlock => (7, entry .unlockOperatorStake)
  | .take1 => (8, .finish 0 .take1 true)
  | .take2 => (9, .finish 0 .take2 true)
  | .dispute => (10, .finish 0 (.dispute .disprove) true)

def gatewayPaths : List (List Action) := Id.run do
  let opening : List Action := [.request, .answer, .pegin, .graph]
  let mut paths := [opening ++ [.graph, .cancel, .proceed, .unlock]]
  for close in [Action.take1, .take2, .dispute] do
    for middle in [[Action.init], [.init, .cancel, .init]] do
      paths := paths ++ [opening ++ middle ++ [.proceed, close, .init]]
  return paths

def gatewayView : Lib.Execution.View (State Bank) Command Action (List Nat) where
  calls a := [a.input.2]
  read a out := a.input.1 :: statusBytes (observe env 0 0 4 (Result.ofRun out))

def gatewayTrace (s : State Bank) (xs : List Action) : List (List Nat) :=
  ((executor env).trace gatewayView s xs).1

inductive Operation where
  | deposit | withdraw | lock | release | slash

def Operation.input : Operation → Nat × Stake.Lifecycle.Entry
  | .deposit => (0, .stake)
  | .withdraw => (1, .unstake)
  | .lock => (2, .lockStake)
  | .release => (3, .unlockStake)
  | .slash => (4, .slashStake)

abbrev Request := Operation × Nat × Nat

def boundaries (n : Nat) : List Nat := [n - 1, n, n + 1]

def amounts : List Nat :=
  ([0, 1, 2^256 - 1] ++ [20, 40, 60, 100].flatMap boundaries).eraseDups

def stakePaths : List (List Request) := Id.run do
  let deposit : Request := (.deposit, 4, 100)
  let lock : Request := (.lock, 4, 60)
  let mut paths := [[deposit, lock, (.withdraw, 4, 41), (.slash, 3, 30),
                     (.withdraw, 4, 40), (.release, 3, 31), (.withdraw, 4, 30)]]
  for op in [Operation.deposit, .withdraw, .lock, .release, .slash] do
    let senders := match op with
      | .deposit | .withdraw => [4]
      | _ => [3, 4, 5]
    for sender in senders do
      for amount in amounts do
        paths := paths ++ [[deposit, lock, (op, sender, amount)]]
  return paths

def stakeView : Lib.Execution.View (State Bank) Command Request (List Nat) where
  calls
    | (op, sender, n) => [.stake op.input.2 ⟨sender, args 4 n, true⟩]
  read
    | (op, sender, n), out =>
      let obs := observe env 0 0 4 (Result.ofRun out)
      let balances := out.state.stake.tokens 2
      [op.input.1, sender, n, obs.ok.toNat, obs.staked, obs.locked, obs.custody, balances 4, balances 3]

def stakeTrace (s : State Bank) (xs : List Request) : List (List Nat) :=
  ((executor env).trace stakeView s xs).1

def main : IO Unit := do
  for path in gatewayPaths do IO.println (toString (gatewayTrace start path))
  for path in stakePaths do IO.println (toString (stakeTrace start path))

end Composition.BitVM.Execution.Generate
