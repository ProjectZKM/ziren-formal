import Composition.BitVM.Settlement.Schedules

/-! The single-graph settlement fixture. Replay inputs are action indices,
and each state is read from the actual executor after the atomic call. -/
namespace Composition.BitVM.Transitions
open Execution Execution.Fixture Execution.Generate Settlement
open Stake.Lifecycle.Example Lib.Simulation

def alphabet : List Attempt := [.init, .cancel, .proceed]

def words : Nat → List (List Attempt)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun a => (words n).map (a :: ·)

def prior := replay (executor env) gatewayView start opening

/-- pegBTC balances in satoshis. The post-opening fixture has 10,000 sats
of Gateway fees and 100,000,000 sats of operator funds. One graph moves
1,000,000 sats. Only net quantities enter the finite projection. -/
def snapshot (s : State Bank) : IO (List Nat) := do
  let c := oneGraph s
  unless c.safe && c.escrow - c.refund ≤ 1 do
    throw (IO.userError "unsupported pegBTC balance projection")
  let unit := 1000000
  let net := (c.escrow - c.refund) * unit
  let burnt := c.burn * unit
  return [withdrawals.idxOf (s.gateway.withdraw 0).status,
    pegins.idxOf (s.gateway.pegin 0).status,
    10000 + net - burnt, 100000000 - net, 101000000 - burnt]

def emit (xs : List Attempt) : IO Unit := do
  let report := replay (executor env) gatewayView prior.final (xs.map Attempt.action)
  unless checkPrefixes (fun s => (oneGraph s).safe) prior.final report do
    throw (IO.userError "unsafe graph prefix")
  let mut rows := #[]
  for frame in report.frames do
    let values ← snapshot frame.state
    unless frame.output = frame.input.input.1 :: frame.ok.toNat :: values.take 2 do
      throw (IO.userError "status and Gateway observations disagree")
    rows := rows.push (frame.input.input.1 :: frame.ok.toNat :: values)
  IO.println (toString rows.toList)

def run (args : List String) : IO Unit := do
  unless prior.frames.all (·.ok) do throw (IO.userError "Gateway opening failed")
  IO.println (toString (prior.frames.map (·.output)))
  IO.println (toString (← snapshot prior.final))
  match args with
  | ["export"] => for xs in words 5 do emit xs
  | "replay" :: indices =>
    let xs ← indices.mapM fun x => do
      match x.toNat?.bind (fun i => alphabet[i]?) with
      | some a => pure a
      | none => throw (IO.userError "unknown Gateway action")
    emit xs
  | _ => throw (IO.userError "expected export or replay")

end Composition.BitVM.Transitions

def main := Composition.BitVM.Transitions.run
