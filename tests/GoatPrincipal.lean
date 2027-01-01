import Claims.GoatPrincipal
import Composition.BitVM.Execution.Generate
import Lean.Data.Json
import Lib.Simulation

open Lean Composition.BitVM.Principal
open Composition.BitVM.Execution.Generate

deriving instance FromJson for Terms
deriving instance FromJson for Output
deriving instance FromJson for Kind
deriving instance FromJson for Move

structure Observation where
  terms : Terms
  evidence : Bool
  output : Option Output
  moves : List Move
  deriving FromJson

def verdict (o : Observation) : String :=
  match compare o.terms o.evidence o.output o.moves with
  | .unknown => "Unknown"
  | .mismatch => "Mismatch"
  | .matched =>
    let a := o.moves.foldl add ({} : Totals)
    "Match " ++ toString [a.deposited, a.minted, a.fees, a.escrowed, a.refunded, a.burned,
      a.released, a.rewards, a.custody, a.issuanceDue, a.outstanding, a.paymentDue,
      a.locked, a.retainedFees]

deriving instance DecidableEq for Composition.BitVM.Field
deriving instance DecidableEq for Composition.BitVM.Machine.Event

structure Binding where
  path : Nat
  indices : List Nat
  observation : Observation
  deriving FromJson

private def actions (take : Action) : List Action :=
  [.request, .answer, .pegin, .graph, .init, .init, .cancel, .cancel,
   .init, .proceed, .proceed, take, take]

/-- The one-graph execution fixture represents both identifiers by zero. -/
def aligned (b : Binding) : Bool :=
  let t := {b.observation.terms with instanceId := 0, graph := 0}
  let call := if b.path = 1 then Action.take1 else .take2
  let route := if b.path = 1 then Composition.BitVM.Field.take1Txid else .take2Txid
  let log := Lib.Simulation.replay
    (Composition.BitVM.Execution.executor Composition.BitVM.Execution.Fixture.env)
    gatewayView start (actions call)
  log.frames.length == b.indices.length && (log.frames.zip b.indices).all fun (f, n) =>
    n ≤ b.observation.moves.length &&
    decide (f.state.gateway.log = (b.observation.moves.take n).reverse.flatMap (project t route))

def main : IO Unit := do
  for take in [Action.take1, .take2] do IO.println (gatewayTrace start (actions take))
  let stdin ← IO.getStdin
  for line in (← stdin.readToEnd).trimAscii.toString.splitOn "\n" do
    match Json.parse line >>= fromJson? with
    | .ok o => IO.println (verdict o)
    | .error _ =>
      match Json.parse line >>= fromJson? with
      | .ok binding => IO.println (if aligned binding then "Aligned" else "Diverged")
      | .error _ => IO.println "Unknown"
