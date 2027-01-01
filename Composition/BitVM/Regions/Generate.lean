import Composition.BitVM.Regions.Samples
import Lean.Data.Json

open Lean Composition.BitVM Composition.BitVM.Machine Composition.BitVM.Regions

namespace Composition.BitVM.Regions

deriving instance Repr for Entry, Site, Owner, Field, Op

private def label {α : Type} [Repr α] (x : α) : String :=
  let s := (repr x).pretty 1024
  (s.replace "Composition.BitVM.Machine." "").replace "Composition.BitVM." ""

private def name (e : Entry) := (label e).replace "Entry." ""

private def encode (x : Input) := toJson [x.inst, x.peg, x.kickoff, x.rawId]

private def snapshot (s : Sample) : Json :=
  let p := fun i => Json.arr #[toJson (label (s.pegin i).status), toJson (s.pegin i).txid]
  let w := s.withdraw 1
  Json.mkObj [
    ("pegins", Json.arr #[p 1, p 2]),
    ("graph", toJson [(s.graph 1).field .peginTxid, (s.graph 1).field .kickoffTxid]),
    ("withdraw", Json.arr #[toJson (label w.status), toJson w.txid, toJson w.inst]),
    ("events", toJson s.log.length)]

private def record (e : Entry) (r : Region) (cs : List Call) (x : Input) : Json :=
  match replay cs with
  | none => Json.null
  | some s =>
    let ops := program e
    let out := if allowed model x.args ops s then after model x.args ops s else s
    Json.mkObj [
      ("history", toJson (cs.reverse.map fun c =>
        Json.arr #[toJson (name c.entry), encode c.input])),
      ("input", encode x),
      ("before", snapshot s), ("after", snapshot out),
      ("validated", toJson (validates cs x e r))]

def generate (depth : Nat) : Json :=
  let visits := search depth
  let programs := entries.map fun e =>
    let ops := Machine.program e
    let reps := representatives visits e
    let cases := (regions ops).map fun r =>
      let evidence := match reps.find? (fun t => t.1 == r) with
        | some (_, cs, x) => [("status", toJson "witness"), ("sample", record e r cs x)]
        | none => [("status", toJson (if excluded e r then "infeasible" else "unknown"))]
      Json.mkObj ([
        ("tests", toJson r.trace),
        ("commit", toJson r.committed),
        ("writes", toJson ((effects ops r).map label))] ++ evidence)
    Json.mkObj [("entry", toJson (name e)), ("ops", toJson (ops.map label)),
      ("regions", toJson cases)]
  Json.mkObj [
    ("depth", toJson depth), ("states", toJson visits.length),
    ("inputs", toJson inputs.length), ("programs", toJson programs)]

end Composition.BitVM.Regions

def main (args : List String) : IO Unit := do
  let depth := (args.head?.bind String.toNat?).getD 8
  IO.println (generate depth).compress
