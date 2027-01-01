import Composition.Metis.Settlement.Model
import Lean.Data.Json

/-! Enumerate the closed set of full bridge histories reached from each
fixture send. Both the one-step table and the replay call the original model. -/
open Lean Metis.ERC20 Metis.ERC20.Settlement Metis.ERC20.Examples

private def inputs : List Attempt := [.strict, .nonStrict, .cancel, .refund]
private def paths : List (List Attempt) := [[], [.strict], [.cancel], [.cancel, .refund]]

private def observe (k : Key) (s : History) : Json :=
  let t := amounts k s
  Json.mkObj [("amount", toJson t.principal), ("delivered", toJson t.delivered),
    ("refunded", toJson t.refunded), ("outstanding", toJson t.outstanding),
    ("cancelled", toJson (hasCancellation k s).toNat)]

private def indexOf (states : List History) (h : History) : IO Nat := do
  let some i := states.idxOf? h | throw (IO.userError "Transition left the represented histories")
  return i

private def evaluate (k : Key) (steps : List Nat) : IO Json := do
  unless (start k).ok do throw (IO.userError "Fixture send failed")
  let states := paths.map (fun xs => (run k xs).final)
  unless states.eraseDups.length == paths.length do throw (IO.userError "Repeated representative")
  let mut rows := #[]
  for (s, i) in states.zipIdx do
    for (a, j) in inputs.zipIdx do
      let result := (machine k).run s [a]
      let target ← indexOf states result.state
      unless result.ok || target == i do throw (IO.userError "Failed call changed history")
      rows := rows.push (Json.arr #[toJson i, toJson j, toJson result.ok, toJson target])
  let attempts ← steps.mapM fun i => do
    let some a := inputs[i]? | throw (IO.userError "Unknown action")
    pure a
  let report := run k attempts
  unless Lib.Simulation.checkPrefixes (safe k) (start k).state report do
    throw (IO.userError "Principal mismatch")
  let trace ← report.frames.mapM fun f => do
    let target ← indexOf states f.state
    pure (Json.arr #[toJson f.ok, toJson target, observe k f.state])
  return Json.mkObj [("states", toJson (states.map (observe k))), ("rows", toJson rows),
    ("frames", toJson trace)]

def main : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← (← IO.getStdin).getLine))
  let steps : List Nat ← IO.ofExcept (fromJson? json)
  let dep ← evaluate deposit steps
  let wit ← evaluate withdrawal steps
  unless dep == wit do throw (IO.userError "Directional projections differ")
  IO.println dep.compress
