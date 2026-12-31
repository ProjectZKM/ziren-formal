import Claims
import Lean

/- Collect public theorem types and their transitive kernel dependencies.
   Module paths can change during a move. Declaration names must remain stable. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`Lib, `Claims, `Proofs, `Composition, `Spec, `Projects, `Fleet, `BitVM, `Extraction].any
        (·.isPrefixOf mod) then
      for entry in data.constants do
        if let .thmInfo thm := entry then
          unless thm.name.isInternal || isPrivateName thm.name do
            let axioms ← collectAxioms thm.name
            let deps := (axioms.map toString).qsort (· < ·)
            let type := reprStr thm.type
            IO.println s!"INTERFACE\t{thm.name}\t{deps}\t{reprStr type}"
