import ZirenDet.Basic
import ZirenDet.Tactic.Replay
import ZirenDet.Proof.GadgetProofs

/-! Audit all compiled theorem declarations, including private helpers, by
their originating module. Generated chip files have their own audits. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ZirenDet).isPrefixOf mod then
      modules := modules + 1
      let mut found := 0
      for entry in data.constants do
        if let .thmInfo thm := entry then
          let axioms ← collectAxioms thm.name
          for ax in axioms do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "Unexpected axiom {ax} in {thm.name} from {mod}"
          found := found + 1
      count := count + found
      IO.println s!"{mod} {found}"
  if count == 0 then throwError "No library theorems were checked"
  IO.println s!"ZIREN_LIBRARY_AUDIT {modules} {count}"
