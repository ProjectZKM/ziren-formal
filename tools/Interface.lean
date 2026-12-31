import Claims
import Lean

/- Collect public theorem types and their transitive kernel dependencies.
   Module paths can change during a move. Declaration names must remain stable. -/
open Lean

-- Lean decorates generated binder names with the originating module. Binder
-- references are de Bruijn indices. Keep constants, types and binder modes intact.
private partial def stableBinders : Expr → Expr
  | .app f a => .app (stableBinders f) (stableBinders a)
  | .forallE n d b bi => .forallE n.eraseMacroScopes (stableBinders d) (stableBinders b) bi
  | .lam n d b bi => .lam n.eraseMacroScopes (stableBinders d) (stableBinders b) bi
  | .letE n t v b nd => .letE n.eraseMacroScopes (stableBinders t) (stableBinders v) (stableBinders b) nd
  | .mdata d e => .mdata d (stableBinders e)
  | .proj s i e => .proj s i (stableBinders e)
  | e => e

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
            let type := reprStr (stableBinders thm.type)
            IO.println s!"INTERFACE\t{thm.name}\t{deps}\t{reprStr type}"
