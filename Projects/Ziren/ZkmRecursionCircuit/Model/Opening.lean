-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Opening
public import Projects.Ziren.ZkmRecursionCircuit.Model.Binding
public import Projects.Ziren.ZkmRecursionCircuit.Generated.Inner
public import Projects.Ziren.ZkmRecursionCircuit.Model.Stack

@[expose] public section

namespace zkm_recursion_circuit.jagged
open Spec.Ziren.Jagged

def heightChecks (n : Nat) (r : Layout) : Prop :=
  (∀ x ∈ r.groups, cube n x.1) ∧ (∀ x ∈ r.padding, cube n x) ∧ splitPadding r.padding

variable {E : Type} [Field E]

def checkOpening (cfg : Config E) (groups : List E → List (List E)) (ω : E)
    (o : Opening E) (row : List E) : Prop :=
  bindRounds cfg.hash cfg.compress (geometry o.rounds) o.raw o.modified ∧
  (∀ r ∈ o.rounds, heightChecks row.length r) ∧
  (2 ≤ o.bits.length →
    cube row.length (decodeEnd (o.bits.getLastD []) - decodeEnd (o.bits.dropLast.getLastD []))) ∧
  o.rounds.flatMap Layout.offsets = o.bits.dropLast.map decodeEnd ∧
  checkAreas o.stack.height 0 0 o.rounds (decodeEnd (o.bits.getLastD [])) ∧
  verifyInner cfg.cast groups cfg.chip ω o.bits
    (verifyStack cfg.openBatches o.raw o.stack) row o.columns o.sumcheck

end zkm_recursion_circuit.jagged
