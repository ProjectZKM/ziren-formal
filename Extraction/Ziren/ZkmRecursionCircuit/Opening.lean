-- Generated from the pinned shard and jagged opening calls by scripts/complete.py.
module

public import Spec.Ziren.Opening
public import Extraction.Ziren.ZkmRecursionCircuit.Binding
public import Extraction.Ziren.ZkmRecursionCircuit.Inner
public import Extraction.Ziren.ZkmRecursionCircuit.Stack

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
