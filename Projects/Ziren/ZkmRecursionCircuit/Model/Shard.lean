-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Shard
public import Projects.Ziren.ZkmRecursionCircuit.Generated.Programs
public import Projects.Ziren.ZkmRecursionCircuit.Model.Zerocheck

@[expose] public section

namespace zkm_recursion_circuit.shard
open Spec.Ziren Spec.Ziren.Shard zkm_recursion_circuit.logup zkm_recursion_circuit.zerocheck

variable {F E W : Type}

def openingClaims (points : List Nat) (cs : List (Zero.Chip E)) : List (List E) :=
  let prep := (cs.filter fun c => c.prepWidth > 0).map Zero.Chip.prep
  (if points.length > 1 ∧ prep ≠ [] then prep else []) ++ cs.map Zero.Chip.main

def checkShard [Field E] (ω : E) (rest : Interfaces F E W) : VerifyChild F (Witness E W) :=
  fun c preludeWords =>
    let w := c.proof
    let cs := w.chips.map Opened.chip
    rest.transcript c preludeWords ∧ rest.constraints c ∧
    verifyOrdinary w.interactionBits w.height w.output w.globalSum w.layers w.row
      (w.chips.flatMap Opened.lookups) ∧
    verifyZero ω w.height (Zero.capacity cs) w.row cs w.zero ∧
    rest.openings c w.zero.point (openingClaims w.insertionPoints cs)

end zkm_recursion_circuit.shard
