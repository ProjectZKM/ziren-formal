-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Reduction
public import Projects.Ziren.ZkmRecursionCircuit.Model.Table

@[expose] public section

namespace zkm_recursion_circuit.jagged
open Spec.Ziren.Jagged zkm_recursion_circuit.machine zkm_recursion_circuit.logup

variable {E : Type} [Field E]

def insertZeros (i : Nat) (vs : List E) : Nat → List E
  | 0 => vs
  | n + 1 => insertZeros i (vs.take i ++ 0 :: vs.drop i) n

def place (offset : Nat) : List (Columns E) → List E → List E
  | [], vs => vs
  | r :: rs, vs =>
    let cut := offset + r.cells.length
    insertZeros cut (place cut rs vs) r.pad

def verifyReduction (links : Checks E) (row : List E) (rs : List (Columns E)) (p : Reduction E) : Prop :=
  let vs := place 0 rs (rs.flatMap Columns.cells)
  let padded := vs ++ List.replicate (2 ^ Nat.clog 2 vs.length - vs.length) 0
  p.cols.length = Nat.clog 2 vs.length ∧
  evaluate padded p.cols = p.outer.claim ∧
  verifySumcheck false p.outer.claim p.outer.value p.outer.point p.outer.rounds ∧
  verifySumcheck true p.inner.claim p.inner.value p.inner.point p.inner.rounds ∧
  links.prefixEval row p.cols p.outer.point p.inner.point = p.inner.value ∧
  p.inner.claim * p.expected = p.outer.value ∧
  links.stacked p.outer.point p.expected

end zkm_recursion_circuit.jagged
