-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Stack
public import Projects.Ziren.ZkmRecursionCircuit.Model.Table

@[expose] public section

namespace zkm_recursion_circuit.jagged
open Spec.Ziren Spec.Ziren.Jagged zkm_recursion_circuit.logup

variable {E : Type} [Field E]

def batchDim (count : Nat) := if count ≤ 1 then 0 else Nat.clog 2 count

def adjust (p : List E) (height : Nat) (q : List E) (value : E) :=
  if p.length < height then
    ((q.take height).drop p.length).foldl (fun y x => y * (1 - x)) value
  else value

def verifyStack (openBatches : OpenBatches E) (roots : List (Digest Base)) (s : Stack E)
    (p : List E) (value : E) : Prop :=
  let count := (s.batches.map List.length).sum
  let q := p ++ s.samples
  let size := 2^(q.length - s.height)
  let vs := s.batches.flatten
  s.samples.length = s.height + batchDim count - p.length ∧
  vs.length ≤ size ∧
  adjust p s.height q value = evaluate (vs ++ List.replicate (size - vs.length) 0) (q.drop s.height) ∧
  openBatches roots (q.take s.height) s.batches

end zkm_recursion_circuit.jagged
