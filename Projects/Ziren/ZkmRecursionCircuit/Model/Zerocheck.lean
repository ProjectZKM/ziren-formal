-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Zerocheck
public import Projects.Ziren.ZkmRecursionCircuit.Model.Skip

@[expose] public section

namespace zkm_recursion_circuit.zerocheck
open Spec.Ziren Spec.Ziren.Zero zkm_recursion_circuit.machine
open zkm_recursion_circuit.logup zkm_recursion_circuit.skip

variable {E : Type} [Field E]

def checkChip (height : Nat) (c : Chip E) : Prop :=
  c.prep.length = c.prepWidth ∧ c.main.length = c.mainWidth ∧
  (∀ x ∈ c.degree, x * (x - 1) = 0) ∧
  (∀ x ∈ c.degree.tail, x * c.degree.headD 0 = 0) ∧ c.degree.length = height + 1

def batch (b pow : E) : List E → E
  | [] => 0
  | x :: xs => x * pow + batch b (pow * b) xs

def foldClaims (mix : E) (cs : List E) (extra : Option E) : E :=
  let acc := cs.foldl (fun a c => a * mix + c) 0
  match extra with
  | none => acc
  | some x => acc * mix + x

def term (cap : Nat) (ws row hi : List E) (b : E) (c : Chip E) : E :=
  let eq := sharp ws (row.take 4) * eqEval (row.drop 4).reverse hi
  let correction := skipGeq ws (high c) (0 :: hi) (low c)
  eq * (c.air - c.padding * correction + batch b b ((c.main ++ c.prep).take cap))

def verifyZero (ω : E) (height cap : Nat) (row : List E) (cs : List (Chip E)) (p : Proof E) : Prop :=
  let z := p.point.getLast?.getD 0
  let hi := p.point.take (p.point.length - 4)
  let ws := table ω z
  row.length = height ∧ p.point.length = height ∧
  (∀ c ∈ cs, checkChip height c) ∧ verifySkip p.claim p.value p.point p.first p.rounds ∧
  square4 z ≠ 1 ∧
  p.claim = foldClaims p.mix (cs.map fun c => batch p.batch p.batch ((c.fullMain ++ c.fullPrep).take cap))
    (p.extra.map Prod.fst) ∧
  p.value = foldClaims p.mix (cs.map (term cap ws row hi p.batch)) (p.extra.map Prod.snd)

end zkm_recursion_circuit.zerocheck
