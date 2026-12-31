-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Sumcheck
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Logup

@[expose] public section

namespace zkm_recursion_circuit.logup
open Spec.Ziren.Logup zkm_recursion_circuit.machine

variable {E : Type} [Field E]

def eqEval (p q : List E) : E :=
  (p.zip q).foldl (fun z (x, y) => z * ((1 - x) * (1 - y) + x * y)) 1

def advance (k : Nat) (r : Layer E) : State E :=
  ⟨r.n₀ + (r.n₁ - r.n₀) * r.t, r.d₀ + (r.d₁ - r.d₀) * r.t,
    r.point.take k ++ (r.t :: r.point.drop k)⟩

def checkLayer (k : Nat) (s : State E) (r : Layer E) : Prop :=
  r.claim = s.num * r.mix + s.den ∧
  verifySumcheck true r.claim r.value r.point r.rounds ∧
  r.point.length = s.point.length ∧
  r.value = eqEval r.point s.point *
    ((r.n₀ * r.d₁ + r.n₁ * r.d₀) * r.mix + r.d₀ * r.d₁) ∧
  k ≤ r.point.length

def verifyLayers (k : Nat) (s : State E) : List (Layer E) → State E → Prop
  | [], out => s = out
  | r :: rs, out => checkLayer k s r ∧ verifyLayers k (advance k r) rs out

end zkm_recursion_circuit.logup
