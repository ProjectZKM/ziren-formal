module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Sumcheck

@[expose] public section

namespace Spec.Ziren.Logup

structure State (E : Type) where
  num : E
  den : E
  point : List E

structure Layer (E : Type) where
  mix : E
  claim : E
  rounds : List (Round E)
  point : List E
  value : E
  n₀ : E
  n₁ : E
  d₀ : E
  d₁ : E
  t : E

variable {E : Type} [Field E]

/-- Multilinear equality polynomial on points of the same dimension. -/
def equality (p q : List E) : E :=
  ((p.zip q).map fun (x, y) => 1 - x - y + 2 * x * y).prod

def interpolate (a b t : E) : E := (1 - t) * a + t * b

def reduced (k : Nat) (r : Layer E) : State E :=
  ⟨interpolate r.n₀ r.n₁ r.t, interpolate r.d₀ r.d₁ r.t,
    r.point.take k ++ [r.t] ++ r.point.drop k⟩

/-- Split the rational addition gate into its cross products and denominator. -/
def Equations (k : Nat) (s : State E) (r : Layer E) : Prop :=
  k ≤ r.point.length ∧ r.point.length = s.point.length ∧
  r.claim = s.den + r.mix * s.num ∧
  PartialSumcheck true r.claim r.value r.point r.rounds ∧
  r.value = (r.d₁ * r.d₀ + r.mix * (r.d₀ * r.n₁ + r.d₁ * r.n₀)) * equality r.point s.point

inductive Reduction (k : Nat) : State E → List (Layer E) → State E → Prop
  | done (s) : Reduction k s [] s
  | next {s r rs out} : Equations k s r → Reduction k (reduced k r) rs out →
      Reduction k s (r :: rs) out

end Spec.Ziren.Logup
