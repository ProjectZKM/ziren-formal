module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Leaves

@[expose] public section

namespace Spec.Ziren.Skip

variable {E : Type} [Field E]

/-- Polynomial form of the subgroup Lagrange weight. -/
def polynomial (ω z : E) (j : Nat) : E :=
  (ω ^ j / 16) * ∑ i ∈ Finset.range 16, z ^ i * (ω ^ j) ^ (16 - 1 - i)

def basisTable (ω z : E) : List E :=
  (List.range 16).map (polynomial ω z)

/-- The low digit is presented least significant bit first. -/
def digit : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * digit bs + b.toNat

open Spec.Ziren.Logup

def boundary (ws hs xs : List E) (ls : List Bool) : E :=
  atLeast hs xs - equality hs xs + equality hs xs * (ws.drop (digit ls)).sum

end Spec.Ziren.Skip
