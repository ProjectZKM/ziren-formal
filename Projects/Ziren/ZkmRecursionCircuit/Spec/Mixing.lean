module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Query

@[expose] public section

namespace Spec.Ziren.Whir

structure MixState (E : Type) where
  claim : E
  coeff : E
  terms : List (Term E)

variable {E : Type} [Field E]

/-- The coefficient index runs across both lists without restarting. -/
def termsAt (kind : Basis) (n : Nat) (rho : E) : Nat → List (E × List E) → List (Term E)
  | _, [] => []
  | d, z :: zs => ⟨kind, z.2, rho^d, n⟩ :: termsAt kind n rho (d+1) zs

def mixed (n : Nat) (rho claim : E) (terms : List (Term E))
    (ood stir : List (E × List E)) : MixState E :=
  ⟨claim + powers rho 1 ((ood ++ stir).map Prod.fst),
   rho ^ (1 + (ood ++ stir).length),
   terms ++ termsAt .lagrange n rho 1 ood ++ termsAt .monomial n rho (1+ood.length) stir⟩

end Spec.Ziren.Whir
