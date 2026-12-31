-- Generated from the pinned WHIR round loops by whir_mix.rs.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Mixing

@[expose] public section
namespace zkm_recursion_circuit.whir
open Spec.Ziren.Whir
variable {E : Type} [Field E]

def oodStep (n : Nat) (rho : E) (s : MixState E) (z : E × List E) : MixState E :=
  ⟨s.claim + (s.coeff * z.1), (s.coeff * rho), s.terms ++ [⟨.lagrange, z.2, s.coeff, n⟩]⟩

def stirStep (n : Nat) (rho : E) (s : MixState E) (z : E × List E) : MixState E :=
  ⟨s.claim + (s.coeff * z.1), (s.coeff * rho), s.terms ++ [⟨.monomial, z.2, s.coeff, n⟩]⟩

def mix (n : Nat) (rho claim : E) (terms : List (Term E))
    (ood stir : List (E × List E)) : MixState E :=
  let s := ood.foldl (oodStep n rho) ⟨claim, rho, terms⟩
  stir.foldl (stirStep n rho) s

end zkm_recursion_circuit.whir
