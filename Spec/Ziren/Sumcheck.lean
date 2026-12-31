module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

namespace Spec.Ziren

structure Round (E : Type) where
  coeffs : List E
  alpha : E

variable {E : Type} [Field E]

/-- Coefficient expansion starting at the indicated power. -/
def powers (x : E) (d : Nat) : List E → E
  | [] => 0
  | c :: cs => c * x^d + powers x (d+1) cs

def RoundEquations (y : E) (claim : E) : List (Round E) → Prop
  | [] => claim = y
  | r :: rs =>
    powers 0 0 r.coeffs + powers 1 0 r.coeffs = claim ∧
    RoundEquations y (powers r.alpha 0 r.coeffs) rs

def PartialSumcheck (rev : Bool) (claim y : E) (point : List E) (rs : List (Round E)) : Prop :=
  rs ≠ [] ∧ RoundEquations y claim rs ∧
  (if rev then (rs.map Round.alpha).reverse else rs.map Round.alpha) = point

def SkipSumcheck (ω claim y : E) (point : List E) (s : Round E) (rs : List (Round E)) : Prop :=
  s.coeffs.length = 61 ∧ rs ≠ [] ∧ (∀ r ∈ rs, r.coeffs.length = 5) ∧
  (∑ i ∈ Finset.range 16, powers (ω^i) 0 s.coeffs) = claim ∧
  RoundEquations y (powers s.alpha 0 s.coeffs) rs ∧
  (rs.map Round.alpha).reverse ++ List.replicate 4 s.alpha = point

end Spec.Ziren
