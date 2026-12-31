module

public import Composition.Ziren.Soundness.Count
public import Mathlib.Algebra.Field.ZMod

/-!
# The algebraic part of lambda batching

The first WHIR round combines the stripe evaluations `ts` into one claim
`powers lambda 0 ts` (`Spec/WhirRounds.lean`, `Batch`). If the batched claim built from the
prover's values `cs` agrees with the true batched value but some single stripe claim is false,
then `lambda` is a root of the nonzero polynomial `Σ (c_j - t_j) X^j` of degree below the number
of stripes. That leaves at most `#stripes - 1` values of `lambda`.

This is only the algebraic step. It does not cover the proximity-gap step: that the
`lambda`-combination of several committed words is far from the code when one of them is. That
step is the correlated-agreement theorem for Reed–Solomon codes and remains open here.
-/

@[expose] public section
open Polynomial Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren

variable {F : Type} [Field F]

theorem listPoly_inj {cs ts : List F} (len : cs.length = ts.length)
    (h : listPoly cs = listPoly ts) : cs = ts := by
  apply List.ext_getElem len
  intro k h₁ h₂
  have := congrArg (fun p => p.coeff k) h
  simp only [coeff_listPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂, Option.getD_some] at this
  exact this

variable [Fintype F] [DecidableEq F]

/-- **Lambda batching.** If the claimed stripe values differ from the true ones, the batched
    claims agree for at most `#stripes - 1` values of `lambda`. -/
theorem lambda_count (cs ts : List F) (len : cs.length = ts.length) (ne : cs ≠ ts) :
    #{x | powers x 0 cs = powers x 0 ts} ≤ cs.length - 1 := by
  have hd : listPoly cs - listPoly ts ≠ 0 := sub_ne_zero.mpr fun h => ne (listPoly_inj len h)
  calc #{x | powers x 0 cs = powers x 0 ts}
      = #{x | (listPoly cs - listPoly ts).eval x = 0} := by
        congr 1; ext x; simp [powers_zero_eq, sub_eq_zero]
    _ ≤ (listPoly cs - listPoly ts).natDegree := card_roots_le hd
    _ ≤ cs.length - 1 := (natDegree_sub_le _ _).trans (max_le (natDegree_listPoly _)
        (len ▸ natDegree_listPoly _))

/-! ## Cases -/

instance factFiveLambda : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The bound is reached: over `ZMod 5`, claims `[0, 1]` against the truth `[1, 0]` batch to the
    same value at `lambda = 1`, the single root of `X - 1`. -/
example : powers (1 : ZMod 5) 0 [0, 1] = powers 1 0 [1, 0] := by decide

/-- A single stripe has no slack: a false claim is never batched to the true value. -/
example (c t : F) (ne : c ≠ t) (x : F) : powers x 0 [c] ≠ powers x 0 [t] := by
  simpa [powers] using ne

end Composition.Ziren.Soundness
