module

public import Projects.Ziren.ZkmRecursionCore.Spec.Machine
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Quintic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Block arithmetic in the extension by `X ^ 5 + X ^ 2 - 1`. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren.Machine KoalaBear

noncomputable abbrev embed : Base →+* Ext5 := AdjoinRoot.of quinticPoly

noncomputable abbrev root : Ext5 := AdjoinRoot.root quinticPoly

theorem root_eq : root ^ 5 + root ^ 2 - 1 = 0 := by
  have h := mk_X_pow_five
  simp only [quinticReduction, Polynomial.CoeffList.toPoly, map_pow, AdjoinRoot.mk_X] at h
  simp only [map_add, map_mul, AdjoinRoot.mk_X, map_one, map_zero, map_neg] at h
  rw [root, h]
  ring

theorem element_eq (b : Block Base) : element b =
    embed (b 0) + embed (b 1) * root + embed (b 2) * root ^ 2 + embed (b 3) * root ^ 3 +
      embed (b 4) * root ^ 4 := by
  simp only [element, ofQuinticCoeffs, List.ofFn_succ, List.ofFn_zero, Polynomial.CoeffList.toPoly]
  simp [root, embed]
  ring

/-- A block is determined by its extension element. -/
theorem element_inj {a b : Block Base} : element a = element b ↔ a = b := by
  refine ⟨fun h => ?_, congrArg _⟩
  have := congrArg (_root_.Proofs.Ziren.ZkmRecursionCircuit.Challenger.coords _root_.Proofs.Ziren.ZkmRecursionCircuit.Challenger.quintic) h
  simpa only [element, _root_.Proofs.Ziren.ZkmRecursionCircuit.Challenger.quintic_coeffs, List.ofFn_inj] using this

theorem element_single (x : Base) : element (single x) = embed x := by
  simp [element_eq, single]

theorem element_add (x y : Block Base) : element (x + y) = element x + element y := by
  simp only [element_eq, Pi.add_apply, map_add]
  ring

theorem element_sub (x y : Block Base) : element (x - y) = element x - element y := by
  simp only [element_eq, Pi.sub_apply, map_sub]
  ring

/-- Coefficients of the reduced product, in the order used by the AIR. -/
def product (x y : Block Base) : Block Base :=
  let c5 := x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1
  let c6 := x 2 * y 4 + x 3 * y 3 + x 4 * y 2
  let c7 := x 3 * y 4 + x 4 * y 3
  let c8 := x 4 * y 4
  ![x 0 * y 0 + c5 - c8,
    x 0 * y 1 + x 1 * y 0 + c6,
    x 0 * y 2 + x 1 * y 1 + x 2 * y 0 - c5 + c7 + c8,
    x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 - c6 + c8,
    x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0 - c7]

theorem element_mul (x y : Block Base) : element (product x y) = element x * element y := by
  simp only [element_eq, product, Matrix.cons_val, map_add, map_sub, map_mul]
  generalize embed (x 0) = a0; generalize embed (x 1) = a1; generalize embed (x 2) = a2
  generalize embed (x 3) = a3; generalize embed (x 4) = a4
  generalize embed (y 0) = b0; generalize embed (y 1) = b1; generalize embed (y 2) = b2
  generalize embed (y 3) = b3; generalize embed (y 4) = b4
  linear_combination -(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 +
    (a2 * b4 + a3 * b3 + a4 * b2) * root + (a3 * b4 + a4 * b3) * root ^ 2 +
    a4 * b4 * (root ^ 3 - 1)) * root_eq

end Proofs.Ziren.ZkmRecursionCore
