module

public import Composition.Ziren.Soundness.Sumcheck
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Sum-check soundness for a polynomial

`sumcheck_count` takes honest round messages as a hypothesis. This file builds them from a
multivariate polynomial `p` of individual degree at most `d`. Round `i` sums `p` with the first
`i` variables fixed to the challenges, variable `i` free and the remaining variables over the
Boolean cube (`honest`). The file proves these messages pass `RoundEquations` from the cube sum
`cube p` to the final value `p(r)`. A wrong claimed sum then passes with final value `p(r)` on at
most `(n + 1) * d * |F| ^ n` challenge vectors (`sumcheck_poly`). Two special cases are the
product `f * w` of two multilinear polynomials, which is degree 2 and is the form WHIR folding
uses, and individual degree 4, which is the degree of the zerocheck rounds of
`Spec/Sumcheck.lean` `SkipSumcheck` (five coefficients). The univariate skip round of
`SkipSumcheck` is not covered.
-/

@[expose] public section
open Polynomial Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren

variable {F : Type} [Field F]

/-- A Boolean vector as a point of `F`. -/
def boolPt {n : Nat} (b : Fin n → Bool) : Fin n → F := fun j => if b j then 1 else 0

/-- The sum of `p` over the Boolean cube. -/
noncomputable def cube {n : Nat} (p : MvPolynomial (Fin n) F) : F :=
  ∑ b : Fin n → Bool, MvPolynomial.eval (boolPt b) p

/-- The first honest message: variable `0` free, the others summed over the cube. -/
noncomputable def first {n : Nat} (p : MvPolynomial (Fin (n + 1)) F) : F[X] :=
  ∑ b : Fin n → Bool, (MvPolynomial.finSuccEquiv F n p).map (MvPolynomial.eval (boolPt b))

/-- `p` with variable `0` fixed to `x`. -/
noncomputable def fix {n : Nat} (p : MvPolynomial (Fin (n + 1)) F) (x : F) :
    MvPolynomial (Fin n) F :=
  (MvPolynomial.finSuccEquiv F n p).eval (MvPolynomial.C x)

theorem eval_fix {n : Nat} (p : MvPolynomial (Fin (n + 1)) F) (x : F) (s : Fin n → F) :
    MvPolynomial.eval s (fix p x) = MvPolynomial.eval (Fin.cons x s) p := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', fix, eval_map, ← eval₂_hom, MvPolynomial.eval_C]

theorem eval_first {n : Nat} (p : MvPolynomial (Fin (n + 1)) F) (x : F) :
    (first p).eval x = ∑ b : Fin n → Bool, MvPolynomial.eval (Fin.cons x (boolPt b)) p := by
  simp [first, eval_finsetSum, MvPolynomial.eval_eq_eval_mv_eval']

theorem boolPt_cons {n : Nat} (c : Bool) (b : Fin n → Bool) :
    (boolPt (Fin.cons c b : Fin (n + 1) → Bool) : Fin (n + 1) → F) =
      Fin.cons (if c then 1 else 0) (boolPt b) := by
  funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [boolPt]

theorem cube_succ {n : Nat} (p : MvPolynomial (Fin (n + 1)) F) :
    cube p = (first p).eval 0 + (first p).eval 1 := by
  rw [cube, eval_first, eval_first, ← sum_add_distrib,
    ← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp [Fin.consEquiv, boolPt_cons, sum_add_distrib]

theorem cube_fix {n : Nat} (p : MvPolynomial (Fin (n + 1)) F) (x : F) :
    cube (fix p x) = (first p).eval x := by
  simp [cube, eval_fix, eval_first]

theorem natDegree_first {n : Nat} (p : MvPolynomial (Fin (n + 1)) F) :
    (first p).natDegree ≤ p.degreeOf 0 := by
  rw [← MvPolynomial.natDegree_finSuccEquiv]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_map_le

theorem degreeOf_fix {n : Nat} (p : MvPolynomial (Fin (n + 1)) F) (x : F) (j : Fin n) :
    (fix p x).degreeOf j ≤ p.degreeOf j.succ := by
  rw [fix, eval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [← map_pow, MvPolynomial.degreeOf_C, add_zero]
  exact MvPolynomial.degreeOf_coeff_finSuccEquiv p j k

/-- The coefficients of `q` up to degree `d`. -/
noncomputable def coeffs (q : F[X]) (d : Nat) : List F := List.ofFn fun k : Fin (d + 1) => q.coeff k

theorem listPoly_coeffs {q : F[X]} {d : Nat} (h : q.natDegree ≤ d) : listPoly (coeffs q d) = q := by
  ext k
  rw [coeff_listPoly, coeffs, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hk : k < d + 1
  · simp [hk]
  · simp only [hk, dite_false, Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The honest rounds of the sum-check for `p` at the challenges `r`. -/
noncomputable def honest (d : Nat) : (n : Nat) → MvPolynomial (Fin (n + 1)) F →
    (Fin (n + 1) → F) → List (Round F)
  | 0, p, r => [⟨coeffs (first p) d, r 0⟩]
  | n + 1, p, r => ⟨coeffs (first p) d, r 0⟩ :: honest d n (fix p (r 0)) (Fin.tail r)

theorem honest_passes (d : Nat) : ∀ (n : Nat) (p : MvPolynomial (Fin (n + 1)) F),
    (∀ i, p.degreeOf i ≤ d) → ∀ r, RoundEquations (MvPolynomial.eval r p) (cube p) (honest d n p r)
  | 0, p, deg, r => by
    have hp := listPoly_coeffs ((natDegree_first p).trans (deg 0)) (d := d)
    refine ⟨by rw [powers_zero_eq, powers_zero_eq, hp, cube_succ], ?_⟩
    show powers (r 0) 0 _ = _
    rw [powers_zero_eq, hp, eval_first, Fintype.sum_unique]
    exact congrArg (fun v => MvPolynomial.eval v p)
      (funext fun j => Fin.cases rfl (fun j => j.elim0) j)
  | n + 1, p, deg, r => by
    have hp := listPoly_coeffs ((natDegree_first p).trans (deg 0)) (d := d)
    refine ⟨by rw [powers_zero_eq, powers_zero_eq, hp, cube_succ], ?_⟩
    have := honest_passes d n (fix p (r 0)) (fun j => (degreeOf_fix p _ j).trans (deg _))
      (Fin.tail r)
    rw [eval_fix, Fin.cons_self_tail, cube_fix] at this
    rwa [powers_zero_eq, hp]

theorem honest_length (d : Nat) : ∀ (n : Nat) (p : MvPolynomial (Fin (n + 1)) F) r,
    (honest d n p r).length = n + 1
  | 0, _, _ => rfl
  | n + 1, p, r => by simp [honest, honest_length d n]

theorem honest_alpha (d : Nat) : ∀ (n : Nat) (p : MvPolynomial (Fin (n + 1)) F) r (i : Nat)
    (h : i < (honest d n p r).length),
    ((honest d n p r)[i]'h).alpha = r ⟨i, by rw [honest_length] at h; exact h⟩
  | 0, _, _, 0, _ => rfl
  | n + 1, p, r, 0, _ => rfl
  | n + 1, p, r, i + 1, h => by
    simp only [honest, List.getElem_cons_succ]
    rw [honest_alpha d n]; rfl
  | 0, _, _, i + 1, h => by simp [honest] at h

/-- The round-`i` honest message as a function of the challenges. -/
noncomputable def hon (d n : Nat) (p : MvPolynomial (Fin (n + 1)) F) (i : Fin (n + 1))
    (r : Fin (n + 1) → F) : List F :=
  (((honest d n p r)[i.val]?).map Round.coeffs).getD []

theorem honest_ofFn (d n : Nat) (p : MvPolynomial (Fin (n + 1)) F) (r : Fin (n + 1) → F) :
    honest d n p r = List.ofFn fun i => (⟨hon d n p i r, r i⟩ : Round F) := by
  apply List.ext_getElem (by simp [honest_length])
  intro i h₁ h₂
  have hi : i < n + 1 := by rwa [honest_length] at h₁
  rw [List.getElem_ofFn]
  have e1 : ((honest d n p r)[i]'h₁).coeffs = hon d n p ⟨i, hi⟩ r := by
    simp [hon, List.getElem?_eq_getElem h₁]
  have e2 := honest_alpha d n p r i h₁
  revert e1 e2
  cases (honest d n p r)[i]'h₁
  intro e1 e2
  simp only at e1 e2; rw [e1, e2]

theorem hon_indep (d : Nat) : ∀ (n : Nat) (p : MvPolynomial (Fin (n + 1)) F) (i : Fin (n + 1))
    (r : Fin (n + 1) → F) (x : F), hon d n p i (Function.update r i x) = hon d n p i r
  | 0, p, i, r, x => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp [hon, honest]
  | n + 1, p, i, r, x => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hon, honest]
    · have ih := hon_indep d n (fix p (r 0)) j (Fin.tail r) x
      simp only [hon, honest, Fin.val_succ, List.getElem?_cons_succ] at ih ⊢
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.tail_update_succ]
      exact ih

theorem hon_length (d n : Nat) (p : MvPolynomial (Fin (n + 1)) F) (i : Fin (n + 1))
    (r : Fin (n + 1) → F) : (hon d n p i r).length ≤ d + 1 := by
  have h : i.val < (honest d n p r).length := by rw [honest_length]; exact i.isLt
  have e := honest_ofFn d n p r
  simp only [hon, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
  suffices ∀ m : Nat, ∀ (n : Nat) (p : MvPolynomial (Fin (n + 1)) F) r (h : m < (honest d n p r).length),
      ((honest d n p r)[m]'h).coeffs.length = d + 1 by rw [this]
  intro m
  induction m with
  | zero => intro n p r h; cases n <;> simp [honest, coeffs]
  | succ m ih =>
    intro n p r h
    cases n with
    | zero => simp [honest] at h
    | succ n => simp only [honest, List.getElem_cons_succ]; exact ih _ _ _ _

variable [Fintype F] [DecidableEq F]

open scoped Classical in
/-- **Sum-check soundness for a polynomial.** Let `p` have individual degree at most `d`. Every
    prover whose round-`i` message has at most `d + 1` coefficients and does not depend on
    challenge `i` passes `RoundEquations` with a wrong claimed sum and final value `p(r)` on at
    most `(n + 1) * d * |F| ^ n` challenge vectors. -/
theorem sumcheck_poly (n d : Nat) (p : MvPolynomial (Fin (n + 1)) F) (deg : ∀ i, p.degreeOf i ≤ d)
    (msg : Fin (n + 1) → (Fin (n + 1) → F) → List F)
    (indep : ∀ i r x, msg i (Function.update r i x) = msg i r)
    (len : ∀ i r, (msg i r).length ≤ d + 1) (claim : F) (wrong : claim ≠ cube p) :
    #{r | RoundEquations (MvPolynomial.eval r p) claim
      (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))} ≤ (n + 1) * d * Fintype.card F ^ n :=
  sumcheck_count n d msg (hon d n p) (fun r => MvPolynomial.eval r p) (cube p) claim indep
    (hon_indep d n p) len (hon_length d n p)
    (fun r => by rw [← honest_ofFn]; exact honest_passes d n p deg r) wrong

open scoped Classical in
/-- **The folding form.** For multilinear `f` and `w`, the product has individual degree 2. -/
theorem sumcheck_product (n : Nat) (f w : MvPolynomial (Fin (n + 1)) F)
    (hf : ∀ i, f.degreeOf i ≤ 1) (hw : ∀ i, w.degreeOf i ≤ 1)
    (msg : Fin (n + 1) → (Fin (n + 1) → F) → List F)
    (indep : ∀ i r x, msg i (Function.update r i x) = msg i r)
    (len : ∀ i r, (msg i r).length ≤ 3) (claim : F) (wrong : claim ≠ cube (f * w)) :
    #{r | RoundEquations (MvPolynomial.eval r (f * w)) claim
      (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))} ≤ (n + 1) * 2 * Fintype.card F ^ n :=
  sumcheck_poly n 2 (f * w) (fun i => (MvPolynomial.degreeOf_mul_le i f w).trans
    (by have := hf i; have := hw i; omega)) msg indep len claim wrong

open scoped Classical in
/-- **The zerocheck form.** The rounds of `SkipSumcheck` after the skip round have five
    coefficients, so individual degree 4: an equality factor of degree 1 times a constraint of
    degree 3. -/
theorem sumcheck_zerocheck (n : Nat) (eq c : MvPolynomial (Fin (n + 1)) F)
    (heq : ∀ i, eq.degreeOf i ≤ 1) (hc : ∀ i, c.degreeOf i ≤ 3)
    (msg : Fin (n + 1) → (Fin (n + 1) → F) → List F)
    (indep : ∀ i r x, msg i (Function.update r i x) = msg i r)
    (len : ∀ i r, (msg i r).length ≤ 5) (claim : F) (wrong : claim ≠ cube (eq * c)) :
    #{r | RoundEquations (MvPolynomial.eval r (eq * c)) claim
      (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))} ≤ (n + 1) * 4 * Fintype.card F ^ n :=
  sumcheck_poly n 4 (eq * c) (fun i => (MvPolynomial.degreeOf_mul_le i eq c).trans
    (by have := heq i; have := hc i; omega)) msg indep len claim wrong

/-! ## Cases -/

/-- The honest prover for `X 0` over `ZMod 3` passes from the cube sum `1`. -/
example (r : Fin 1 → ZMod 3) :
    RoundEquations (MvPolynomial.eval r (MvPolynomial.X (0 : Fin 1)))
      (cube (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 3)))
      (honest 1 0 (MvPolynomial.X (0 : Fin 1)) r) :=
  honest_passes 1 0 _ (fun i => by rw [MvPolynomial.degreeOf_X]; split_ifs <;> simp) r

/-- A claimed sum other than the cube sum is rejected by the honest prover's first check. -/
example : cube (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 3)) = 1 := by
  simp [cube, boolPt]
  decide

end Composition.Ziren.Soundness
