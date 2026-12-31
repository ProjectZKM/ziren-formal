module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Basic

/-!
# The out-of-domain collision bound for multilinear samples

Ziren's OOD step (`Spec/Transcript.lean`, `layerEvents`) draws each sample as `rem` independent
field elements and reads the claimed evaluation of the committed multilinear polynomial there.
ArkLib's `OutOfDomainSample.CollisionBound` is the bound the WHIR soundness argument needs: two
distinct candidates in the list of codewords near the committed word must disagree on some
sample. This file proves that bound for multilinear points:

* two distinct polynomials of degree at most 1 in each of `m` variables agree on at most
  `m * |F| ^ (m - 1)` points, so with probability at most `m / |F|` (Schwartz–Zippel);
* over `s` independent samples and a list of `L` distinct candidates, some pair agrees on every
  sample for at most `choose L 2 * (m * |F| ^ (m - 1)) ^ s` sample vectors.

The bound is for uniform samples. That the list of candidates has size `L` is the list-decoding
bound and is not proved here.
-/

@[expose] public section
open Finset MvPolynomial

namespace Composition.Ziren.Soundness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open scoped Classical in
/-- **Two multilinear polynomials** that differ agree on at most `m * |F| ^ (m - 1)` points. -/
theorem multilinear_agree_count {m : Nat} (p q : MvPolynomial (Fin m) F) (ne : p ≠ q)
    (hp : ∀ i, p.degreeOf i ≤ 1) (hq : ∀ i, q.degreeOf i ≤ 1) :
    #{x | eval x p = eval x q} ≤ m * Fintype.card F ^ (m - 1) := by
  have hr : p - q ≠ 0 := sub_ne_zero.mpr ne
  have sz := schwartz_zippel_sum_degreeOf hr fun _ => (univ : Finset F)
  simp only [Fintype.piFinset_univ, card_univ, prod_const, Fintype.card_fin] at sz
  have deg : ∀ i, (p - q).degreeOf i ≤ 1 := fun i =>
    (degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
  have eqset : (univ.filter fun x : Fin m → F => eval x (p - q) = 0) =
      univ.filter fun x => eval x p = eval x q := by
    ext x; simp [sub_eq_zero]
  rw [eqset] at sz
  have sz' : ((#{x | eval x p = eval x q} : ℕ) : ℚ) / (Fintype.card F : ℚ) ^ m ≤
      ∑ i : Fin m, (((p - q).degreeOf i : ℕ) : ℚ) / Fintype.card F := by
    have := (NNRat.coe_le_coe).mpr sz
    have hs : ∀ f : Fin m → ℚ≥0, ((∑ i, f i : ℚ≥0) : ℚ) = ∑ i, (f i : ℚ) :=
      fun f => map_sum NNRat.coeHom f univ
    rw [hs] at this; simpa using this
  have hF : (0 : ℚ) < Fintype.card F := by
    have := Fintype.card_pos (α := F); exact_mod_cast this
  have sum : (∑ i : Fin m, (((p - q).degreeOf i : ℕ) : ℚ) / Fintype.card F) ≤
      m / Fintype.card F := by
    calc _ ≤ ∑ _i : Fin m, (1 : ℚ) / Fintype.card F :=
          Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (by exact_mod_cast deg i) hF.le
      _ = m / Fintype.card F := by simp [div_eq_mul_inv]
  have key := (div_le_iff₀ (pow_pos hF m)).mp (sz'.trans sum)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at key ⊢; exact_mod_cast key
  · have e : (m : ℚ) / Fintype.card F * (Fintype.card F : ℚ) ^ m =
        m * (Fintype.card F : ℚ) ^ (m - 1) := by
      rw [div_mul_eq_mul_div, div_eq_iff hF.ne', mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
    rw [e] at key
    exact_mod_cast key

open scoped Classical in
/-- **The OOD collision bound.** For `L` distinct candidates of degree at most 1 in each
    variable, some pair agrees on all `s` samples for at most
    `choose L 2 * (m * |F| ^ (m - 1)) ^ s` of the `|F| ^ (m * s)` sample vectors. -/
theorem ood_collision_count {m L s : Nat} (P : Fin L → MvPolynomial (Fin m) F)
    (inj : Function.Injective P) (ml : ∀ a i, (P a).degreeOf i ≤ 1) :
    #{z : Fin s → Fin m → F | ∃ a b, a ≠ b ∧ ∀ j, eval (z j) (P a) = eval (z j) (P b)} ≤
      L.choose 2 * (m * Fintype.card F ^ (m - 1)) ^ s := by
  let A : Finset (Fin L) → Finset (Fin m → F) := fun t =>
    univ.filter fun x => ∀ a ∈ t, ∀ b ∈ t, eval x (P a) = eval x (P b)
  have sub : (univ.filter fun z : Fin s → Fin m → F =>
      ∃ a b, a ≠ b ∧ ∀ j, eval (z j) (P a) = eval (z j) (P b)) ⊆
      (powersetCard 2 (univ : Finset (Fin L))).biUnion fun t => Fintype.piFinset fun _ => A t := by
    intro z hz
    obtain ⟨a, b, ab, h⟩ := (mem_filter.mp hz).2
    simp only [mem_biUnion, mem_powersetCard, Fintype.mem_piFinset]
    refine ⟨{a, b}, ⟨subset_univ _, card_pair ab⟩, fun j => ?_⟩
    simp only [A, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) <;> simp [h j]
  have each : ∀ t ∈ powersetCard 2 (univ : Finset (Fin L)),
      #(A t) ≤ m * Fintype.card F ^ (m - 1) := by
    intro t ht
    obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
    calc #(A {a, b}) ≤ #{x | eval x (P a) = eval x (P b)} := by
          apply card_le_card; intro x hx
          simp only [A, mem_filter, mem_univ, true_and] at hx ⊢
          exact hx a (by simp) b (by simp)
      _ ≤ _ := multilinear_agree_count _ _ (fun h => ab (inj h)) (ml a) (ml b)
  calc _ ≤ _ := card_le_card sub
    _ ≤ ∑ t ∈ powersetCard 2 (univ : Finset (Fin L)), #(Fintype.piFinset fun _ : Fin s => A t) :=
      card_biUnion_le
    _ ≤ ∑ _t ∈ powersetCard 2 (univ : Finset (Fin L)), (m * Fintype.card F ^ (m - 1)) ^ s := by
      gcongr with t ht
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left (each t ht) s
    _ = L.choose 2 * (m * Fintype.card F ^ (m - 1)) ^ s := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

open scoped Classical in
/-- **Over the KoalaBear quintic extension** with at most 32 remaining variables, each sample
    costs more than 149 bits: the bad sample vectors number at most
    `choose L 2 * |F| ^ (m * s) / 2 ^ (149 * s)`. -/
theorem ood_collision_quintic {m L s : Nat} (vars : m ≤ 32)
    (card : Fintype.card F = 2130706433 ^ 5) (P : Fin L → MvPolynomial (Fin m) F)
    (inj : Function.Injective P) (ml : ∀ a i, (P a).degreeOf i ≤ 1) :
    #{z : Fin s → Fin m → F | ∃ a b, a ≠ b ∧ ∀ j, eval (z j) (P a) = eval (z j) (P b)} *
      2 ^ (149 * s) ≤ L.choose 2 * Fintype.card F ^ (m * s) := by
  have h := ood_collision_count (s := s) P inj ml
  have one : m * Fintype.card F ^ (m - 1) * 2 ^ 149 ≤ Fintype.card F ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have big : 32 * 2 ^ 149 ≤ Fintype.card F := by rw [card]; decide
      calc m * Fintype.card F ^ (m - 1) * 2 ^ 149
          = Fintype.card F ^ (m - 1) * (m * 2 ^ 149) := by ring
        _ ≤ Fintype.card F ^ (m - 1) * Fintype.card F := by
          gcongr; exact (Nat.mul_le_mul_right _ vars).trans big
        _ = Fintype.card F ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  calc _ ≤ L.choose 2 * (m * Fintype.card F ^ (m - 1)) ^ s * 2 ^ (149 * s) :=
        Nat.mul_le_mul_right _ h
    _ = L.choose 2 * (m * Fintype.card F ^ (m - 1) * 2 ^ 149) ^ s := by
        rw [mul_pow, mul_pow, pow_mul]; ring
    _ ≤ L.choose 2 * (Fintype.card F ^ m) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left one s)
    _ = L.choose 2 * Fintype.card F ^ (m * s) := by rw [pow_mul]

/-! ## Cases -/

instance factTwoOod : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The hypotheses are satisfiable: `X 0` and `0` over `ZMod 2` differ and are multilinear. -/
example : (#{x : Fin 1 → ZMod 2 | eval x (X 0) = eval x (0 : MvPolynomial (Fin 1) (ZMod 2))} : ℕ) ≤
    1 * Fintype.card (ZMod 2) ^ 0 := by
  classical
  exact multilinear_agree_count _ _ (X_ne_zero 0) (fun i => by
    rw [degreeOf_X]; split_ifs <;> simp) (fun i => by simp)

/-- Without distinctness the count fails: `X 0` agrees with itself at both points of `ZMod 2`,
    more than the bound `1`. -/
example : ∀ x : Fin 1 → ZMod 2,
    eval x (X 0 : MvPolynomial (Fin 1) (ZMod 2)) = eval x (X 0) := fun _ => rfl

end Composition.Ziren.Soundness
