module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Sumcheck
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting lemmas for the soundness bounds

Coefficient lists as polynomials, root counts, and the count of challenge vectors on which a
polynomial that does not depend on its own coordinate vanishes at that coordinate.
-/

@[expose] public section
open Polynomial Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren

variable {F : Type} [Field F]

/-- The polynomial with coefficient list `cs`, lowest degree first. -/
noncomputable def listPoly : List F → F[X]
  | [] => 0
  | c :: cs => C c + X * listPoly cs

theorem powers_eq (x : F) : ∀ (d : Nat) (cs : List F), powers x d cs = x ^ d * (listPoly cs).eval x
  | _, [] => by simp [powers, listPoly]
  | d, c :: cs => by
    simp only [powers, listPoly, eval_add, eval_C, eval_mul, eval_X, powers_eq x (d + 1) cs]
    ring

theorem powers_zero_eq (x : F) (cs : List F) : powers x 0 cs = (listPoly cs).eval x := by
  simp [powers_eq]

theorem coeff_listPoly : ∀ (cs : List F) (k : Nat), (listPoly cs).coeff k = cs.getD k 0
  | [], k => by simp [listPoly]
  | c :: cs, 0 => by simp [listPoly]
  | c :: cs, k + 1 => by simp [listPoly, coeff_X_mul, coeff_listPoly cs k]

theorem natDegree_listPoly (cs : List F) : (listPoly cs).natDegree ≤ cs.length - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_listPoly]
  have : cs.length ≤ k := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

variable [Fintype F] [DecidableEq F]

/-- A nonzero polynomial vanishes on at most `natDegree` points. -/
theorem card_roots_le {p : F[X]} (hp : p ≠ 0) :
    #{x | p.eval x = 0} ≤ p.natDegree := by
  calc #{x | p.eval x = 0} ≤ p.roots.toFinset.card := by
        apply card_le_card; intro x; simp [mem_roots hp]
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p

/-- If `g r` does not depend on coordinate `i` and has degree at most `d`, then at most
    `d * |F| ^ (N - 1)` vectors `r` have `g r ≠ 0` and `g r` vanishing at `r i`. -/
theorem card_vanish_le {N : Nat} (i : Fin N) (d : Nat) (g : (Fin N → F) → F[X])
    (indep : ∀ r x, g (Function.update r i x) = g r) (deg : ∀ r, (g r).natDegree ≤ d) :
    #{r | g r ≠ 0 ∧ (g r).eval (r i) = 0} ≤ d * Fintype.card F ^ (N - 1) := by
  classical
  set s := (univ : Finset (Fin N → F)).filter fun r => g r ≠ 0 ∧ (g r).eval (r i) = 0
  let π : (Fin N → F) → ({j // j ≠ i} → F) := fun r j => r j
  have fiber : ∀ a ∈ s.image π, #{r ∈ s | π r = a} ≤ d := by
    intro a ha
    obtain ⟨r0, hr0, -⟩ := mem_image.mp ha
    have same : ∀ r ∈ s, π r = a → ∀ r' ∈ s, π r' = a → r' = Function.update r i (r' i) := by
      intro r _ hr r' _ hr'
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        have := congrFun (hr.trans hr'.symm) ⟨j, hj⟩
        exact this.symm
    by_cases hne : ∃ r ∈ s, π r = a
    · obtain ⟨r, hrs, hra⟩ := hne
      have hg : g r ≠ 0 := (mem_filter.mp hrs).2.1
      calc #{r ∈ s | π r = a} ≤ #{x | (g r).eval x = 0} := by
            apply card_le_card_of_injOn (fun r' => r' i)
            · intro r' hr'
              have hr' := mem_filter.mp hr'
              have e := same r hrs hra r' hr'.1 hr'.2
              have := (mem_filter.mp hr'.1).2.2
              simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
              rw [e, indep, Function.update_self] at this; exact this
            · intro r₁ h₁ r₂ h₂ h
              have h₁ := mem_filter.mp h₁; have h₂ := mem_filter.mp h₂
              rw [same r hrs hra r₁ h₁.1 h₁.2, same r hrs hra r₂ h₂.1 h₂.2]
              simp only at h; rw [h]
        _ ≤ (g r).natDegree := card_roots_le hg
        _ ≤ d := deg r
    · push Not at hne
      rw [filter_false_of_mem (fun r hr => hne r hr)]; simp
  calc #s ≤ d * #(s.image π) := card_le_mul_card_image s d fiber
    _ ≤ d * Fintype.card ({j // j ≠ i} → F) := by gcongr; exact card_le_univ _
    _ = d * Fintype.card F ^ (N - 1) := by
      rw [Fintype.card_fun]; congr 2; simp [Fintype.card_subtype_compl]

end Composition.Ziren.Soundness
