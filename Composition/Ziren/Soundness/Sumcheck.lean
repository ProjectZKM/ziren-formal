module

public import Composition.Ziren.Soundness.Count
public import Mathlib.Algebra.Field.ZMod

/-!
# Soundness of the sum-check rounds

`RoundEquations` (`Spec/Sumcheck.lean`) is the check that the recursive verifier applies to a
sum-check transcript. This file bounds the number of challenge vectors on which a prover with a
wrong claimed sum passes it. The bound is for the interactive protocol with uniform challenges.
The prover may choose every message as an arbitrary function of the challenges, except the
challenge of that round itself (`indep`). This covers every adaptive prover.

The truth is given by an honest transcript. For every challenge vector, honest messages of
degree at most `d` pass `RoundEquations` from the true sum to the true final evaluation. For a
polynomial `g` of individual degree `d`, the standard partial sums of `g` are such messages.
That instantiation is not proved here.
-/

@[expose] public section
open Polynomial Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren

variable {F : Type} [Field F]

theorem sum01 (cs : List F) :
    powers 0 0 cs + powers 1 0 cs = (listPoly cs).eval 0 + (listPoly cs).eval 1 := by
  simp [powers_zero_eq]

/-- Two transcripts with the same challenges that pass from different sums to the same final
    value differ at some round where the two messages agree at the challenge. -/
theorem rounds_disagree (y : F) : ∀ (rs hs : List (Round F)) (claim t : F),
    RoundEquations y claim rs → RoundEquations y t hs → rs.map Round.alpha = hs.map Round.alpha →
    claim ≠ t → ∃ (i : Nat) (a b : Round F), rs[i]? = some a ∧ hs[i]? = some b ∧
      listPoly a.coeffs ≠ listPoly b.coeffs ∧
      (listPoly a.coeffs).eval a.alpha = (listPoly b.coeffs).eval a.alpha
  | [], [], _, _, h₁, h₂, _, ne => absurd (h₁.trans h₂.symm) ne
  | [], _ :: _, _, _, _, _, al, _ => by simp at al
  | _ :: _, [], _, _, _, _, al, _ => by simp at al
  | r :: rs, s :: hs, claim, t, ⟨c₁, h₁⟩, ⟨c₂, h₂⟩, al, ne => by
    simp only [List.map_cons, List.cons.injEq] at al
    by_cases ev : (listPoly r.coeffs).eval r.alpha = (listPoly s.coeffs).eval r.alpha
    · refine ⟨0, r, s, rfl, rfl, fun hp => ne ?_, ev⟩
      rw [← c₁, ← c₂, sum01, sum01, hp]
    · rw [← al.1] at h₂
      obtain ⟨i, a, b, ha, hb, d, e⟩ := rounds_disagree y rs hs (powers r.alpha 0 r.coeffs)
        (powers r.alpha 0 s.coeffs) h₁ h₂ al.2 (by rw [powers_zero_eq, powers_zero_eq]; exact ev)
      exact ⟨i + 1, a, b, by simpa using ha, by simpa using hb, d, e⟩

variable [Fintype F] [DecidableEq F]

open scoped Classical in
/-- **Sum-check soundness.** Fix a wrong claimed sum. Every prover whose round-`i` message has at
    most `d + 1` coefficients and does not depend on challenge `i` passes the `n + 1` round checks
    and the final evaluation on at most `(n + 1) * d * |F| ^ n` of the `|F| ^ (n + 1)`
    challenge vectors. The probability is at most `(n + 1) * d / |F|`. -/
theorem sumcheck_count (n d : Nat) (msg hon : Fin (n + 1) → (Fin (n + 1) → F) → List F)
    (final : (Fin (n + 1) → F) → F) (truth claim : F)
    (indep : ∀ i r x, msg i (Function.update r i x) = msg i r)
    (indepH : ∀ i r x, hon i (Function.update r i x) = hon i r)
    (len : ∀ i r, (msg i r).length ≤ d + 1) (lenH : ∀ i r, (hon i r).length ≤ d + 1)
    (honest : ∀ r, RoundEquations (final r) truth (List.ofFn fun i => ⟨hon i r, r i⟩))
    (wrong : claim ≠ truth) :
    #{r | RoundEquations (final r) claim (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))} ≤
      (n + 1) * d * Fintype.card F ^ n := by
  classical
  let D : Fin (n + 1) → (Fin (n + 1) → F) → F[X] := fun i r =>
    listPoly (msg i r) - listPoly (hon i r)
  have sub : (univ.filter fun r => RoundEquations (final r) claim
      (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))) ⊆
      univ.biUnion fun i => univ.filter fun r => D i r ≠ 0 ∧ (D i r).eval (r i) = 0 := by
    intro r hr
    have hr := (mem_filter.mp hr).2
    obtain ⟨i, a, b, ha, hb, ne, ev⟩ := rounds_disagree _ _ _ _ _ hr (honest r)
      (by simp [List.map_ofFn, Function.comp_def]) wrong
    rw [List.getElem?_ofFn] at ha hb
    simp only [Option.dite_none_right_eq_some, Option.some.injEq] at ha hb
    obtain ⟨hi, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    exact ⟨⟨i, hi⟩, sub_ne_zero.mpr ne, by simp [D, eval_sub, ev]⟩
  calc _ ≤ _ := card_le_card sub
    _ ≤ ∑ i : Fin (n + 1), #{r | D i r ≠ 0 ∧ (D i r).eval (r i) = 0} := card_biUnion_le
    _ ≤ ∑ _i : Fin (n + 1), d * Fintype.card F ^ n := by
      gcongr with i
      exact card_vanish_le i d (D i) (fun r x => by simp [D, indep, indepH]) fun r =>
        (natDegree_sub_le _ _).trans (max_le
          ((natDegree_listPoly _).trans (by have := len i r; omega))
          ((natDegree_listPoly _).trans (by have := lenH i r; omega)))
    _ = (n + 1) * d * Fintype.card F ^ n := by simp [mul_assoc]

open scoped Classical in
/-- **Over the KoalaBear quintic extension.** With at most 32 rounds of degree 2, which covers
    the three-coefficient WHIR and zerocheck messages, a wrong sum passes on less than a
    `2 ^ -148` fraction of challenge vectors. -/
theorem sumcheck_quintic (n : Nat) (rounds : n + 1 ≤ 32) (card : Fintype.card F = 2130706433 ^ 5)
    (msg hon : Fin (n + 1) → (Fin (n + 1) → F) → List F)
    (final : (Fin (n + 1) → F) → F) (truth claim : F)
    (indep : ∀ i r x, msg i (Function.update r i x) = msg i r)
    (indepH : ∀ i r x, hon i (Function.update r i x) = hon i r)
    (len : ∀ i r, (msg i r).length ≤ 3) (lenH : ∀ i r, (hon i r).length ≤ 3)
    (honest : ∀ r, RoundEquations (final r) truth (List.ofFn fun i => ⟨hon i r, r i⟩))
    (wrong : claim ≠ truth) :
    #{r | RoundEquations (final r) claim (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))} *
      2 ^ 148 < Fintype.card F ^ (n + 1) := by
  have h := sumcheck_count n 2 msg hon final truth claim indep indepH len lenH honest wrong
  have big : 64 * 2 ^ 148 < Fintype.card F := by rw [card]; decide
  have pos : 0 < Fintype.card F ^ n := pow_pos Fintype.card_pos n
  calc _ ≤ (n + 1) * 2 * Fintype.card F ^ n * 2 ^ 148 := Nat.mul_le_mul_right _ h
    _ ≤ 64 * Fintype.card F ^ n * 2 ^ 148 := by gcongr; omega
    _ = Fintype.card F ^ n * (64 * 2 ^ 148) := by ring
    _ < Fintype.card F ^ n * Fintype.card F := Nat.mul_lt_mul_of_pos_left big pos
    _ = Fintype.card F ^ (n + 1) := by ring

/-! ## Cases -/

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The honest hypothesis is satisfiable: over `ZMod 3` the constant message `1` passes from the
    sum `2` to the final value `1` on every challenge. -/
example : ∀ r : Fin 1 → ZMod 3, RoundEquations (1 : ZMod 3) 2 [⟨[1], r 0⟩] := by
  intro r; generalize r 0 = x; revert x; simp only [RoundEquations, powers]; decide

/-- Without `indep` the bound fails. A prover that sees its own challenge sends `[r, 1]` and
    passes the wrong sum `1` for the true sum `0` on both challenges of `ZMod 2`, while the bound
    with `d = 1` allows one. -/
example : ∀ r : Fin 1 → ZMod 2, RoundEquations (0 : ZMod 2) 1 [⟨[r 0, 1], r 0⟩] := by
  intro r; generalize r 0 = x; revert x; simp only [RoundEquations, powers]; decide

end Composition.Ziren.Soundness
