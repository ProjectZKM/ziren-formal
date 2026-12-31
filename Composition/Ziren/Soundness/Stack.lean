module

public import Composition.Ziren.Soundness.Count
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Stack

/-!
# Soundness of the stacked layer

`Stacked` (`Spec/Stack.lean`) splits the stacked point `q = p ++ samples` in two. The first
`height` coordinates go to the batch opening, and the stripe values are then combined
multilinearly at the remaining coordinates. The check is
`multilinear padded batch = value * Π (1 - e)`, where `e` are the `k = height - p.length`
extra sampled coordinates that pad the claim point `p` up to the stripe height.

* **Deterministic part.** Assume the batch opening is correct, so each stripe value is the true
  multilinear evaluation at `q.take height`. Assume also that the stacked polynomial is zero off
  the subcube where the extra coordinates are `0`. Then the left side equals `V * Π (1 - e)`
  for the true evaluation `V` (hypothesis `truth`). There is no error in this step. With `k = 0`
  there is no randomness, and a false `value` is never accepted (`stacked_exact`).
* **Randomized part.** With `k > 0`, a false `value` passes exactly when some extra coordinate
  is `1`. That happens for at most `k * |F| ^ (k - 1)` of the `|F| ^ k` extra vectors, a
  probability of at most `k / |F|`.

The batch opening is assumed correct here. Its soundness is the WHIR opening.
-/

@[expose] public section
open Polynomial Finset

namespace Composition.Ziren.Soundness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
theorem prod_one_sub_eq_zero {k : Nat} (e : Fin k → F)
    (h : ((List.ofFn e).map (1 - ·)).prod = 0) : ∃ i, e i = 1 := by
  rw [List.prod_eq_zero_iff] at h
  simp only [List.mem_map, List.mem_ofFn] at h
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := h
  exact ⟨i, (sub_eq_zero.mp h).symm⟩

open scoped Classical in
/-- **Stacked soundness.** If the honest left side is `V * Π (1 - e)` and `value ≠ V`, at most
    `k * |F| ^ (k - 1)` extra vectors `e` pass the check of `Stacked`. -/
theorem stacked_count (k : Nat) (V value : F) (ne : value ≠ V) (T : (Fin k → F) → F)
    (truth : ∀ e, T e = V * ((List.ofFn e).map (1 - ·)).prod) :
    #{e | T e = value * ((List.ofFn e).map (1 - ·)).prod} ≤ k * Fintype.card F ^ (k - 1) := by
  have sub : (univ.filter fun e => T e = value * ((List.ofFn e).map (1 - ·)).prod) ⊆
      univ.biUnion fun i => univ.filter fun e : Fin k → F =>
        (X - C 1 : F[X]) ≠ 0 ∧ (X - C 1 : F[X]).eval (e i) = 0 := by
    intro e he
    have he := (mem_filter.mp he).2
    rw [truth] at he
    have : (value - V) * ((List.ofFn e).map (1 - ·)).prod = 0 := by rw [sub_mul, ← he, sub_self]
    obtain ⟨i, hi⟩ := prod_one_sub_eq_zero e
      ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne))
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    exact ⟨i, X_sub_C_ne_zero 1, by simp [hi]⟩
  calc _ ≤ _ := card_le_card sub
    _ ≤ ∑ i : Fin k, #{e : Fin k → F | (X - C 1 : F[X]) ≠ 0 ∧ (X - C 1 : F[X]).eval (e i) = 0} :=
      card_biUnion_le
    _ ≤ ∑ _i : Fin k, 1 * Fintype.card F ^ (k - 1) := by
      gcongr with i
      convert card_vanish_le i 1 (fun _ => X - C 1) (fun _ _ => rfl)
        (fun _ => (natDegree_X_sub_C (1 : F)).le)
    _ = k * Fintype.card F ^ (k - 1) := by simp

omit [Fintype F] [DecidableEq F] in
/-- With no extra coordinates the stacked check is deterministic. -/
theorem stacked_exact (V value : F) (T : (Fin 0 → F) → F)
    (truth : ∀ e, T e = V * ((List.ofFn e).map (1 - ·)).prod) (e : Fin 0 → F)
    (accept : T e = value * ((List.ofFn e).map (1 - ·)).prod) : value = V := by
  simpa [truth] using accept.symm

/-! ## Cases -/

/-- A false value passes when an extra coordinate is `1`, so the randomized bound is needed. -/
example (V value : F) : V * (([1] : List F).map (1 - ·)).prod =
    value * (([1] : List F).map (1 - ·)).prod := by simp

open scoped Classical in
/-- The hypotheses are satisfiable: the honest left side itself. -/
example (k : Nat) (V value : F) (ne : value ≠ V) :
    #{e : Fin k → F | V * ((List.ofFn e).map (1 - ·)).prod =
      value * ((List.ofFn e).map (1 - ·)).prod} ≤ k * Fintype.card F ^ (k - 1) :=
  stacked_count k V value ne _ fun _ => rfl

/-- `Stacked` checks exactly the equation the bound counts, with `extra` the extra samples. -/
example (ob : Spec.Ziren.Jagged.OpenBatches F) (roots : List (Spec.Ziren.Digest Spec.Ziren.Jagged.Base))
    (s : Spec.Ziren.Jagged.Stack F) (p : List F) (value : F)
    (h : Spec.Ziren.Jagged.Stacked ob roots s p value) :
    Spec.Ziren.Logup.multilinear
      (s.batches.flatten ++ List.replicate (2 ^ ((p ++ s.samples).drop s.height).length -
        s.batches.flatten.length) 0) ((p ++ s.samples).drop s.height) =
      value * ((s.samples.take (s.height - p.length)).map (1 - ·)).prod := h.2.1

end Composition.Ziren.Soundness
