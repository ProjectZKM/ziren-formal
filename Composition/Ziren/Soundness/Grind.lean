module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Grinding against a query-bounded prover

The model is lazy sampling of a random function. The prover's `Q` fresh oracle queries receive
independent uniform answers `ω i : α`, so the probability space is `Fin Q → α`. Before query `i`
the prover has seen the other answers, and it picks a set `S i ω` of answers that would let it
win. The set may depend on every other coordinate of `ω`, but not on `ω i`; this is the only
constraint adaptivity imposes. A win at query `i` means `ω i ∈ S i ω`.

`adaptive_union`: if every such set has at most `m` elements, the prover wins at some query on at
most `Q · m · |α| ^ (Q - 1)` of the `|α| ^ Q` answer vectors, i.e. with probability at most
`Q · m / |α|`.

`grinding`: the answer of a query is a challenge `c : C` together with `w` bits of proof of work.
A win needs a challenge in a bad set of the round the query is aimed at, of size at most
`ε_r |C|`, and the `b_r` leading bits zero. Then `m ≤ max_r ε_r |C| 2 ^ (w - b_r)`, so the winning
probability is at most `Q · max_r (ε_r · 2 ^ (-b_r))`. This is the maximum over rounds, not the
sum, because each query is aimed at one round. Lazy sampling equals a uniform random function on
fresh queries, but that equality is the model and is not proved here.
-/

@[expose] public section

open Finset

namespace Composition.Ziren.Soundness.Grind

variable {α : Type} [Fintype α] [DecidableEq α]

/-- `S` does not look at coordinate `i` of the answers it is chosen from. -/
def Ignores {Q : ℕ} (S : Fin Q → (Fin Q → α) → Finset α) : Prop :=
  ∀ i ω ω', (∀ j, j ≠ i → ω j = ω' j) → S i ω = S i ω'

/-- The answers that win at one query. -/
theorem single_count {Q : ℕ} (S : Fin Q → (Fin Q → α) → Finset α) (hS : Ignores S) (m : ℕ)
    (hm : ∀ i ω, #(S i ω) ≤ m) (i : Fin Q) :
    #{ω : Fin Q → α | ω i ∈ S i ω} ≤ m * Fintype.card α ^ (Q - 1) := by
  classical
  -- Split off coordinate `i`.
  let e := Equiv.piSplitAt i (fun _ : Fin Q => α)
  have hα : Nonempty α ∨ IsEmpty α := (isEmpty_or_nonempty α).symm
  rcases hα with hα | hα
  · have key : ∀ ω : Fin Q → α, S i ω = S i (e.symm (Classical.arbitrary α, (e ω).2)) := by
      intro ω
      apply hS
      intro j hj
      simp [e, Equiv.piSplitAt, hj]
    calc #{ω : Fin Q → α | ω i ∈ S i ω}
        = #((univ : Finset ({j // j ≠ i} → α)).sigma fun r =>
            S i (e.symm (Classical.arbitrary α, r))) := by
          refine card_bij' (fun ω _ => ⟨(e ω).2, ω i⟩) (fun p _ => e.symm (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro ω hω
            simp only [mem_sigma, mem_univ, true_and]
            rw [mem_filter] at hω; rw [← key]; exact hω.2
          · intro p hp
            simp only [mem_sigma, mem_univ, true_and] at hp
            simp only [mem_filter, mem_univ, true_and]
            have h1 : (e.symm (p.2, p.1)) i = p.2 := by simp [e, Equiv.piSplitAt]
            rw [h1, key]
            simpa [e] using hp
          · intro ω _
            show e.symm (ω i, (e ω).2) = ω
            rw [show (ω i, (e ω).2) = e ω from rfl, e.symm_apply_apply]
          · intro p _; simp [e]
      _ = ∑ r : {j // j ≠ i} → α, #(S i (e.symm (Classical.arbitrary α, r))) := card_sigma _ _
      _ ≤ ∑ _r : {j // j ≠ i} → α, m := sum_le_sum fun r _ => hm _ _
      _ = m * Fintype.card α ^ (Q - 1) := by
          simp [Fintype.card_fun, Fintype.card_subtype_compl, mul_comm]
  · have : #{ω : Fin Q → α | ω i ∈ S i ω} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro ω; exact (IsEmpty.false (ω i)).elim
    omega

/-- **Adaptive union bound.** The prover wins at some query on at most `Q · m · |α| ^ (Q - 1)`
    answer vectors. -/
theorem adaptive_union {Q : ℕ} (S : Fin Q → (Fin Q → α) → Finset α) (hS : Ignores S) (m : ℕ)
    (hm : ∀ i ω, #(S i ω) ≤ m) :
    #{ω : Fin Q → α | ∃ i, ω i ∈ S i ω} ≤ Q * (m * Fintype.card α ^ (Q - 1)) := by
  classical
  calc #{ω : Fin Q → α | ∃ i, ω i ∈ S i ω}
      ≤ #((univ : Finset (Fin Q)).biUnion fun i => {ω : Fin Q → α | ω i ∈ S i ω}) := by
        apply card_le_card; intro ω hω
        obtain ⟨i, hi⟩ := (mem_filter.mp hω).2
        exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    _ ≤ ∑ i : Fin Q, #{ω : Fin Q → α | ω i ∈ S i ω} := card_biUnion_le
    _ ≤ ∑ _i : Fin Q, m * Fintype.card α ^ (Q - 1) :=
        sum_le_sum fun i _ => single_count S hS m hm i
    _ = _ := by simp

/-- **Grinding.** Answers are a challenge and `w` bits of work. A query aimed at round `r ω i`
    wins if its challenge is bad for that round and the work value is below `2 ^ (w - b r)`, i.e.
    its top `b r` bits are zero. If round `r` has at most `bad r` bad challenges and
    `bad r · 2 ^ (w - b r) ≤ m` for every round, the prover wins on at most
    `Q · m · (|C| 2 ^ w) ^ (Q - 1)` answer vectors. -/
theorem grinding {C ι : Type} [Fintype C] [DecidableEq C] {Q w : ℕ} (b : ι → ℕ)
    (Bad : ι → Finset C) (bad : ι → ℕ) (hbad : ∀ r, #(Bad r) ≤ bad r)
    (r : Fin Q → (Fin Q → C × Fin (2 ^ w)) → ι)
    (hr : ∀ i ω ω', (∀ j, j ≠ i → ω j = ω' j) → r i ω = r i ω') (m : ℕ)
    (hm : ∀ s, bad s * 2 ^ (w - b s) ≤ m) :
    #{ω : Fin Q → C × Fin (2 ^ w) |
        ∃ i, (ω i).1 ∈ Bad (r i ω) ∧ (ω i).2.val < 2 ^ (w - b (r i ω))} ≤
      Q * (m * Fintype.card (C × Fin (2 ^ w)) ^ (Q - 1)) := by
  classical
  let S : Fin Q → (Fin Q → C × Fin (2 ^ w)) → Finset (C × Fin (2 ^ w)) := fun i ω =>
    (Bad (r i ω)) ×ˢ (univ.filter fun v : Fin (2 ^ w) => v.val < 2 ^ (w - b (r i ω)))
  have hS : Ignores S := fun i ω ω' h => by simp only [S, hr i ω ω' h]
  have small : ∀ k : ℕ, #(univ.filter fun v : Fin (2 ^ w) => v.val < k) ≤ k := fun k => by
    calc _ ≤ #(range k) := card_le_card_of_injOn (fun v => v.val)
          (fun v hv => by simpa using (mem_filter.mp hv).2) (fun _ _ _ _ h => Fin.ext h)
      _ = k := card_range k
  have hm' : ∀ i ω, #(S i ω) ≤ m := fun i ω => by
    simp only [S, card_product]
    exact (Nat.mul_le_mul (hbad _) (small _)).trans (hm _)
  refine le_trans (card_le_card fun ω hω => ?_) (adaptive_union S hS m hm')
  obtain ⟨i, h1, h2⟩ := (mem_filter.mp hω).2
  exact mem_filter.mpr ⟨mem_univ _, i, mem_product.mpr ⟨h1, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩

end Composition.Ziren.Soundness.Grind
