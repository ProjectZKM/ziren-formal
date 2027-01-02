import Composition.Ziren.Soundness.Rounds

/-! # The bad set of a round-by-round argument

`rounds_count` in `Rounds.lean` counts the challenge vectors on which a run from a false
claim accepts. This file names the set that it counts through: the vectors on which some
step turns a false claim into a true one (`Protocol.Bad`). Its size has the same bound
(`bad_count`), and a run that accepts off it starts from a true claim (`true_of_good`). -/
namespace Composition.Ziren.Soundness
open Finset

variable {F σ M : Type}

/-- Every state reached after `s` steps is false. -/
def Protocol.Doomed [Zero F] (P : Protocol F σ M) (prover : List F → M) (σ₀ : σ) (r : ℕ → F)
    (s : ℕ) : Prop :=
  ∀ st, P.run prover σ₀ r s = some st → P.wrong st

/-- The bad set: some step `s < K` leaves a false claim and reaches a true one. -/
def Protocol.Bad [Zero F] (P : Protocol F σ M) (prover : List F → M) (σ₀ : σ) (K : ℕ)
    (r : Fin K → F) : Prop :=
  ∃ s < K, P.Doomed prover σ₀ (seq r) s ∧ ¬ P.Doomed prover σ₀ (seq r) (s + 1)

variable [Fintype F] [DecidableEq F] [Zero F]

/-- A run that accepts off the bad set starts from a true claim. -/
theorem true_of_good (P : Protocol F σ M) (prover : List F → M) (σ₀ : σ) (K : ℕ)
    (accept : σ → Prop) (inv0 : P.inv 0 σ₀)
    (invStep : ∀ s st m x st', P.inv s st → P.step s st m x = some st' → P.inv (s + 1) st')
    (final : ∀ st, P.inv K st → accept st → ¬ P.wrong st) (r : Fin K → F)
    (acc : ∃ st, P.run prover σ₀ (seq r) K = some st ∧ accept st)
    (good : ¬ P.Bad prover σ₀ K r) : ¬ P.wrong σ₀ := by
  intro start
  obtain ⟨st, hst, a⟩ := acc
  have h0 : P.Doomed prover σ₀ (seq r) 0 := fun st h => by simp [Protocol.run] at h; exact h ▸ start
  have hK : ¬ P.Doomed prover σ₀ (seq r) K := fun h =>
    final st (P.run_inv prover σ₀ _ inv0 invStep K st hst) a (h st hst)
  obtain ⟨s, hs, h⟩ := exists_switch (P.Doomed prover σ₀ (seq r)) K h0 hK
  exact good ⟨s, hs, h⟩

open scoped Classical in
/-- **The size of the bad set.** If step `s` turns a false state into a true one for at most
`e s` challenges, the bad set has at most `(Σ_{s<K} e s) · |F| ^ (K - 1)` vectors. -/
theorem bad_count (P : Protocol F σ M) (prover : List F → M) (σ₀ : σ) (K : ℕ) (e : ℕ → ℕ)
    (inv0 : P.inv 0 σ₀)
    (invStep : ∀ s st m x st', P.inv s st → P.step s st m x = some st' → P.inv (s + 1) st')
    (round : ∀ s < K, ∀ st m, P.inv s st → P.wrong st →
      #{x | ∃ st', P.step s st m x = some st' ∧ ¬ P.wrong st'} ≤ e s) :
    #{r : Fin K → F | P.Bad prover σ₀ K r} ≤ (∑ s ∈ range K, e s) * Fintype.card F ^ (K - 1) := by
  let doomed : (Fin K → F) → ℕ → Prop := fun r s => P.Doomed prover σ₀ (seq r) s
  let B : ℕ → Finset (Fin K → F) := fun s => univ.filter fun r => doomed r s ∧ ¬ doomed r (s + 1)
  have sub : (univ.filter fun r : Fin K → F => P.Bad prover σ₀ K r) ⊆ (range K).biUnion B := by
    intro r hr
    obtain ⟨s, hs, h⟩ := (mem_filter.mp hr).2
    exact mem_biUnion.mpr ⟨s, mem_range.mpr hs, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have each : ∀ s ∈ range K, #(B s) ≤ e s * Fintype.card F ^ (K - 1) := by
    intro s hs
    have hs := mem_range.mp hs
    refine (card_le_card fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩).trans
      (card_line_le ⟨s, hs⟩ (fun r => doomed r s ∧ ¬ doomed r (s + 1)) (e s) fun r => ?_)
    have pre : ∀ x, ∀ j < s, seq (Function.update r ⟨s, hs⟩ x) j = seq r j := by
      intro x j hj
      simp only [seq, show j < K by omega, dite_true]
      rw [Function.update_of_ne (by intro h; simp [Fin.ext_iff] at h; omega)]
    have at_s : ∀ x, seq (Function.update r ⟨s, hs⟩ x) s = x := by intro x; simp [seq, hs]
    cases hrun : P.run prover σ₀ (seq r) s with
    | none =>
      have : ∀ x, ¬ (doomed (Function.update r ⟨s, hs⟩ x) s ∧
          ¬ doomed (Function.update r ⟨s, hs⟩ x) (s + 1)) := by
        rintro x ⟨-, h⟩
        apply h
        intro st hst
        simp only [Protocol.run] at hst
        rw [P.run_congr prover σ₀ s _ (seq r) (pre x), hrun] at hst
        simp at hst
      simp [this]
    | some st =>
      have hrun' : ∀ x, P.run prover σ₀ (seq (Function.update r ⟨s, hs⟩ x)) s = some st := by
        intro x; rw [P.run_congr prover σ₀ s _ (seq r) (pre x), hrun]
      by_cases hw : P.wrong st
      · let m := prover ((List.range s).map (seq r))
        calc _ ≤ #{x | ∃ st', P.step s st m x = some st' ∧ ¬ P.wrong st'} := by
              apply card_le_card
              intro x hx
              obtain ⟨-, hnd⟩ := (mem_filter.mp hx).2
              have hm : (List.range s).map (seq (Function.update r ⟨s, hs⟩ x)) =
                  (List.range s).map (seq r) :=
                List.map_congr_left fun j hj => pre x j (by simpa using hj)
              simp only [mem_filter, mem_univ, true_and]
              simp only [doomed, Protocol.Doomed, Protocol.run, hrun', hm, at_s, Option.bind_some,
                not_forall] at hnd
              obtain ⟨st', h1, h2⟩ := hnd
              exact ⟨st', h1, h2⟩
          _ ≤ e s := round s hs st m (P.run_inv prover σ₀ _ inv0 invStep s st hrun) hw
      · have : ∀ x, ¬ doomed (Function.update r ⟨s, hs⟩ x) s := fun x hd => hw (hd st (hrun' x))
        simp [this]
  calc _ ≤ #((range K).biUnion B) := card_le_card sub
    _ ≤ ∑ s ∈ range K, #(B s) := card_biUnion_le
    _ ≤ ∑ s ∈ range K, e s * Fintype.card F ^ (K - 1) := sum_le_sum each
    _ = _ := by rw [sum_mul]

end Composition.Ziren.Soundness
