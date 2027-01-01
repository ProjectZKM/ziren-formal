module

public import Composition.Ziren.Soundness.Count

/-!
# Round-by-round counting

A verifier that reads one challenge per step is a partial state machine. At step `s` it sees its
state, the prover's message and the challenge, and either rejects or moves to a new state. The
prover's message at step `s` is an arbitrary function of the first `s` challenges, so the prover
is adaptive. A predicate `wrong` marks the states whose claim is false.

`rounds_count` bounds the challenge vectors on which a run that starts in a wrong state ends in an
accepting state. The accepting states must not be wrong. Each step may turn a wrong state into a
right one for at most `e s` challenges, whatever the state and message. The bound is then
`(Σ e s) · |F| ^ (K - 1)` of the `|F| ^ K` vectors, a probability of `Σ e s / |F|` for uniform
challenges. It does not bound a prover that retries against a hash.
-/

@[expose] public section
open Finset

namespace Composition.Ziren.Soundness

variable {F σ M : Type}

/-- A verifier that reads one challenge per step. `inv s` is an invariant of the states reached
    after `s` steps. -/
structure Protocol (F σ M : Type) where
  step : ℕ → σ → M → F → Option σ
  wrong : σ → Prop
  inv : ℕ → σ → Prop

/-- The challenge vector read as a sequence, zero past its end. -/
def seq {K : ℕ} [Zero F] (r : Fin K → F) : ℕ → F := fun i => if h : i < K then r ⟨i, h⟩ else 0

/-- The state after the first `s` challenges. The prover sees the challenges read so far. -/
def Protocol.run (P : Protocol F σ M) (prover : List F → M) (σ₀ : σ) (r : ℕ → F) : ℕ → Option σ
  | 0 => some σ₀
  | s + 1 => (P.run prover σ₀ r s).bind fun st => P.step s st (prover ((List.range s).map r)) (r s)

theorem Protocol.run_congr (P : Protocol F σ M) (prover : List F → M) (σ₀ : σ) :
    ∀ (s : ℕ) (r r' : ℕ → F), (∀ j < s, r j = r' j) → P.run prover σ₀ r s = P.run prover σ₀ r' s
  | 0, _, _, _ => rfl
  | s + 1, r, r', h => by
    simp only [Protocol.run]
    rw [P.run_congr prover σ₀ s r r' fun j hj => h j (by omega), h s (by omega)]
    have : (List.range s).map r = (List.range s).map r' :=
      List.map_congr_left fun j hj => h j (by simp at hj; omega)
    rw [this]

theorem Protocol.run_inv (P : Protocol F σ M) (prover : List F → M) (σ₀ : σ) (r : ℕ → F)
    (inv0 : P.inv 0 σ₀) (invStep : ∀ s st m x st', P.inv s st → P.step s st m x = some st' →
      P.inv (s + 1) st') : ∀ s st, P.run prover σ₀ r s = some st → P.inv s st
  | 0, st, h => by simp [Protocol.run] at h; exact h ▸ inv0
  | s + 1, st, h => by
    simp only [Protocol.run, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hs⟩ := h
    exact invStep _ _ _ _ _ (P.run_inv prover σ₀ r inv0 invStep s a ha) hs

variable [Fintype F] [DecidableEq F]

/-- If every line along coordinate `i` holds at most `e` vectors of `Q`, then `Q` holds at most
    `e * |F| ^ (N - 1)` vectors. -/
theorem card_line_le {N : ℕ} (i : Fin N) (Q : (Fin N → F) → Prop) [DecidablePred Q] (e : ℕ)
    (h : ∀ r, #{x | Q (Function.update r i x)} ≤ e) : #{r | Q r} ≤ e * Fintype.card F ^ (N - 1) := by
  set s := (univ : Finset (Fin N → F)).filter Q
  let π : (Fin N → F) → ({j // j ≠ i} → F) := fun r j => r j
  have same : ∀ r r' : Fin N → F, π r = π r' → r' = Function.update r i (r' i) := by
    intro r r' hr
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact (congrFun hr ⟨j, hj⟩).symm
  have fiber : ∀ a ∈ s.image π, #{r ∈ s | π r = a} ≤ e := by
    intro a ha
    obtain ⟨r, -, hra⟩ := mem_image.mp ha
    calc #{r ∈ s | π r = a} ≤ #{x | Q (Function.update r i x)} := by
          apply card_le_card_of_injOn (fun r' => r' i)
          · intro r' hr'
            have hr' := mem_filter.mp hr'
            have e := same r r' (hra.trans hr'.2.symm)
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
            rw [← e]; exact (mem_filter.mp hr'.1).2
          · intro r₁ h₁ r₂ h₂ hx
            have h₁ := mem_filter.mp h₁; have h₂ := mem_filter.mp h₂
            rw [same r r₁ (hra.trans h₁.2.symm), same r r₂ (hra.trans h₂.2.symm)]
            simp only at hx; rw [hx]
      _ ≤ e := h r
  calc #s ≤ e * #(s.image π) := card_le_mul_card_image s e fiber
    _ ≤ e * Fintype.card ({j // j ≠ i} → F) := by gcongr; exact card_le_univ _
    _ = e * Fintype.card F ^ (N - 1) := by
      rw [Fintype.card_fun]; congr 2; simp [Fintype.card_subtype_compl]

variable [Zero F]

theorem exists_switch (P : ℕ → Prop) : ∀ K, P 0 → ¬ P K → ∃ s < K, P s ∧ ¬ P (s + 1)
  | 0, h0, hK => absurd h0 hK
  | K + 1, h0, hK => by
    by_cases h : P K
    · exact ⟨K, by omega, h, hK⟩
    · obtain ⟨s, hs, h⟩ := exists_switch P K h0 h
      exact ⟨s, by omega, h⟩

open scoped Classical in
/-- **Round-by-round soundness.** A run from a wrong state reaches an accepting state for at most
    `(Σ_{s<K} e s) * |F| ^ (K - 1)` of the challenge vectors, for every prover. -/
theorem rounds_count (P : Protocol F σ M) (prover : List F → M) (σ₀ : σ) (K : ℕ) (e : ℕ → ℕ)
    (accept : σ → Prop) (start : P.wrong σ₀) (inv0 : P.inv 0 σ₀)
    (invStep : ∀ s st m x st', P.inv s st → P.step s st m x = some st' → P.inv (s + 1) st')
    (round : ∀ s < K, ∀ st m, P.inv s st → P.wrong st →
      #{x | ∃ st', P.step s st m x = some st' ∧ ¬ P.wrong st'} ≤ e s)
    (final : ∀ st, P.inv K st → accept st → ¬ P.wrong st) :
    #{r : Fin K → F | ∃ st, P.run prover σ₀ (seq r) K = some st ∧ accept st} ≤
      (∑ s ∈ range K, e s) * Fintype.card F ^ (K - 1) := by
  let doomed : (Fin K → F) → ℕ → Prop := fun r s =>
    ∀ st, P.run prover σ₀ (seq r) s = some st → P.wrong st
  let B : ℕ → Finset (Fin K → F) := fun s => univ.filter fun r => doomed r s ∧ ¬ doomed r (s + 1)
  have sub : (univ.filter fun r : Fin K → F =>
      ∃ st, P.run prover σ₀ (seq r) K = some st ∧ accept st) ⊆ (range K).biUnion B := by
    intro r hr
    obtain ⟨st, hst, acc⟩ := (mem_filter.mp hr).2
    have h0 : doomed r 0 := fun st h => by simp [Protocol.run] at h; exact h ▸ start
    have hK : ¬ doomed r K := fun h =>
      final st (P.run_inv prover σ₀ _ inv0 invStep K st hst) acc (h st hst)
    obtain ⟨s, hs, h⟩ := exists_switch (doomed r) K h0 hK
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
              simp only [doomed, Protocol.run, hrun', hm, at_s, Option.bind_some,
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
