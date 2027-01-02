import Composition.Ziren.Soundness.Zerocheck
import Composition.Ziren.KeccakLayers.BadSet
import Composition.Ziren.KeccakLayers.Soundness

/-! # The zerocheck slot of the Keccak layers

The layered verifier ends with claims `v` about the 1606 state-bit and flag columns of the
worker chip at its point `r_K`. The zerocheck binds them
([`binding.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/keccak_layers/binding.rs#L12-L86),
[`verifier.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/verifier.rs#L1640-L1720)):
after `α`, `β` and `λ` it samples `γ_B`, adds the slot claim `Σ_j γ_B^j v_j` to the
`λ`-combination of the chip claims (L1766-L1769) and the slot value at the final point to
`rlc_eval` (L1714-L1720). This file extends the zerocheck model of `Zerocheck.lean` with
that step. The slot carries `λ^0` and chip `i` carries `λ^(i+1)`, a relabelling of the
pinned order as in `Zerocheck.lean`.

`zk_count`: if a constraint extension at `ζ` is nonzero, a GKR opening is wrong, or a slot
claim `v_j` is not the true value `Ĉ_j`, the verifier accepts on at most
`(q + w + 1 + n + 1605 + 60 + 4 M) · |F| ^ (M + 4)` of the `|F| ^ (M + 5)` vectors. `zk_sound`
names the bad set: off it an accepting run has true openings and true slot claims.

As in `Zerocheck.lean`, the summand `Ψ` with its degrees and its true sum is a premise. Its
true sum now contains `Σ_j γ_B^j Ĉ_j`, where `Ĉ_j` is the extension of column `j` of the
worker chip at `r_K` padded with zeros. The final check "the last claim is the summand at
the final point" stands for the openings at that point, which the jagged reduction and WHIR
bind. -/
namespace Composition.Ziren.KeccakLayers
open Composition.Ziren.Soundness Finset Polynomial

variable {F : Type} [Field F]

/-- The verifier's state: as in `ZSt`, with `γ_B` after `λ`. -/
inductive KZSt (F : Type)
  | alpha
  | beta (a : F)
  | lam (a b : F)
  | gb (a b l : F)
  | skip (a b l g : F)
  | sc (a b l g r0 c : F) (j : ℕ) (w : ℕ → F)

/-- A zerocheck with the Keccak slot: the data of `Zc`, the slot claims `v`, their true
values `Ĉ`, and the summand `Ψ` of the combined sum-check. -/
structure ZcK (F : Type) where
  Z : Zc F
  v : ℕ → F
  Ĉ : ℕ → F
  Ψ : F → F → F → F → F → (ℕ → F) → F

/-- `Σ_{j < 1606} g^j x_j`, the slot claim and its true value. -/
def slot (g : F) (x : ℕ → F) : F := ∑ j ∈ range 1606, g ^ j * x j

open scoped Classical in
noncomputable def zkStep (K : ZcK F) : ℕ → KZSt F → List F → F → Option (KZSt F)
  | _, .alpha, _, x => some (.beta x)
  | _, .beta a, _, x => some (.lam a x)
  | _, .lam a b, _, x => some (.gb a b x)
  | _, .gb a b l, _, x => some (.skip a b l x)
  | _, .skip a b l g, p, x =>
    if K.Z.skipSum (listPoly p) = l * K.Z.claim b l + slot g K.v ∧ p.length ≤ 61 then
      some (.sc a b l g x ((listPoly p).eval x) 0 (fun _ => 0))
    else none
  | _, .sc a b l g r0 c j w, p, x =>
    if j < K.Z.M ∧ (listPoly p).eval 0 + (listPoly p).eval 1 = c ∧ p.length ≤ 5 then
      some (.sc a b l g r0 ((listPoly p).eval x) (j + 1) (Function.update w j x))
    else none

/-- Some slot claim is false. -/
def ZcK.vWrong (K : ZcK F) : Prop := ∃ j < 1606, K.v j ≠ K.Ĉ j

def zkWrong (K : ZcK F) : KZSt F → Prop
  | .alpha => zcWrong K.Z .alpha ∨ K.vWrong
  | .beta a => zcWrong K.Z (.beta a) ∨ K.vWrong
  | .lam a b => zcWrong K.Z (.lam a b) ∨ K.vWrong
  | .gb a b l => (∃ j < 1606, j ≠ 0 ∧ K.v j ≠ K.Ĉ j) ∨
      K.v 0 - K.Ĉ 0 + l * (K.Z.claim b l - K.Z.truth a b l) ≠ 0
  | .skip a b l g => l * K.Z.claim b l + slot g K.v ≠ l * K.Z.truth a b l + slot g K.Ĉ
  | .sc a b l g r0 c j w => c ≠ psum K.Z.M (K.Ψ a b l g r0) j w

def zkIndex : KZSt F → ℕ
  | .alpha => 0
  | .beta _ => 1
  | .lam _ _ => 2
  | .gb _ _ _ => 3
  | .skip _ _ _ _ => 4
  | .sc _ _ _ _ _ _ j _ => j + 5

noncomputable def zkProto (K : ZcK F) : Protocol F (KZSt F) (List F) where
  step := zkStep K
  wrong := zkWrong K
  inv := fun s st => zkIndex st = s

/-- The final check: the last claim is the summand at the final point. -/
def zkAccept (K : ZcK F) : KZSt F → Prop
  | .sc a b l g r0 c j w => j = K.Z.M ∧ c = K.Ψ a b l g r0 (trunc K.Z.M w)
  | _ => False

def zkBound (K : ZcK F) (s : ℕ) : ℕ :=
  if s = 0 then K.Z.q else if s = 1 then K.Z.w + 1 else if s = 2 then K.Z.n
  else if s = 3 then 1605 else if s = 4 then 60 else 4

omit [Field F] in
theorem zkBound_sum (K : ZcK F) :
    ∑ s ∈ range (K.Z.M + 5), zkBound K s = K.Z.q + (K.Z.w + 1) + K.Z.n + 1605 + 60 + 4 * K.Z.M := by
  simp only [sum_range_succ', zkBound]
  simp [sum_const, card_range]
  ring

theorem zk_inv (K : ZcK F) (s : ℕ) (st : KZSt F) (g : List F) (x : F) (st' : KZSt F)
    (h : zkIndex st = s) (e : zkStep K s st g x = some st') : zkIndex st' = s + 1 := by
  subst h
  cases st <;> simp only [zkStep] at e
  all_goals first
    | (simp only [Option.some.injEq] at e; subst e; rfl)
    | (split at e
       · simp only [Option.some.injEq] at e; subst e; simp [zkIndex]; try omega
       · simp at e)

section Rounds
variable [Fintype F] [DecidableEq F]

theorem claim_sub_truth (Z : Zc F) (a b l : F) : Z.claim b l - Z.truth a b l =
    ∑ i : Fin Z.n, (openBatch (Z.o i) b - Z.P i a - openBatch (Z.Vz i) b) * l ^ (i : ℕ) := by
  rw [Zc.claim, Zc.truth, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem slot_sub (g : F) (x y : ℕ → F) : slot g x - slot g y = ∑ j ∈ range 1606, (x j - y j) * g ^ j := by
  rw [slot, slot, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

open scoped Classical in
/-- The `λ` step: the polynomial `v₀ - Ĉ₀ + λ·(claim - truth)` in `λ`. -/
theorem lam_card (K : ZcK F) (a b : F)
    (wrong : (∃ i, K.Z.P i a + openBatch (K.Z.Vz i) b - openBatch (K.Z.o i) b ≠ 0) ∨
      K.v 0 ≠ K.Ĉ 0) :
    #{x | K.v 0 - K.Ĉ 0 + x * (K.Z.claim b x - K.Z.truth a b x) = 0} ≤ K.Z.n := by
  let f : ℕ → F := fun c => if c = 0 then K.v 0 - K.Ĉ 0 else
    if h : c - 1 < K.Z.n then openBatch (K.Z.o ⟨c - 1, h⟩) b - K.Z.P ⟨c - 1, h⟩ a -
      openBatch (K.Z.Vz ⟨c - 1, h⟩) b else 0
  have ev : ∀ x, K.v 0 - K.Ĉ 0 + x * (K.Z.claim b x - K.Z.truth a b x) =
      ∑ c ∈ range (K.Z.n + 1), f c * x ^ c := by
    intro x
    rw [claim_sub_truth, mul_sum, sum_range_succ', Finset.sum_range (fun k => f (k + 1) * x ^ (k + 1)),
      add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp [f]
      ring
    · simp [f]
  have card : ∀ c, c < K.Z.n + 1 → f c ≠ 0 →
      #{x | K.v 0 - K.Ĉ 0 + x * (K.Z.claim b x - K.Z.truth a b x) = 0} ≤ K.Z.n :=
    fun c hc ne => (card_le_card fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; rwa [← ev]).trans
      ((coeff_card' (q := K.Z.n + 1) f hc ne).trans (by omega))
  rcases wrong with ⟨i, hi⟩ | h0
  · refine card (i + 1) (by omega) ?_
    simp only [f, show (i : ℕ) + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel, i.2, dite_true]
    intro e; apply hi; rw [← neg_eq_zero, ← e]; ring
  · exact card 0 (by omega) (by simpa [f, sub_eq_zero] using h0)

open scoped Classical in
theorem zk_round (K : ZcK F)
    (deg60 : ∀ a b l g (y : Fin K.Z.M → Bool), ∃ p : F[X], p.natDegree ≤ 60 ∧
      ∀ X, K.Ψ a b l g X (emb y) = p.eval X)
    (deg4 : ∀ a b l g r0 j, j < K.Z.M → ∀ w, ∃ p : F[X], p.natDegree ≤ 4 ∧
      ∀ t, K.Ψ a b l g r0 (Function.update w j t) = p.eval t)
    (honest : ∀ a b l g, K.Z.skipSum (∑ y : Fin K.Z.M → Bool, Classical.choose (deg60 a b l g y)) =
      l * K.Z.truth a b l + slot g K.Ĉ)
    (s : ℕ) (st : KZSt F) (p : List F) (h : zkIndex st = s) (wrong : zkWrong K st) :
    #{x | ∃ st', zkStep K s st p x = some st' ∧ ¬ zkWrong K st'} ≤ zkBound K s := by
  cases st with
  | alpha =>
    simp only [zkIndex] at h; subst h
    simp only [zkBound, if_true]
    rcases wrong with ⟨i, hi⟩ | hv
    · rcases hi with hc | hk
      · refine (card_le_card fun x hx => ?_).trans (coeff_card (K.Z.Cz i) hc)
        simp only [mem_filter, mem_univ, true_and, zkStep, Option.some.injEq, exists_eq_left',
          zkWrong, zcWrong, not_or, not_exists, not_not] at hx ⊢
        have := (hx.1 i).1; simpa [Zc.P] using this
      · have : ∀ x, ¬ ∃ st', zkStep K 0 .alpha p x = some st' ∧ ¬ zkWrong K st' := by
          rintro x ⟨st', e, nw⟩
          simp only [zkStep, Option.some.injEq] at e; subst e
          exact nw (.inl ⟨i, .inr hk⟩)
        simp [this]
    · have : ∀ x, ¬ ∃ st', zkStep K 0 .alpha p x = some st' ∧ ¬ zkWrong K st' := by
        rintro x ⟨st', e, nw⟩
        simp only [zkStep, Option.some.injEq] at e; subst e
        exact nw (.inr hv)
      simp [this]
  | beta a =>
    simp only [zkIndex] at h; subst h
    simp only [zkBound, show ¬ (1 : ℕ) = 0 by omega, if_false, if_true]
    rcases wrong with ⟨i, hi⟩ | hv
    · let f : Fin (K.Z.w + 1) → F := Fin.cons (K.Z.P i a) fun k => K.Z.Vz i k - K.Z.o i k
      have ne : ∃ c, f c ≠ 0 := by
        rcases hi with h | ⟨k, hk⟩
        · exact ⟨0, by simpa [f] using h⟩
        · exact ⟨k.succ, by simpa [f, sub_eq_zero] using hk⟩
      refine (card_le_card fun x hx => ?_).trans (coeff_card f ne)
      simp only [mem_filter, mem_univ, true_and, zkStep, Option.some.injEq, exists_eq_left',
        zkWrong, zcWrong, not_or, not_exists, not_not] at hx ⊢
      have e := hx.1 i
      rw [Fin.sum_univ_succ]
      simp only [f, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      rw [← e, openBatch, openBatch, add_sub_assoc, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    · have : ∀ x, ¬ ∃ st', zkStep K 1 (.beta a) p x = some st' ∧ ¬ zkWrong K st' := by
        rintro x ⟨st', e, nw⟩
        simp only [zkStep, Option.some.injEq] at e; subst e
        exact nw (.inr hv)
      simp [this]
  | lam a b =>
    simp only [zkIndex] at h; subst h
    simp only [zkBound, show ¬ (2 : ℕ) = 0 by omega, show ¬ (2 : ℕ) = 1 by omega, if_false,
      if_true]
    by_cases hj : ∃ j < 1606, j ≠ 0 ∧ K.v j ≠ K.Ĉ j
    · have : ∀ x, ¬ ∃ st', zkStep K 2 (.lam a b) p x = some st' ∧ ¬ zkWrong K st' := by
        rintro x ⟨st', e, nw⟩
        simp only [zkStep, Option.some.injEq] at e; subst e
        exact nw (.inl hj)
      simp [this]
    · have w : (∃ i, K.Z.P i a + openBatch (K.Z.Vz i) b - openBatch (K.Z.o i) b ≠ 0) ∨
          K.v 0 ≠ K.Ĉ 0 := by
        rcases wrong with w | ⟨j, hj1, hj2⟩
        · exact .inl w
        · right
          by_cases j0 : j = 0
          · subst j0; exact hj2
          · exact absurd ⟨j, hj1, j0, hj2⟩ hj
      refine (card_le_card fun x hx => ?_).trans (lam_card K a b w)
      simp only [mem_filter, mem_univ, true_and, zkStep, Option.some.injEq, exists_eq_left',
        zkWrong, not_or, not_not] at hx ⊢
      exact hx.2
  | gb a b l =>
    simp only [zkIndex] at h; subst h
    simp only [zkBound, show ¬ (3 : ℕ) = 0 by omega, show ¬ (3 : ℕ) = 1 by omega,
      show ¬ (3 : ℕ) = 2 by omega, if_false, if_true]
    let f : ℕ → F := fun j => if j = 0 then K.v 0 - K.Ĉ 0 + l * (K.Z.claim b l - K.Z.truth a b l)
      else K.v j - K.Ĉ j
    have ev : ∀ x, l * K.Z.claim b l + slot x K.v - (l * K.Z.truth a b l + slot x K.Ĉ) =
        ∑ j ∈ range 1606, f j * x ^ j := by
      intro x
      rw [show l * K.Z.claim b l + slot x K.v - (l * K.Z.truth a b l + slot x K.Ĉ) =
        l * (K.Z.claim b l - K.Z.truth a b l) + (slot x K.v - slot x K.Ĉ) by ring, slot_sub,
        show (1606 : ℕ) = 1605 + 1 from rfl, sum_range_succ', sum_range_succ' (fun j => f j * x ^ j)]
      simp only [f, show ∀ i : ℕ, i + 1 ≠ 0 from fun i => by omega, if_false, if_true, pow_zero,
        mul_one]
      ring
    have card : ∀ c, c < 1606 → f c ≠ 0 →
        #{x | ∃ st', zkStep K 3 (.gb a b l) p x = some st' ∧ ¬ zkWrong K st'} ≤ 1605 :=
      fun c hc ne => (card_le_card fun x hx => by
        simp only [mem_filter, mem_univ, true_and, zkStep, Option.some.injEq, exists_eq_left',
          zkWrong, not_not] at hx ⊢
        rw [← ev, hx, sub_self]).trans (coeff_card' (q := 1606) f hc ne)
    rcases wrong with ⟨j, hj, j0, ne⟩ | ne
    · exact card j hj (by simpa [f, j0, sub_eq_zero] using ne)
    · exact card 0 (by norm_num) (by simpa [f] using ne)
  | skip a b l g =>
    simp only [zkIndex] at h; subst h
    simp only [zkBound, show ¬ (4 : ℕ) = 0 by omega, show ¬ (4 : ℕ) = 1 by omega,
      show ¬ (4 : ℕ) = 2 by omega, show ¬ (4 : ℕ) = 3 by omega, if_false, if_true]
    set q := ∑ y : Fin K.Z.M → Bool, Classical.choose (deg60 a b l g y)
    have hq : q.natDegree ≤ 60 := natDegree_sum_le_of_forall_le _ _ fun y _ =>
      (Classical.choose_spec (deg60 a b l g y)).1
    have hqe : ∀ X, q.eval X = ∑ y : Fin K.Z.M → Bool, K.Ψ a b l g X (emb y) := fun X => by
      simp only [q, eval_finset_sum]
      exact sum_congr rfl fun y _ => ((Classical.choose_spec (deg60 a b l g y)).2 X).symm
    by_cases len : p.length ≤ 61
    · refine (card_le_card fun x hx => ?_).trans (step_card K.Z.skipSum q hq p len
        (l * K.Z.claim b l + slot g K.v) (by simp only [zkWrong] at wrong; rw [honest]; exact wrong))
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨st', e, nw⟩ := hx
      simp only [zkStep] at e
      split at e
      · rename_i hc
        simp only [Option.some.injEq] at e; subst e
        simp only [zkWrong, not_not, psum_zero] at nw
        exact ⟨hc.1, by rw [hqe]; exact nw⟩
      · simp at e
    · have : ∀ x, ¬ ∃ st', zkStep K 4 (.skip a b l g) p x = some st' ∧ ¬ zkWrong K st' := by
        rintro x ⟨st', e, -⟩
        simp only [zkStep] at e
        split at e
        · rename_i hc; exact len hc.2
        · simp at e
      simp [this]
  | sc a b l g r0 c j w =>
    simp only [zkIndex] at h; subst h
    simp only [zkBound, show ¬ j + 5 = 0 by omega, show ¬ j + 5 = 1 by omega,
      show ¬ j + 5 = 2 by omega, show ¬ j + 5 = 3 by omega, show ¬ j + 5 = 4 by omega, if_false]
    by_cases ok : j < K.Z.M ∧ p.length ≤ 5
    · refine (card_le_card fun x hx => ?_).trans (round_card ok.1 (K.Ψ a b l g r0)
        (deg4 a b l g r0 j ok.1) c w p ok.2 wrong)
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨st', e, nw⟩ := hx
      simp only [zkStep] at e
      split at e
      · rename_i hc
        simp only [Option.some.injEq] at e; subst e
        simp only [zkWrong, not_not] at nw
        exact ⟨hc.2.1, nw⟩
      · simp at e
    · have : ∀ x, ¬ ∃ st', zkStep K (j + 5) (.sc a b l g r0 c j w) p x = some st' ∧
          ¬ zkWrong K st' := by
        rintro x ⟨st', e, -⟩
        simp only [zkStep] at e
        split at e
        · rename_i hc; exact ok ⟨hc.1, hc.2.2⟩
        · simp at e
      simp [this]

theorem zk_final (K : ZcK F) (st : KZSt F) (acc : zkAccept K st) : ¬ zkWrong K st := by
  cases st <;> simp only [zkAccept] at acc
  obtain ⟨hj, hc⟩ := acc
  simp only [zkWrong, not_not, hj, psum_full]
  exact hc

/-- The zerocheck with the slot is wrong at the start: a constraint extension at `ζ` is
nonzero, a GKR opening is not the true column value, or a slot claim is false. -/
def ZcK.Bad (K : ZcK F) : Prop := zkWrong K .alpha

open scoped Classical in
/-- **Soundness of the zerocheck with the Keccak slot.** From a false start the verifier
accepts on at most `(q + w + 1 + n + 1605 + 60 + 4 M) · |F| ^ (M + 4)` of the
`|F| ^ (M + 5)` challenge vectors. -/
theorem zk_count (K : ZcK F)
    (deg60 : ∀ a b l g (y : Fin K.Z.M → Bool), ∃ p : F[X], p.natDegree ≤ 60 ∧
      ∀ X, K.Ψ a b l g X (emb y) = p.eval X)
    (deg4 : ∀ a b l g r0 j, j < K.Z.M → ∀ w, ∃ p : F[X], p.natDegree ≤ 4 ∧
      ∀ t, K.Ψ a b l g r0 (Function.update w j t) = p.eval t)
    (honest : ∀ a b l g (p : F[X]), (∀ X, p.eval X = ∑ y : Fin K.Z.M → Bool, K.Ψ a b l g X (emb y)) →
      K.Z.skipSum p = l * K.Z.truth a b l + slot g K.Ĉ)
    (prover : List F → List F) (bad : K.Bad) :
    #{r : Fin (K.Z.M + 5) → F | ∃ st, (zkProto K).run prover .alpha (seq r) (K.Z.M + 5) = some st ∧
      zkAccept K st} ≤
      (K.Z.q + (K.Z.w + 1) + K.Z.n + 1605 + 60 + 4 * K.Z.M) * Fintype.card F ^ (K.Z.M + 4) := by
  have h := rounds_count (zkProto K) prover .alpha (K.Z.M + 5) (zkBound K) (zkAccept K) bad rfl
    (fun s st m x st' h e => zk_inv K s st m x st' h e)
    (fun s _ st m h w => zk_round K deg60 deg4 (fun a b l g => honest a b l g _ fun X => by
        simp only [eval_finset_sum]
        exact sum_congr rfl fun y _ => ((Classical.choose_spec (deg60 a b l g y)).2 X).symm)
      s st m h w)
    (fun st _ acc => zk_final K st acc)
  rwa [zkBound_sum] at h

open scoped Classical in
/-- The bad set of the zerocheck with the slot has at most that many vectors. -/
theorem zk_bad_count (K : ZcK F)
    (deg60 : ∀ a b l g (y : Fin K.Z.M → Bool), ∃ p : F[X], p.natDegree ≤ 60 ∧
      ∀ X, K.Ψ a b l g X (emb y) = p.eval X)
    (deg4 : ∀ a b l g r0 j, j < K.Z.M → ∀ w, ∃ p : F[X], p.natDegree ≤ 4 ∧
      ∀ t, K.Ψ a b l g r0 (Function.update w j t) = p.eval t)
    (honest : ∀ a b l g (p : F[X]), (∀ X, p.eval X = ∑ y : Fin K.Z.M → Bool, K.Ψ a b l g X (emb y)) →
      K.Z.skipSum p = l * K.Z.truth a b l + slot g K.Ĉ)
    (prover : List F → List F) :
    #{r : Fin (K.Z.M + 5) → F | (zkProto K).Bad prover .alpha (K.Z.M + 5) r} ≤
      (K.Z.q + (K.Z.w + 1) + K.Z.n + 1605 + 60 + 4 * K.Z.M) * Fintype.card F ^ (K.Z.M + 4) := by
  have h := bad_count (zkProto K) prover .alpha (K.Z.M + 5) (zkBound K) rfl
    (fun s st m x st' h e => zk_inv K s st m x st' h e)
    (fun s _ st m h w => zk_round K deg60 deg4 (fun a b l g => honest a b l g _ fun X => by
        simp only [eval_finset_sum]
        exact sum_congr rfl fun y _ => ((Classical.choose_spec (deg60 a b l g y)).2 X).symm)
      s st m h w)
  rwa [zkBound_sum] at h

/-- **Binding.** Off the bad set an accepting zerocheck has true GKR openings and true slot
claims, and every constraint extension at `ζ` vanishes. -/
theorem zk_sound (K : ZcK F) (prover : List F → List F) (r : Fin (K.Z.M + 5) → F)
    (acc : ∃ st, (zkProto K).run prover .alpha (seq r) (K.Z.M + 5) = some st ∧ zkAccept K st)
    (good : ¬ (zkProto K).Bad prover .alpha (K.Z.M + 5) r) :
    (∀ i, (∀ c, K.Z.Cz i c = 0) ∧ ∀ k, K.Z.Vz i k = K.Z.o i k) ∧ ∀ j < 1606, K.v j = K.Ĉ j := by
  have := true_of_good (zkProto K) prover .alpha (K.Z.M + 5) (zkAccept K) rfl
    (fun s st m x st' h e => zk_inv K s st m x st' h e) (fun st _ acc => zk_final K st acc) r acc good
  simp only [zkProto, zkWrong, zcWrong, ZcK.vWrong, not_or, not_exists, not_and, not_not] at this
  exact ⟨fun i => ⟨this.1 i |>.1, this.1 i |>.2⟩, this.2⟩

end Rounds


end Composition.Ziren.KeccakLayers
