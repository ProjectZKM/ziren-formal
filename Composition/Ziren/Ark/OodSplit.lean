module

public import Composition.Ziren.Ark.Layout
public import ArkLib.ProofSystem.Whir.OutOfDomainSample

/-!
# A threshold split for sequential out-of-domain samples

ArkLib's round-by-round error of a sequence of out-of-domain samples charges the collision
error of one sample at the first step and nothing later (`Whir.oodStageError`). A sharper state
function would keep count of the pairs of candidates that still collide:

* after a point, the state is lost when at least `T` pairs of the surviving pairs collide at it;
* a pair survives a point when it collides there.

This file proves the counting statements such a state function needs. They are not composed
with ArkLib's level theorem: `Whir.oodStageError` and `Whir.oodStageKnowledgeStateFunction`
(`ArkLib/ProofSystem/Whir/Protocol/SampleSecurity.lean`) fix the state function and the errors
of the out-of-domain stage, and `Whir.oodSeqRel` (`Security/Sample.lean`) has no intermediate
relation for surviving pairs.

* `heavy_card`: for any set `P` of pairs, each colliding at no more than `κ` points, at most
  `#P · κ / T` points have `T` or more colliding pairs (Markov). This is the error of a step
  from the surviving set `P`.
* `survivors_card`: if fewer than `T` pairs survive, at most `(T - 1) · κ` points keep some pair
  alive. This is the last step.
* `ood_heavy_card`, `ood_survivors_card`: the same for the ordered pairs of distinct messages
  of a list and an ArkLib out-of-domain sample with its collision bound.
* `split_good`: for every word of the three schedules, with `T = 2^20` ordered pairs, both
  step errors of two samples are at most `2^-128`:
  `L(L-1)·κ/(T·|F|)` and `(T-1)·κ/|F|`.
-/

@[expose] public section

open Finset Whir Composition.Ziren.Ark.NodeBound
open scoped ENNReal

namespace Composition.Ziren.Ark.OodSplit

section Count

variable {Pr Pt : Type} [Fintype Pt]
  (P : Finset Pr) (coll : Pr → Pt → Prop) [∀ p z, Decidable (coll p z)] (κ T : ℕ)

/-- **Markov over the points.** At most `#P · κ / T` points have `T` or more colliding pairs. -/
theorem heavy_card (h : ∀ p ∈ P, #{z | coll p z} ≤ κ) :
    T * #{z | T ≤ #{p ∈ P | coll p z}} ≤ #P * κ := by
  calc T * #{z | T ≤ #{p ∈ P | coll p z}}
      = ∑ z ∈ ({z | T ≤ #{p ∈ P | coll p z}} : Finset Pt), T := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ z ∈ ({z | T ≤ #{p ∈ P | coll p z}} : Finset Pt), #{p ∈ P | coll p z} :=
        sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z : Pt, #{p ∈ P | coll p z} :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = ∑ p ∈ P, #{z | coll p z} := by
        simp only [card_filter]
        rw [sum_comm]
    _ ≤ ∑ p ∈ P, κ := sum_le_sum h
    _ = #P * κ := by rw [sum_const, smul_eq_mul]

/-- **The last step.** If fewer than `T` pairs collide at `z₁`, at most `(T - 1) · κ` points
    `z₂` have a pair that collides at both. -/
theorem survivors_card (h : ∀ p ∈ P, #{z | coll p z} ≤ κ) (z₁ : Pt)
    (light : #{p ∈ P | coll p z₁} < T) :
    #{z₂ | ∃ p ∈ P, coll p z₁ ∧ coll p z₂} ≤ (T - 1) * κ := by
  classical
  have hsub : ({z₂ | ∃ p ∈ P, coll p z₁ ∧ coll p z₂} : Finset Pt) ⊆
      (P.filter fun p => coll p z₁).biUnion fun p => ({z | coll p z} : Finset Pt) := by
    intro z hz
    obtain ⟨p, hp, h1, h2⟩ := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun p hp => h p (mem_filter.mp hp).1).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end Count

section Sample

variable {F : Type} [Field F] [DecidableEq F] {c : ℕ} {Chal Idx : Type} [Fintype Chal]
  [Fintype Idx] (S : OutOfDomainSample F c Chal Idx)

/-- The ordered pairs of distinct messages of `L` that collide at `z`. -/
noncomputable def colliding (L : Finset (Fin (2 ^ c) → F)) (z : Chal) :
    Finset ((Fin (2 ^ c) → F) × (Fin (2 ^ c) → F)) := by
  classical
  exact L.offDiag.filter fun p => AgreeOnWeights (S.weights z) p.1 p.2

/-- **First point.** At most `#L.offDiag · maxCollisions / T` points have `T` or more colliding
    ordered pairs of distinct messages of `L`. -/
theorem ood_heavy_card (hS : S.CollisionBound) (L : Finset (Fin (2 ^ c) → F)) (T : ℕ) :
    T * #{z | T ≤ #(colliding S L z)} ≤ #L.offDiag * S.maxCollisions := by
  classical
  unfold colliding
  refine heavy_card L.offDiag
    (fun p z => AgreeOnWeights (S.weights z) p.1 p.2) _ T fun p hp => ?_
  exact hS.pair_le p.1 p.2 (mem_offDiag.mp hp).2.2

/-- **Second point.** If fewer than `T` ordered pairs collide at `z₁`, at most
    `(T - 1) · maxCollisions` points `z₂` have a pair of distinct messages of `L` that collides
    at both points. -/
theorem ood_survivors_card (hS : S.CollisionBound) (L : Finset (Fin (2 ^ c) → F)) (T : ℕ)
    (z₁ : Chal) (light : #(colliding S L z₁) < T) :
    #{z₂ | ∃ p ∈ L.offDiag, AgreeOnWeights (S.weights z₁) p.1 p.2 ∧
      AgreeOnWeights (S.weights z₂) p.1 p.2} ≤ (T - 1) * S.maxCollisions := by
  classical
  unfold colliding at light
  exact survivors_card L.offDiag
    (fun p z => AgreeOnWeights (S.weights z) p.1 p.2) _ T
    (fun p hp => hS.pair_le p.1 p.2 (mem_offDiag.mp hp).2.2) z₁ light

end Sample

/-- The step errors of two sequential samples with threshold `T` ordered pairs, for a next word
    with list size `L` and `κ` variables: `L(L-1)·κ/(T·|F|)` and `(T-1)·κ/|F|`, both against 0
    bits. -/
def SplitGood (L κ T : ℕ) : Prop :=
  Good (((L * (L - 1) * κ : ℕ) : ℝ≥0∞) / ((T * KoalaBear.fieldSize ^ 5 : ℕ) : ℝ≥0∞)) 0 ∧
    Good ((((T - 1) * κ : ℕ) : ℝ≥0∞) / ((KoalaBear.fieldSize ^ 5 : ℕ) : ℝ≥0∞)) 0

theorem splitGood_of (L κ T : ℕ) (hT : 0 < T)
    (h1 : L * (L - 1) * κ * 2 ^ 128 ≤ T * KoalaBear.fieldSize ^ 5)
    (h2 : (T - 1) * κ * 2 ^ 128 ≤ KoalaBear.fieldSize ^ 5) : SplitGood L κ T :=
  ⟨Layout.good_of_nat _ _ 0 (Nat.mul_pos hT (by simp [KoalaBear.fieldSize])) (by simpa using h1),
    Layout.good_of_nat _ _ 0 (by simp [KoalaBear.fieldSize]) (by simpa using h2)⟩

/-- **Both step errors are at most `2^-128`** at `T = 2^20` for every out-of-domain stage of the
    three schedules: core `(49, 18)`, `(391, 12)`; shrink `(97, 18)`, `(781, 12)`; compress
    `(769, 19)`, `(6145, 15)`, `(49493, 11)`, as (list size of the next word, variables). -/
theorem split_good :
    ∀ p ∈ [(49, 18), (391, 12), (97, 18), (781, 12), (769, 19), (6145, 15), (49493, 11)],
      SplitGood p.1 p.2 (2 ^ 20) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact splitGood_of _ _ _ (by norm_num) (by simp only [KoalaBear.fieldSize]; norm_num)
      (by simp only [KoalaBear.fieldSize]; norm_num)

end Composition.Ziren.Ark.OodSplit
