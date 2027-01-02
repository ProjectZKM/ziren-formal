module

public import Composition.Ziren.Soundness.Lambda
public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.Curves

/-!
# The lambda step through BCIKS20 Theorem 6.1, and the batch-opening bound

Ziren's batch opening combines the committed words `u 0, …, u l` with powers of `λ`, so position
`x` of the combined word is `powers λ 0 [u 0 x, …, u l x]`. That is ArkLib's
`Curve.polynomialCurveEval u λ` (`powers_ofFn`, `combined_eq_curve`).

`far_lambda_count` is the contrapositive of ArkLib's
`ProximityGap.large_agreement_set_on_curve_implies_correlated_agreement`, which is BCIKS20
Theorem 6.1 in the unique-decoding regime. If the words have no correlated agreement within `δ`,
then at most `n · l` values of `λ` make the combined word `δ`-close to the code.

`batch_opening_count` is the top bound for one batch opening. Suppose that, for every codeword
tuple in correlated agreement with `u`, the claims `cs` differ from the values `val (v i)`.
Then the accepting pairs `(λ, ω)` number at most `(l + n·l)·|Ω| + |F|·e`. The single-word
hypothesis `single` says that at most `e` inner outcomes are accepted when the combined word is
far from the code, or when it is close to a codeword whose value differs from the combined
claim. `val` is linear, as an evaluation claim is.
-/

@[expose] public section

open Finset Spec.Ziren NNReal
open scoped LinearCode

namespace Composition.Ziren.Soundness

variable {F : Type} [Field F]

theorem powers_ofFn_aux (x : F) : ∀ (m d : ℕ) (c : Fin m → F),
    powers x d (List.ofFn c) = ∑ i : Fin m, c i * x ^ (d + i)
  | 0, _, _ => by simp [powers]
  | m + 1, d, c => by
    rw [List.ofFn_succ, powers, powers_ofFn_aux x m (d + 1), Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf

/-- `powers λ 0` of a tuple is the polynomial combination `Σ λ^i c_i`. -/
theorem powers_ofFn (x : F) {m : ℕ} (c : Fin m → F) :
    powers x 0 (List.ofFn c) = ∑ i : Fin m, x ^ (i : ℕ) * c i := by
  rw [powers_ofFn_aux]
  exact Finset.sum_congr rfl fun i _ => by rw [zero_add, mul_comm]

/-- **The combined word is ArkLib's polynomial curve.** -/
theorem combined_eq_curve {n m : ℕ} (u : Fin m → Fin n → F) (x : F) (p : Fin n) :
    powers x 0 (List.ofFn fun i => u i p) = Curve.polynomialCurveEval (F := F) (A := F) u x p := by
  rw [powers_ofFn]
  simp [Curve.polynomialCurveEval, Finset.sum_apply, smul_eq_mul]

variable [Fintype F] [DecidableEq F] [SampleableType F] {n : ℕ} [NeZero n]

/-- Correlated agreement within `δ`: codewords `v i` that agree with all `u i` outside a set of at
    most `δ · n` positions. -/
def Correlated (domain : Fin n ↪ F) (deg : ℕ) (δ : ℝ≥0) {l : ℕ} (u : Fin (l + 1) → Fin n → F)
    (v : Fin (l + 1) → Fin n → F) : Prop :=
  (∀ i, v i ∈ ReedSolomon.code domain deg) ∧
    (∀ z, δᵣ(Curve.polynomialCurveEval (F := F) (A := F) u z,
      Curve.polynomialCurveEval (F := F) (A := F) v z) ≤ δ) ∧
    (({ x : Fin n | ∃ i, u i x ≠ v i x } : Finset _).card : ℝ≥0) ≤ δ * n

/-- **The lambda step (BCIKS20 Theorem 6.1, contrapositive).** If no codeword tuple is in
    correlated agreement with `u` within `δ ≤` the unique-decoding radius, then at most `n · l`
    values of `λ` make the combined word `δ`-close to the Reed–Solomon code. -/
theorem far_lambda_count {l deg : ℕ} (hdeg : 0 < deg) {domain : Fin n ↪ F} {δ : ℝ≥0}
    (hδ : δ ≤ Code.relativeUniqueDecodingRadius (ReedSolomon.code domain deg : Set (Fin n → F)))
    (u : Fin (l + 1) → Fin n → F) (hfar : ∀ v, ¬ Correlated domain deg δ u v) :
    (ProximityGap.coeffs_of_close_proximity_curve (F := F) δ u
      (ReedSolomon.toFinset domain deg)).card ≤ n * l := by
  by_contra h
  obtain ⟨-, v, hv, hz, hcard⟩ :=
    ProximityGap.large_agreement_set_on_curve_implies_correlated_agreement hdeg hδ
      (lt_of_not_ge h)
  exact hfar v ⟨hv, hz, hcard⟩

omit [SampleableType F] [NeZero n] in
/-- Pairs `(λ, ω)` whose `λ` lies outside an exceptional set `S` accept at most `e` times each. -/
theorem count_split {Ω : Type} [Fintype Ω] (S : Finset F) (accept : F → Ω → Prop)
    [∀ x ω, Decidable (accept x ω)] (e : ℕ) (h : ∀ x ∉ S, #{ω | accept x ω} ≤ e) :
    #{p : F × Ω | accept p.1 p.2} ≤ #S * Fintype.card Ω + Fintype.card F * e := by
  classical
  have hsplit : (univ.filter fun p : F × Ω => accept p.1 p.2) ⊆
      (S ×ˢ univ) ∪ (univ.filter fun p : F × Ω => p.1 ∉ S ∧ accept p.1 p.2) := by
    intro p hp
    by_cases hx : p.1 ∈ S
    · exact mem_union_left _ (mem_product.mpr ⟨hx, mem_univ _⟩)
    · exact mem_union_right _ (by simp_all)
  have h2 : #(univ.filter fun p : F × Ω => p.1 ∉ S ∧ accept p.1 p.2) ≤ Fintype.card F * e := by
    rw [card_filter, Fintype.sum_prod_type]
    calc _ ≤ ∑ _x : F, e := sum_le_sum fun x _ => by
          by_cases hx : x ∈ S
          · simp [hx]
          · have := h x hx
            rw [card_filter] at this
            simpa [hx] using this
      _ = _ := by simp
  calc _ ≤ _ := card_le_card hsplit
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by rw [card_product, card_univ]; exact Nat.add_le_add le_rfl h2

/-- **The batch-opening bound.** Let `δ` be at most the unique-decoding radius, and suppose the
    claims `cs` differ from `val (v i)` for every codeword tuple `v` in correlated agreement with
    the committed words `u`. If at most `e` inner outcomes are accepted whenever the combined word
    is far from the code, or is `δ`-close to a codeword whose value differs from the combined claim,
    then at most `(l + n·l)·|Ω| + |F|·e` pairs `(λ, ω)` are accepted. -/
theorem batch_opening_count {Ω : Type} [Fintype Ω] {l deg : ℕ} (hdeg : 0 < deg)
    {domain : Fin n ↪ F} {δ : ℝ≥0}
    (hδ : δ ≤ Code.relativeUniqueDecodingRadius (ReedSolomon.code domain deg : Set (Fin n → F)))
    (u : Fin (l + 1) → Fin n → F) (val : (Fin n → F) →ₗ[F] F) (cs : Fin (l + 1) → F)
    (hbad : ∀ v, Correlated domain deg δ u v → cs ≠ fun i => val (v i))
    (accept : F → Ω → Prop) [∀ x ω, Decidable (accept x ω)] (e : ℕ)
    (single : ∀ x : F,
      (x ∉ ProximityGap.coeffs_of_close_proximity_curve (F := F) δ u
          (ReedSolomon.toFinset domain deg) ∨
        ∃ w ∈ ReedSolomon.code domain deg,
          δᵣ(Curve.polynomialCurveEval (F := F) (A := F) u x, w) ≤ δ ∧
          powers x 0 (List.ofFn cs) ≠ val w) →
      #{ω | accept x ω} ≤ e) :
    #{p : F × Ω | accept p.1 p.2} ≤ (l + n * l) * Fintype.card Ω + Fintype.card F * e := by
  classical
  by_cases hc : ∃ v, Correlated domain deg δ u v
  · obtain ⟨v, hcv⟩ := hc
    have hne := hbad v hcv
    obtain ⟨hv, hz, -⟩ := hcv
    have hl : (List.ofFn cs) ≠ List.ofFn (fun i => val (v i)) := fun h =>
      hne (List.ofFn_injective h)
    have hS := lambda_count _ _ (by simp) hl
    rw [List.length_ofFn] at hS
    refine (count_split {x | powers x 0 (List.ofFn cs) = powers x 0 (List.ofFn fun i => val (v i))}
      accept e fun x hx => single x (Or.inr ?_)).trans ?_
    · refine ⟨Curve.polynomialCurveEval (F := F) (A := F) v x, ?_, hz x, ?_⟩
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)
      · simp only [mem_filter, mem_univ, true_and] at hx
        intro h
        apply hx
        rw [h, powers_ofFn]
        simp [Curve.polynomialCurveEval, map_sum, map_smul, smul_eq_mul]
    · gcongr
      omega
  · push_neg at hc
    have hS := far_lambda_count hdeg hδ u hc
    refine (count_split _ accept e fun x hx => single x (Or.inl hx)).trans ?_
    gcongr
    omega

end Composition.Ziren.Soundness
