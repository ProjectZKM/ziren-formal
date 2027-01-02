module

public import Composition.Ziren.Soundness.LambdaGap
public import Composition.Ziren.Ark.GenOrder

/-!
# Word 0 of the core and shrink schedules is in the unique-decoding regime

The batch-opening bound `Soundness.batch_opening_count` needs `δ` at most the unique-decoding
radius of the Reed–Solomon code of the batched word. Word 0 is `(3, 18, 19)` for core and
`(3, 18, 20)` for shrink, on Ziren's domain `i ↦ gen j ^ i` with `j` = 19 or 20, and degree
bound `2^18`. Its radius is `1/4` for core and `3/8` for shrink. Those are the distances
`1 - A/2^n` of the word-0 certificates (`A` = 393216 and 655360), so `δ` can be taken equal to
the radius. Compress uses the Johnson regime at word 0 and would need Theorem 6.2.
-/

@[expose] public section

open NNReal Finset

namespace Composition.Ziren.Ark.Word0

variable (φ : KoalaBear.Field →+* KoalaBear.Ext5)

theorem core_radius :
    Code.relativeUniqueDecodingRadius
      (ReedSolomon.code (GenOrder.zirenDomain φ 19 (by norm_num)) (2 ^ 18) :
        Set (Fin (2 ^ 19) → KoalaBear.Ext5)) = 1 / 4 := by
  rw [ReedSolomon.relativeUniqueDecodingRadius_RS_eq (by simp)]
  simp only [Fintype.card_fin]
  have h : ((2 ^ 18 : ℕ) : ℝ≥0) / ((2 ^ 19 : ℕ) : ℝ≥0) = 1 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; push_cast; norm_num
  rw [h]
  apply NNReal.eq
  rw [NNReal.coe_div, NNReal.coe_sub (by rw [div_le_one (by norm_num)]; norm_num)]
  norm_num

theorem shrink_radius :
    Code.relativeUniqueDecodingRadius
      (ReedSolomon.code (GenOrder.zirenDomain φ 20 (by norm_num)) (2 ^ 18) :
        Set (Fin (2 ^ 20) → KoalaBear.Ext5)) = 3 / 8 := by
  rw [ReedSolomon.relativeUniqueDecodingRadius_RS_eq (by simp)]
  simp only [Fintype.card_fin]
  have h : ((2 ^ 18 : ℕ) : ℝ≥0) / ((2 ^ 20 : ℕ) : ℝ≥0) = 1 / 4 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]; push_cast; norm_num
  rw [h]
  apply NNReal.eq
  rw [NNReal.coe_div, NNReal.coe_sub (by rw [div_le_one (by norm_num)]; norm_num)]
  norm_num

/-- **The batch-opening bound at word 0 of the core schedule**, with `δ = 1/4`, the unique-decoding
    radius: at most `(l + 2^19·l)·|Ω| + |F|·e` accepted pairs `(λ, ω)`. -/
theorem core_batch_opening {Ω : Type} [Fintype Ω] {l : ℕ}
    (u : Fin (l + 1) → Fin (2 ^ 19) → KoalaBear.Ext5) (val : (Fin (2 ^ 19) → KoalaBear.Ext5) →ₗ[KoalaBear.Ext5] KoalaBear.Ext5)
    (cs : Fin (l + 1) → KoalaBear.Ext5)
    (hbad : ∀ v, Soundness.Correlated (GenOrder.zirenDomain φ 19 (by norm_num)) (2 ^ 18) (1 / 4) u v →
      cs ≠ fun i => val (v i))
    (accept : KoalaBear.Ext5 → Ω → Prop) [∀ x ω, Decidable (accept x ω)] (e : ℕ)
    (single : ∀ x : KoalaBear.Ext5,
      (x ∉ ProximityGap.coeffs_of_close_proximity_curve (F := KoalaBear.Ext5) (1 / 4) u
          (ReedSolomon.toFinset (GenOrder.zirenDomain φ 19 (by norm_num)) (2 ^ 18)) ∨
        ∃ w ∈ ReedSolomon.code (GenOrder.zirenDomain φ 19 (by norm_num)) (2 ^ 18),
          δᵣ(Curve.polynomialCurveEval (F := KoalaBear.Ext5) (A := KoalaBear.Ext5) u x, w) ≤
            ((1 / 4 : ℝ≥0) : ℝ≥0) ∧
          Spec.Ziren.powers x 0 (List.ofFn cs) ≠ val w) →
      #{ω | accept x ω} ≤ e) :
    #{p : KoalaBear.Ext5 × Ω | accept p.1 p.2} ≤
      (l + 2 ^ 19 * l) * Fintype.card Ω + Fintype.card KoalaBear.Ext5 * e :=
  Soundness.batch_opening_count (by norm_num) (core_radius φ).ge u val cs hbad accept e single

end Composition.Ziren.Ark.Word0
