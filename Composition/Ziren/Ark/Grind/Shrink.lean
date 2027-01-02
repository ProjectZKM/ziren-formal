module

public import Composition.Ziren.Ark.ScheduleBits
public import Composition.Ziren.Ark.Bound

/-!
# Grinding per node: the shrink schedule

The list-size certificates `cert`, the fold-term bounds `fold`, and `good`: every stage term
of the shrink shape meets `2^-128` after Ziren's grinding bits (`ScheduleBits.schedBits`).
-/

@[expose] public noncomputable section

open Whir Whir.ACFY24 Composition.Ziren.ACFY24 Composition.Ziren.Ark Composition.Ziren.Ark.Bound
open ReedSolomon.HiddenDerivative Composition.Ziren.Ark.IGood Composition.Ziren.Ark.ScheduleBits

namespace Composition.Ziren.Ark.Grind.Shrink

def S : Shape := .level ⟨3, 18, 20⟩ 2 157 (.level ⟨6, 12, 17⟩ 2 47 (.close ⟨6, 6, 14⟩ 29))


theorem hF : S.Folded 24 := by decide

def cert (w : Word) : ℕ × ℕ :=
  if w = ⟨3, 18, 20⟩ then (655360, 1) else if w = ⟨6, 12, 17⟩ then (27036, 97) else (1186, 781)

def q : ℝ := ((KoalaBear.fieldSize ^ 5 : ℕ) : ℝ)

theorem card_q : (Fintype.card KoalaBear.Ext5 : ℝ) = q := by simp [q]

theorem mu1 : ⌈(7 / 2 : ℝ) / (1767 / 10000)⌉₊ = 20 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
theorem h1 : ⌈(7 / 2 : ℝ) ^ 2 / (3 * (4095 / 131072))⌉₊ = 131 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
theorem mu2 : ⌈(7 / 2 : ℝ) / (620 / 10000)⌉₊ = 57 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
theorem h2 : ⌈(7 / 2 : ℝ) ^ 2 / (3 * (63 / 16384))⌉₊ = 1062 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

def E1 : ℝ := johnsonCount3 (2 ^ 17) (2 ^ 12 - 1) 27036 (1767 / 10000)
def E2 : ℝ := johnsonCount3 (2 ^ 14) (2 ^ 6 - 1) 1186 (620 / 10000)

theorem E1_le : E1 ≤ 2 ^ 28 := by
  unfold E1 johnsonCount3 johnsonTheta; simp only []; push_cast
  rw [mu1, h1]; norm_num
theorem E2_le : E2 ≤ 2 ^ 28 := by
  unfold E2 johnsonCount3 johnsonTheta; simp only []; push_cast
  rw [mu2, h2]; norm_num

def fold (w : Word) : ℝ := if w = ⟨3, 18, 20⟩ then 2 ^ 20 / q else 2 ^ 28 / q

theorem q_pos : 0 < q := by unfold q; positivity

theorem hfold : ∀ w ∈ S.words, acfy24FoldBound (Fintype.card KoalaBear.Ext5) (2 ^ w.folded)
    (2 ^ w.code - 1) (cert w).1 ≤ ENNReal.ofReal (fold w) := by
  intro w hw
  simp only [S, Shape.words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · rw [foldBound_unique (by decide)]
    simp only [fold, if_pos rfl, q, card_q.symm]
    norm_num
  · refine (foldBound_johnson_le (lo := 1767 / 10000) (hi := 1768 / 10000) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cert])).trans ?_
    apply ENNReal.ofReal_le_ofReal
    simp only [fold, cert, card_q]
    simp only [show (⟨6, 12, 17⟩ : Word) ≠ ⟨3, 18, 20⟩ by decide, ite_false, ite_true]
    exact div_le_div_of_nonneg_right (by simpa [E1] using E1_le) q_pos.le
  · refine (foldBound_johnson_le (lo := 620 / 10000) (hi := 6202 / 100000) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cert])).trans ?_
    apply ENNReal.ofReal_le_ofReal
    simp only [fold, cert, card_q]
    simp only [show (⟨6, 6, 14⟩ : Word) ≠ ⟨3, 18, 20⟩ by decide,
      show (⟨6, 6, 14⟩ : Word) ≠ ⟨6, 12, 17⟩ by decide, ite_false]
    exact div_le_div_of_nonneg_right (by simpa [E2] using E2_le) q_pos.le


theorem sqrt_bounds {d N : ℕ} {lo hi : ℝ} (hlo : 0 ≤ lo) (h1 : lo ^ 2 ≤ (d : ℝ) / N)
    (hhi : 0 ≤ hi) (h2 : (d : ℝ) / N ≤ hi ^ 2) :
    lo ≤ √(johnsonRhoMinus N d) ∧ √(johnsonRhoMinus N d) ≤ hi :=
  ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.mpr ⟨hhi, h2⟩⟩

theorem certified : Certified cert S := by
  intro w hw
  simp only [S, Shape.words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact unique_cert (by decide) (by decide)
  · obtain ⟨a, b⟩ := sqrt_bounds (N := 2 ^ 17) (d := 2 ^ 12 - 1) (lo := 1767 / 10000)
      (hi := 1768 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine johnson_cert (by decide) (by decide) (221 / 7500) (by norm_num) ?_ ?_
    · unfold johnsonAgreement; simp only [cert]; norm_num at b ⊢; nlinarith
    · simp only [cert]; norm_num at a ⊢
      have hp : 0 < √(johnsonRhoMinus _ _) := lt_of_lt_of_le (by norm_num) a
      rw [inv_mul_le_iff₀ hp]; nlinarith
  · obtain ⟨a, b⟩ := sqrt_bounds (N := 2 ^ 14) (d := 2 ^ 6 - 1) (lo := 620 / 10000)
      (hi := 6202 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine johnson_cert (by decide) (by decide) (3101 / 300000) (by norm_num) ?_ ?_
    · unfold johnsonAgreement; simp only [cert]; norm_num at b ⊢; nlinarith
    · simp only [cert]; norm_num at a ⊢
      have hp : 0 < √(johnsonRhoMinus _ _) := lt_of_lt_of_le (by norm_num) a
      rw [inv_mul_le_iff₀ hp]; nlinarith

theorem S_eq : Schedules.shapeOf Generated.shrink Generated.shrinkHeight = S := Schedules.shrink_shape

theorem rgood_mono {x : ℝ} {b b' : ℕ} (hb : b ≤ b') (h : RGood x b) : RGood x b' :=
  h.trans (pow_le_pow_right₀ (by norm_num) hb)

set_option maxRecDepth 100000 in
theorem good : ShapeGood (Fintype.card KoalaBear.Ext5) cert fold S
    (schedBits Generated.shrink) (closeFoldBits Generated.shrink) Generated.shrink.finalPow := by
  have b0 : ∀ j : Fin 3, 0 ≤ (schedBits Generated.shrink 0).1 j := by decide
  have q0 : (schedBits Generated.shrink 0).2 = Generated.shrink.finalPow := rfl
  have b1 : ∀ j : Fin 6, 7 ≤ (schedBits Generated.shrink 1).1 j := by decide
  have q1 : (schedBits Generated.shrink 1).2 = Generated.shrink.finalPow := rfl
  have bc : ∀ j : Fin 6, 8 ≤ closeFoldBits Generated.shrink j := by decide
  have qf : Generated.shrink.finalPow = 22 := rfl
  rw [card_q]
  refine ⟨fun j => rgood_mono (b0 j) ?_, ?_, ?_, ?_, fun j => rgood_mono (b1 j) ?_, ?_, ?_, ?_, fun j => rgood_mono (bc j) ?_, ?_⟩ <;>
    simp only [q0, q1, qf, Function.comp, RGood, Shape.word, cert, fold, q,
      KoalaBear.fieldSize] <;> norm_num [Nat.choose_two_right]

theorem fold_nonneg (w : Word) : 0 ≤ fold w := by
  unfold fold; split_ifs <;> exact div_nonneg (by norm_num) q_pos.le

theorem challenges (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) : whirChallenges (W En φ S hF) = 37 := by
  simp [W, GenOrder.zirenP, S, toIParams, Interleaved.whirSpec', whirChallenges,
    whirLevelsChallenges, levelChallenges, closeChallenges, oodStageChallenges, closeCheckMoves,
    tailChallenges]

/-- **Fiat–Shamir with grinding for the shrink schedule**: `37` challenges per path, error
    `(Q + 37) · 2^-128`. -/
theorem fs (En : Interleaved.Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    FSGrind En φ Generated.shrink cert S hF 37 :=
  fsGrind En φ _ cert fold fold_nonneg S hF (by decide) (by decide) (by decide) certified hfold
    good 37 (challenges En φ)

end Composition.Ziren.Ark.Grind.Shrink
