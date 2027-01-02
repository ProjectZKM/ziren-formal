module

public import Composition.Ziren.Ark.ScheduleBits
public import Composition.Ziren.Ark.Bound

/-!
# Grinding per node: the compress schedule

The list-size certificates `cert`, the fold-term bounds `fold`, and `good`: every stage term
of the compress shape meets `2^-128` after Ziren's grinding bits (`ScheduleBits.schedBits`).
-/

@[expose] public noncomputable section

open Whir Whir.ACFY24 Composition.Ziren.ACFY24 Composition.Ziren.Ark Composition.Ziren.Ark.Bound
open ReedSolomon.HiddenDerivative Composition.Ziren.Ark.IGood Composition.Ziren.Ark.ScheduleBits

namespace Composition.Ziren.Ark.Grind.Compress

def S : Shape := .level ⟨2, 19, 24⟩ 2 45 (.level ⟨4, 15, 23⟩ 2 28 (.level ⟨4, 11, 22⟩ 2 20
      (.close ⟨4, 7, 21⟩ 16)))

theorem hF : S.Folded 24 := by decide

def cert (w : Word) : ℕ × ℕ :=
  if w.folded = 24 then (3460189, 97) else if w.folded = 23 then (611670, 769)
  else if w.folded = 22 then (108144, 6145) else (19060, 49493)

def q : ℝ := ((KoalaBear.fieldSize ^ 5 : ℕ) : ℝ)
theorem card_q : (Fintype.card KoalaBear.Ext5 : ℝ) = q := by simp [q]
theorem q_pos : 0 < q := by unfold q; positivity

theorem mu0 : ⌈(7 / 2 : ℝ) / (17677 / 100000)⌉₊ = 20 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
theorem h0 : ⌈(7 / 2 : ℝ) ^ 2 / (3 * (524287 / 16777216))⌉₊ = 131 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
theorem mu1 : ⌈(7 / 2 : ℝ) / (6249 / 100000)⌉₊ = 57 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
theorem h1 : ⌈(7 / 2 : ℝ) ^ 2 / (3 * (32767 / 8388608))⌉₊ = 1046 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
theorem mu2 : ⌈(7 / 2 : ℝ) / (2209 / 100000)⌉₊ = 159 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
theorem h2 : ⌈(7 / 2 : ℝ) ^ 2 / (3 * (2047 / 4194304))⌉₊ = 8367 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
theorem mu3 : ⌈(7 / 2 : ℝ) / (389 / 50000)⌉₊ = 450 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
theorem h3 : ⌈(7 / 2 : ℝ) ^ 2 / (3 * (127 / 2097152))⌉₊ = 67429 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

theorem E0 : johnsonCount3 (2 ^ 24) (2 ^ 19 - 1) 3460189 (17677 / 100000) ≤ 2 ^ 35 := by
  unfold johnsonCount3 johnsonTheta; simp only []; push_cast; rw [mu0, h0]; norm_num
theorem E1 : johnsonCount3 (2 ^ 23) (2 ^ 15 - 1) 611670 (6249 / 100000) ≤ 2 ^ 37 := by
  unfold johnsonCount3 johnsonTheta; simp only []; push_cast; rw [mu1, h1]; norm_num
theorem E2 : johnsonCount3 (2 ^ 22) (2 ^ 11 - 1) 108144 (2209 / 100000) ≤ 2 ^ 39 := by
  unfold johnsonCount3 johnsonTheta; simp only []; push_cast; rw [mu2, h2]; norm_num
theorem E3 : johnsonCount3 (2 ^ 21) (2 ^ 7 - 1) 19060 (389 / 50000) ≤ 2 ^ 41 := by
  unfold johnsonCount3 johnsonTheta; simp only []; push_cast; rw [mu3, h3]; norm_num

def fold (w : Word) : ℝ :=
  if w.folded = 24 then 2 ^ 35 / q else if w.folded = 23 then 2 ^ 37 / q
  else if w.folded = 22 then 2 ^ 39 / q else 2 ^ 41 / q

theorem hfold : ∀ w ∈ S.words, acfy24FoldBound (Fintype.card KoalaBear.Ext5) (2 ^ w.folded)
    (2 ^ w.code - 1) (cert w).1 ≤ ENNReal.ofReal (fold w) := by
  intro w hw
  simp only [S, Shape.words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · refine (foldBound_johnson_le (lo := 17677 / 100000) (hi := 8839 / 50000) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [cert])).trans ?_
    apply ENNReal.ofReal_le_ofReal
    simp only [fold, cert, card_q]; norm_num only
    exact div_le_div_of_nonneg_right (E0.trans_eq (by norm_num)) q_pos.le
  · refine (foldBound_johnson_le (lo := 6249 / 100000) (hi := 1 / 16) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [cert])).trans ?_
    apply ENNReal.ofReal_le_ofReal
    simp only [fold, cert, card_q]; norm_num only
    exact div_le_div_of_nonneg_right (E1.trans_eq (by norm_num)) q_pos.le
  · refine (foldBound_johnson_le (lo := 2209 / 100000) (hi := 221 / 10000) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [cert])).trans ?_
    apply ENNReal.ofReal_le_ofReal
    simp only [fold, cert, card_q]; norm_num only
    exact div_le_div_of_nonneg_right (E2.trans_eq (by norm_num)) q_pos.le
  · refine (foldBound_johnson_le (lo := 389 / 50000) (hi := 779 / 100000) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [cert])).trans ?_
    apply ENNReal.ofReal_le_ofReal
    simp only [fold, cert, card_q]; norm_num only
    exact div_le_div_of_nonneg_right (E3.trans_eq (by norm_num)) q_pos.le


theorem sqrt_bounds {d N : ℕ} {lo hi : ℝ} (hlo : 0 ≤ lo) (h1 : lo ^ 2 ≤ (d : ℝ) / N)
    (hhi : 0 ≤ hi) (h2 : (d : ℝ) / N ≤ hi ^ 2) :
    lo ≤ √(johnsonRhoMinus N d) ∧ √(johnsonRhoMinus N d) ≤ hi :=
  ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.mpr ⟨hhi, h2⟩⟩

theorem certified : Certified cert S := by
  intro w hw
  simp only [S, Shape.words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · obtain ⟨a, b⟩ := sqrt_bounds (N := 2 ^ 24) (d := 2 ^ 19 - 1) (lo := 17677 / 100000)
      (hi := 8839 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine johnson_cert (by decide) (by decide) (1544727361 / 52428800000) (by norm_num) ?_ ?_
    · unfold johnsonAgreement; simp only [cert]; norm_num at b ⊢; nlinarith
    · simp only [cert]; norm_num at a ⊢
      have hp : 0 < √(johnsonRhoMinus _ _) := lt_of_lt_of_le (by norm_num) a
      rw [inv_mul_le_iff₀ hp]; nlinarith
  · obtain ⟨a, b⟩ := sqrt_bounds (N := 2 ^ 23) (d := 2 ^ 15 - 1) (lo := 6249 / 100000)
      (hi := 1 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine johnson_cert (by decide) (by decide) (43691 / 4194304) (by norm_num) ?_ ?_
    · unfold johnsonAgreement; simp only [cert]; norm_num at b ⊢; nlinarith
    · simp only [cert]; norm_num at a ⊢
      have hp : 0 < √(johnsonRhoMinus _ _) := lt_of_lt_of_le (by norm_num) a
      rw [inv_mul_le_iff₀ hp]; nlinarith
  · obtain ⟨a, b⟩ := sqrt_bounds (N := 2 ^ 22) (d := 2 ^ 11 - 1) (lo := 2209 / 100000)
      (hi := 221 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine johnson_cert (by decide) (by decide) (603511 / 163840000) (by norm_num) ?_ ?_
    · unfold johnsonAgreement; simp only [cert]; norm_num at b ⊢; nlinarith
    · simp only [cert]; norm_num at a ⊢
      have hp : 0 < √(johnsonRhoMinus _ _) := lt_of_lt_of_le (by norm_num) a
      rw [inv_mul_le_iff₀ hp]; nlinarith
  · obtain ⟨a, b⟩ := sqrt_bounds (N := 2 ^ 21) (d := 2 ^ 7 - 1) (lo := 389 / 50000)
      (hi := 779 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine johnson_cert (by decide) (by decide) (2127489 / 1638400000) (by norm_num) ?_ ?_
    · unfold johnsonAgreement; simp only [cert]; norm_num at b ⊢; nlinarith
    · simp only [cert]; norm_num at a ⊢
      have hp : 0 < √(johnsonRhoMinus _ _) := lt_of_lt_of_le (by norm_num) a
      rw [inv_mul_le_iff₀ hp]; nlinarith

theorem S_eq : Schedules.shapeOf Generated.compress Generated.compressHeight = S := compress_shape

theorem rgood_mono {x : ℝ} {b b' : ℕ} (hb : b ≤ b') (h : RGood x b) : RGood x b' :=
  h.trans (pow_le_pow_right₀ (by norm_num) hb)

set_option maxRecDepth 100000 in
theorem good : ShapeGood (Fintype.card KoalaBear.Ext5) cert fold S
    (schedBits Generated.compress) (closeFoldBits Generated.compress) Generated.compress.finalPow := by
  have b0 : ∀ j : Fin 2, 14 ≤ (schedBits Generated.compress 0).1 j := by decide
  have q0 : (schedBits Generated.compress 0).2 = Generated.compress.finalPow := rfl
  have b1 : ∀ j : Fin 4, 17 ≤ (schedBits Generated.compress 1).1 j := by decide
  have q1 : (schedBits Generated.compress 1).2 = Generated.compress.finalPow := rfl
  have b2 : ∀ j : Fin 4, 21 ≤ (schedBits Generated.compress 2).1 j := by decide
  have q2 : (schedBits Generated.compress 2).2 = Generated.compress.finalPow := rfl
  have bc : ∀ j : Fin 4, 24 ≤ closeFoldBits Generated.compress j := by decide
  have qf : Generated.compress.finalPow = 26 := rfl
  rw [card_q]
  refine ⟨fun j => rgood_mono (b0 j) ?_, ?_, ?_, ?_, fun j => rgood_mono (b1 j) ?_, ?_, ?_, ?_, fun j => rgood_mono (b2 j) ?_, ?_, ?_, ?_, fun j => rgood_mono (bc j) ?_, ?_⟩ <;>
    simp only [q0, q1, q2, qf, Function.comp, RGood, Shape.word, cert, fold, q,
      KoalaBear.fieldSize] <;> norm_num [Nat.choose_two_right]

theorem fold_nonneg (w : Word) : 0 ≤ fold w := by
  unfold fold; split_ifs <;> exact div_nonneg (by norm_num) q_pos.le

theorem challenges (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) : whirChallenges (W En φ S hF) = 38 := by
  simp [W, GenOrder.zirenP, S, toIParams, Interleaved.whirSpec', whirChallenges,
    whirLevelsChallenges, levelChallenges, closeChallenges, oodStageChallenges, closeCheckMoves,
    tailChallenges]

/-- **Fiat–Shamir with grinding for the compress schedule**: `38` challenges per path, error
    `(Q + 38) · 2^-128`. -/
theorem fs (En : Interleaved.Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    FSGrind En φ Generated.compress cert S hF 38 :=
  fsGrind En φ _ cert fold fold_nonneg S hF (by decide) (by decide) (by decide) certified hfold
    good 38 (challenges En φ)

end Composition.Ziren.Ark.Grind.Compress
