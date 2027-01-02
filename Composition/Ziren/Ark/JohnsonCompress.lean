module

public import Composition.Ziren.Soundness.JohnsonGap
public import Composition.Ziren.Ark.BatchSound
public import Composition.Ziren.Ark.Layout
public import Composition.Ziren.Ark.Grind.Compress

/-!
# The lambda step of the compress schedule

Word 0 of the compress schedule has `2^2` rows, `2^19` message entries per row, `2^24` positions
and threshold `3460189`, which is beyond unique decoding. `lambda_good` applies
`Soundness.interleaved_lambda_count_johnson` to it: with at most `2^14 + 1` stripes and a list
`Lst` of at most `2^36` tuples that contains every tuple of messages in joint agreement with
the stripes, the fraction of exceptional `λ` times the pass probability of the `batchPow`-bit
check is at most `2^-128`.

The list bound is a hypothesis. ArkLib's `ListBoundCert` bounds the candidates of one
interleaved word; the bound for tuples of stripes in joint agreement is not derived here.
-/

@[expose] public section

open Finset ReedSolomon.HiddenDerivative Whir Whir.ACFY24 Composition.Ziren.Soundness
  Composition.Ziren.Ark.NodeBound Composition.Ziren.Ark.BatchSound Composition.Ziren.Ark.Bound
open scoped ENNReal

namespace Composition.Ziren.Ark.JohnsonCompress

/-- The Johnson parameter of word 0: the threshold density minus `√ρ₋`. -/
noncomputable def eta0 : ℝ :=
  (3460189 : ℕ) / (2 ^ 24 : ℕ) - √(johnsonRhoMinus (2 ^ 24) (2 ^ 19 - 1))

theorem sqrt0_le : √(johnsonRhoMinus (2 ^ 24) (2 ^ 19 - 1)) ≤ 8839 / 50000 := by
  rw [johnsonRhoMinus]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

theorem eta0_pos : 0 < eta0 := by
  have := sqrt0_le
  unfold eta0
  norm_num at this ⊢
  linarith

theorem agreement0 :
    johnsonAgreement (2 ^ 24) (2 ^ 19 - 1) eta0 * ((2 ^ 24 : ℕ) : ℝ) ≤ ((3460189 : ℕ) : ℝ) := by
  unfold johnsonAgreement eta0
  apply le_of_eq
  have : (((2 ^ 24 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp
  ring

/-- ArkLib's exception count of word 0 is at most `2^36`. -/
theorem count0 : johnsonSuccExceptionCount (2 ^ 24) (2 ^ 19 - 1) 3460189 eta0 ≤ 2 ^ 36 := by
  have hfb := foldBound_johnson_le (q := 2 ^ 40) (N := 2 ^ 24) (d := 2 ^ 19 - 1) (A := 3460189)
    (lo := 17677 / 100000) (hi := 8839 / 50000) (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold acfy24FoldBound at hfb
  rw [ite_eq_right (by decide), ite_eq_left (by decide)] at hfb
  have hE := Grind.Compress.E0
  have hlt : ENNReal.ofReal (johnsonCount3 (2 ^ 24) (2 ^ 19 - 1) 3460189 (17677 / 100000) /
      ((2 ^ 40 : ℕ) : ℝ)) < 1 := by
    rw [ENNReal.ofReal_lt_one, div_lt_one (by positivity)]
    refine hE.trans_lt ?_
    norm_num
  have h2 : johnsonExceptionCount (2 ^ 24) (2 ^ 19 - 1) 3460189 eta0 ≤ 2 ^ 35 := by
    rcases min_le_iff.mp hfb with h | h
    · exact absurd (h.trans_lt hlt) (lt_irrefl _)
    · rcases ENNReal.ofReal_le_ofReal_iff'.mp h with h | h
      · exact ((div_le_div_iff_of_pos_right (by positivity)).mp h).trans hE
      · have h0 : johnsonExceptionCount (2 ^ 24) (2 ^ 19 - 1) 3460189 eta0 ≤ 0 := by
          by_contra hc
          push Not at hc
          exact absurd h (not_le.mpr (div_pos hc (by positivity)))
        exact h0.trans (by positivity)
  refine (johnsonSuccExceptionCount_le_two_mul (by decide) (by decide)).trans ?_
  linarith

/-- The parameters of word 0 of the compress schedule. -/
theorem word0 (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    rows0 φ Grind.Compress.S Grind.Compress.hF = 2 ∧
      code0 φ Grind.Compress.S Grind.Compress.hF = 19 ∧
      dom0 φ Grind.Compress.S Grind.Compress.hF = 24 ∧
      thr0 φ Grind.Compress.cert Grind.Compress.S Grind.Compress.hF = 3460189 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The exceptional `λ` of compress word 0.** If the batch relation fails, at most
    `4 · l · 2^36 + #Lst · l` values of `λ` admit a close message for the combined claim. -/
theorem lambda_count (E : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ}
    (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
    (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5)
    (Lst : Finset (Fin (l + 1) → Fin (2 ^ (2 + 19)) → KoalaBear.Ext5))
    (hLst : ∀ ms : Fin (l + 1) → Fin (2 ^ (2 + 19)) → KoalaBear.Ext5,
      3460189 ≤ #{y | ∀ j, encL E.toEvaluableCode 2 (ms j) y = U j y} → ms ∈ Lst)
    (hbad : ¬ BatchRel (encL E.toEvaluableCode 2) (valL w) 3460189 cs U)
    (S : Finset KoalaBear.Ext5)
    (hS : ∀ x ∈ S, OneRel (encL E.toEvaluableCode 2) (valL w) 3460189
      (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) :
    #S ≤ 4 * l * 2 ^ 36 + #Lst * l := by
  have hdeg : 2 ^ 19 - 1 + 1 = 2 ^ 19 := by norm_num
  have h := interleaved_lambda_count_johnson (n := 2 ^ 24) (D := 2 ^ 19 - 1) (A := 3460189)
    (eta := eta0) (domain := E.dom) (by decide) (by decide) eta0_pos agreement0
    (encL E.toEvaluableCode 2) (encL_injective E (by norm_num))
    (fun m r => by rw [hdeg]; exact encL_row E m r)
    (fun c hc => encL_surj E c (fun r => by have := hc r; rwa [hdeg] at this))
    (valL w) cs U Lst hLst hbad S hS
  have h' : (#S : ℝ) ≤ ((4 * l * 2 ^ 36 + #Lst * l : ℕ) : ℝ) := by
    refine h.trans ?_
    have hc := count0
    have h4 : ((Fintype.card (Fin (2 ^ 2)) : ℕ) : ℝ) = 4 := by simp
    rw [h4]
    calc (4 : ℝ) * (l * johnsonSuccExceptionCount (2 ^ 24) (2 ^ 19 - 1) 3460189 eta0) + #Lst * l
        ≤ (4 : ℝ) * (l * 2 ^ 36) + #Lst * l := by gcongr
      _ = ((4 * l * 2 ^ 36 + #Lst * l : ℕ) : ℝ) := by push_cast; ring
  exact_mod_cast h'

/-- **The `λ` node of the compress schedule meets the target.** With at most `2^14 + 1` stripes
    and a list of at most `2^36` tuples in joint agreement, the fraction of exceptional `λ` times
    `2^-batchPow` is at most `2^-128`, where `batchPow = 27`. -/
theorem lambda_good (E : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ}
    (hl : l ≤ 2 ^ 14)
    (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
    (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5)
    (Lst : Finset (Fin (l + 1) → Fin (2 ^ (2 + 19)) → KoalaBear.Ext5))
    (hLst : ∀ ms : Fin (l + 1) → Fin (2 ^ (2 + 19)) → KoalaBear.Ext5,
      3460189 ≤ #{y | ∀ j, encL E.toEvaluableCode 2 (ms j) y = U j y} → ms ∈ Lst)
    (hcard : #Lst ≤ 2 ^ 36)
    (hbad : ¬ BatchRel (encL E.toEvaluableCode 2) (valL w) 3460189 cs U)
    (S : Finset KoalaBear.Ext5)
    (hS : ∀ x ∈ S, OneRel (encL E.toEvaluableCode 2) (valL w) 3460189
      (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) :
    Good ((#S : ℝ≥0∞) / Fintype.card KoalaBear.Ext5) Generated.compress.batchPow := by
  have h := lambda_count E w cs U Lst hLst hbad S hS
  have h1 : #S ≤ 5 * 2 ^ 50 := by
    have a : 4 * l * 2 ^ 36 ≤ 4 * 2 ^ 14 * 2 ^ 36 := by gcongr
    have b : #Lst * l ≤ 2 ^ 36 * 2 ^ 14 := Nat.mul_le_mul hcard hl
    omega
  refine Layout.good_of_nat _ _ 27 Fintype.card_pos ?_
  rw [Layout.card_ext5]
  calc #S * 2 ^ 128 ≤ 5 * 2 ^ 50 * 2 ^ 128 := by gcongr
    _ ≤ KoalaBear.fieldSize ^ 5 * 2 ^ 27 := by
      simp only [KoalaBear.fieldSize]; norm_num

end Composition.Ziren.Ark.JohnsonCompress
