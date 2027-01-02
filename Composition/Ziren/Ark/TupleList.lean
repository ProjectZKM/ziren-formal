module

public import Composition.Ziren.Ark.JohnsonCompress
public import ArkLib.ProofSystem.Whir.Security.Candidates

/-!
# The list of stripe tuples in joint agreement

A tuple of `l + 1` messages whose interleaved codewords agree with `l + 1` stripes on a common
set of at least `A` positions is one codeword of the interleaved code with rows indexed by
`Fin (l + 1) × Fin (2 ^ k)`, in agreement with the word that stacks the stripes. ArkLib's Johnson
bound for interleaved agreement lists holds for any row index type, so the number of such
tuples has the bound of a single word, `1 / (2 η √r)` (`tuple_list_le`).

For compress word 0 the bound is 97 (`compress_tuples`), which removes the list hypothesis of
`JohnsonCompress.lambda_good` (`compress_lambda_good`).
-/

@[expose] public section

open Finset Whir Whir.ACFY24 ReedSolomon.HiddenDerivative Composition.Ziren.Soundness
  Composition.Ziren.Ark.NodeBound Composition.Ziren.Ark.BatchSound
open scoped ENNReal

namespace Composition.Ziren.Ark.TupleList

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k c n : ℕ}

/-- The tuples of messages in joint agreement with the stripes on at least `A` positions. -/
noncomputable def tuples (E : ProductEncoding F c (Fin (2 ^ n))) (k A : ℕ) {l : ℕ}
    (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → F) :
    Finset (Fin (l + 1) → Fin (2 ^ (k + c)) → F) :=
  univ.filter fun ms => A ≤ #{y | ∀ j, encL E.toEvaluableCode k (ms j) y = U j y}

/-- **Johnson bound for stripe tuples.** With `2^c - 1 ≤ r · 2^n` and `(√r + η) · 2^n ≤ A`, at
    most `1 / (2 η √r)` tuples of messages are in joint agreement with the stripes. -/
theorem tuple_list_le (E : ProductEncoding F c (Fin (2 ^ n))) (hcn : c ≤ n) (k A : ℕ) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) (hD : ((2 ^ c - 1 : ℕ) : ℝ) ≤ r * ((2 ^ n : ℕ) : ℝ))
    (hA : (√r + η) * ((2 ^ n : ℕ) : ℝ) ≤ A) {l : ℕ}
    (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → F) :
    (#(tuples E k A U) : ℝ) ≤ 1 / (2 * η * √r) := by
  classical
  let Cs : Set (Fin (2 ^ n) → F) := Set.range E.toEvaluableCode.enc
  let O : Matrix (Fin (2 ^ n)) (Fin (l + 1) × Fin (2 ^ k)) F :=
    Matrix.of fun y jr => U jr.1 y jr.2
  let f : (Fin (l + 1) → Fin (2 ^ (k + c)) → F) →
      Matrix (Fin (2 ^ n)) (Fin (l + 1) × Fin (2 ^ k)) F :=
    fun ms => Matrix.of fun y jr => encL E.toEvaluableCode k (ms jr.1) y jr.2
  have hinj : Function.Injective f := by
    intro ms ms' h
    funext j
    apply encL_injective E hcn
    funext y r
    exact congrFun (congrFun h y) (j, r)
  have hmem : ∀ ms ∈ tuples E k A U, f ms ∈ Code.interleavedAgreementList Cs A O := by
    intro ms hms
    rw [Code.mem_interleavedAgreementList_iff_exists]
    refine ⟨fun jr => ⟨rows k (ms jr.1) jr.2, rfl⟩, _, (mem_filter.mp hms).2, ?_⟩
    intro y hy jr
    exact congrFun ((mem_filter.mp hy).2 jr.1) jr.2
  have hcard : #(tuples E k A U) ≤ #(Code.interleavedAgreementList Cs A O) :=
    card_le_card_of_injOn f hmem hinj.injOn
  have hn : 0 < Fintype.card (Fin (2 ^ n)) := by simp
  refine (Nat.cast_le.mpr hcard).trans ?_
  exact Code.card_interleavedAgreementList_le_johnson Cs (2 ^ c - 1) A hn hr hη
    (by simpa using hD)
    (fun U hU V hV hne => Code.agree_le_of_mem_interleavedCodeSet
      (fun _ hu _ hv hne => E.agree_le hu hv hne) hU hV hne)
    (by simpa using hA) O

/-- **Compress word 0 has at most 97 stripe tuples in joint agreement.** -/
theorem compress_tuples (E : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ}
    (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5) :
    #(tuples E 2 3460189 U) ≤ 97 := by
  have hs0 : (0 : ℝ) < johnsonRhoMinus (2 ^ 24) (2 ^ 19 - 1) := by
    unfold johnsonRhoMinus; norm_num
  have hlo : (17677 / 100000 : ℝ) ≤ √(johnsonRhoMinus (2 ^ 24) (2 ^ 19 - 1)) := by
    apply Real.le_sqrt_of_sq_le
    unfold johnsonRhoMinus; norm_num
  have hη : (3460189 / 16777216 - 8839 / 50000 : ℝ) ≤ JohnsonCompress.eta0 := by
    have := JohnsonCompress.sqrt0_le
    unfold JohnsonCompress.eta0
    norm_num at this ⊢
    linarith
  have h := tuple_list_le E (by norm_num) 2 3460189 hs0 JohnsonCompress.eta0_pos
    (by unfold johnsonRhoMinus; norm_num)
    (by have := JohnsonCompress.agreement0; unfold johnsonAgreement at this; exact this) U
  have h97 : 1 / (2 * JohnsonCompress.eta0 * √(johnsonRhoMinus (2 ^ 24) (2 ^ 19 - 1))) ≤
      (97 : ℝ) := by
    have hp : (0 : ℝ) < 2 * JohnsonCompress.eta0 * √(johnsonRhoMinus (2 ^ 24) (2 ^ 19 - 1)) := by
      have := JohnsonCompress.eta0_pos
      have : (0 : ℝ) < √(johnsonRhoMinus (2 ^ 24) (2 ^ 19 - 1)) := lt_of_lt_of_le (by norm_num) hlo
      positivity
    rw [div_le_iff₀ hp]
    have h1 : (3460189 / 16777216 - 8839 / 50000 : ℝ) * (17677 / 100000) ≤
        JohnsonCompress.eta0 * √(johnsonRhoMinus (2 ^ 24) (2 ^ 19 - 1)) :=
      mul_le_mul hη hlo (by norm_num) JohnsonCompress.eta0_pos.le
    have h2 : (1 : ℝ) ≤ 97 * (2 * ((3460189 / 16777216 - 8839 / 50000) * (17677 / 100000))) := by
      norm_num
    calc (1 : ℝ) ≤ _ := h2
      _ ≤ 97 * (2 * (JohnsonCompress.eta0 * √(johnsonRhoMinus (2 ^ 24) (2 ^ 19 - 1)))) := by
        gcongr
      _ = _ := by ring
  exact_mod_cast h.trans h97

/-- **The exceptional `λ` of compress word 0**, with no list hypothesis: at most
    `(4 · 2^36 + 97) · l`. -/
theorem compress_lambda_count (E : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ}
    (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
    (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5)
    (hbad : ¬ BatchRel (encL E.toEvaluableCode 2) (valL w) 3460189 cs U)
    (S : Finset KoalaBear.Ext5)
    (hS : ∀ x ∈ S, OneRel (encL E.toEvaluableCode 2) (valL w) 3460189
      (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) :
    #S ≤ (4 * 2 ^ 36 + 97) * l := by
  have h := JohnsonCompress.lambda_count E w cs U (tuples E 2 3460189 U)
    (fun ms hms => mem_filter.mpr ⟨mem_univ _, hms⟩) hbad S hS
  have := Nat.mul_le_mul_right l (compress_tuples E U)
  nlinarith

/-- **The `λ` node of the compress schedule meets the target**, with no list hypothesis: with at
    most `2^14 + 1` stripes, `#S/|F| · 2^-batchPow ≤ 2^-128`. -/
theorem compress_lambda_good (E : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ}
    (hl : l ≤ 2 ^ 14)
    (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
    (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5)
    (hbad : ¬ BatchRel (encL E.toEvaluableCode 2) (valL w) 3460189 cs U)
    (S : Finset KoalaBear.Ext5)
    (hS : ∀ x ∈ S, OneRel (encL E.toEvaluableCode 2) (valL w) 3460189
      (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) :
    Good ((#S : ℝ≥0∞) / Fintype.card KoalaBear.Ext5) Generated.compress.batchPow :=
  JohnsonCompress.lambda_good E hl w cs U (tuples E 2 3460189 U)
    (fun ms hms => mem_filter.mpr ⟨mem_univ _, hms⟩)
    ((compress_tuples E U).trans (by norm_num)) hbad S hS

end Composition.Ziren.Ark.TupleList
