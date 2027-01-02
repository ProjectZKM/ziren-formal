module

public import Composition.Ziren.Ark.InterleavedParams
public import Composition.Ziren.Ark.Bound

/-!
# The error sum of the interleaved model

`whirErrorSum_le` bounds ArkLib's `whirErrorSum` of the interleaved model (any encoder) by
`iErrorBound`. `iErrorBound` is the formula of ArkLib's `acfy24ErrorBound` read off the
interleaved parameters. The OOD term of Ziren's multilinear sample, `C(L,2) κ^s / q^s`, is at most
the univariate term `C(L,2) (2^κ - 1)^s / q^s` used there. `ierrorBound_le` then bounds
`iErrorBound` of a Ziren shape by the real expression `Bound.boundR`, as `Bound.errorBound_le`
does for the smooth ACFY24 instance. The evaluated bounds therefore apply to the claimed model.
-/

@[expose] public section

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp
  PFunctor CompPoly ReedSolomon.HiddenDerivative Composition.Ziren.ACFY24
  Composition.Ziren.Ark.Interleaved

namespace Composition.Ziren.Ark.IBound

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- ArkLib's closed-form error bound, on interleaved parameters. -/
noncomputable def iErrorBound : {k c n : ℕ} → (P : IParams F k c n) → ICert P → ENNReal
  | _, _, _, _, @ICert.close _ _ k c n _ t A L =>
    acfy24FoldBoundSum (Fintype.card F) k c n A L + acfy24MissErr n t A
  | _, _, _, _, @ICert.level _ _ k k' c' n _ _ p rest A L tail =>
    acfy24FoldBoundSum (Fintype.card F) k (k' + c') n A L +
      ENNReal.ofReal (((tail.list.choose 2 * (2 ^ (k' + c') - 1) ^ p.ood : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ p.ood) +
      acfy24MissErr n p.queries A +
      tail.list * ENNReal.ofReal (((p.ood + p.queries : ℕ) : ℝ) / Fintype.card F) +
      iErrorBound rest tail

/-- The scalar error is at most ArkLib's fold bound, on any domain. -/
theorem scalarMcaError_le_foldBound {N : ℕ} (D : Fin N ↪ F) (d A : ℕ) :
    ReedSolomon.scalarMcaError D d A 0 ≤ acfy24FoldBound (Fintype.card F) N d A := by
  unfold acfy24FoldBound
  split_ifs with hU hJ
  · have hN : 0 < N := by omega
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [ReedSolomon.scalarMcaError_zero_eq_mcaError D d A (1 - (A : ℝ) / N) (by
      rw [Fintype.card_fin, sub_sub_cancel, mul_div_cancel₀ _ hNR, Nat.ceil_natCast])]
    simpa only [Fintype.card_fin] using
      ProximityGap.rs_mcaError_le_of_unique_agreement D (d := d) (A := A)
        (by rw [Fintype.card_fin]; exact hU.1) (by rw [Fintype.card_fin]; exact hU.2)
  · have hN : 0 < N := by omega
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [ReedSolomon.scalarMcaError_zero_eq_mcaError D d A (1 - (A : ℝ) / N) (by
      rw [Fintype.card_fin, sub_sub_cancel, mul_div_cancel₀ _ hNR, Nat.ceil_natCast])]
    simpa only [Fintype.card_fin] using
      ReedSolomon.mcaError_affineLine_johnson_le_of_sq D (A := A) hJ.1
        (by rw [Fintype.card_fin]; exact hJ.2.1) (by rw [Fintype.card_fin]; exact hJ.2.2)
  · exact ReedSolomon.scalarMcaError_le_one _ _ _ _

theorem sum_fold_le {n : ℕ} (D : Fin (2 ^ n) ↪ F) (k c t A L : ℕ) :
    ∑ j : Fin k, splitRoundSum (FoldingRound.scalar F (Fin (2 ^ n)) c)
      (stageErrors D k c t A) (fun _ => L) j ≤ acfy24FoldBoundSum (Fintype.card F) k c n A L := by
  have : ∑ j : Fin k, splitRoundSum (FoldingRound.scalar F (Fin (2 ^ n)) c)
      (stageErrors D k c t A) (fun _ => L) j =
      k * (ReedSolomon.scalarMcaError D (2 ^ c - 1) A 0 + L * 2 / Fintype.card F) := by
    simp [splitRoundSum, StageErrors.pre, StageErrors.main, stageErrors, foldThr, foldChalError,
      FoldingRound.scalar, nsmul_eq_mul, mul_add]
  rw [this, acfy24FoldBoundSum]
  gcongr
  exact scalarMcaError_le_foldBound D _ _

omit [DecidableEq F] [SampleableType F] in
/-- The OOD collision term of the multilinear sample is at most the univariate one. -/
theorem ood_le (κ s L : ℕ) :
    ((((OutOfDomainSample.eq F κ).block s).collisionProbBound L : ℚ) : ℝ) ≤
      ((L.choose 2 * (2 ^ κ - 1) ^ s : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ s := by
  simp only [OutOfDomainSample.collisionProbBound, OutOfDomainSample.block_maxCollisions,
    OutOfDomainSample.eq, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have key : (κ : ℝ) * (Fintype.card F : ℝ) ^ (κ - 1) / (Fintype.card F : ℝ) ^ κ ≤
      ((2 : ℝ) ^ κ - 1) / Fintype.card F := by
    rw [div_le_div_iff₀ (by positivity) hq]
    rcases Nat.eq_zero_or_pos κ with rfl | hκ
    · simp
    · have h1 : (Fintype.card F : ℝ) ^ (κ - 1) * Fintype.card F = (Fintype.card F : ℝ) ^ κ := by
        rw [← pow_succ, Nat.sub_add_cancel hκ]
      have h2 : (κ : ℝ) ≤ 2 ^ κ - 1 := by
        have : κ + 1 ≤ 2 ^ κ := Nat.lt_two_pow_self
        have : ((κ + 1 : ℕ) : ℝ) ≤ ((2 ^ κ : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      calc (κ : ℝ) * (Fintype.card F : ℝ) ^ (κ - 1) * Fintype.card F
          = κ * (Fintype.card F : ℝ) ^ κ := by rw [mul_assoc, h1]
        _ ≤ _ := by gcongr
  have h2k : (1 : ℝ) ≤ 2 ^ κ := one_le_pow₀ (by norm_num)
  rw [show ((2 : ℝ) ^ κ - 1) = (((2 ^ κ - 1 : ℕ) : ℕ) : ℝ) by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring] at key
  rw [mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow]
  gcongr

theorem whirErrorSum_le (En : Encoder F) {k c n : ℕ} (P : IParams F k c n)
    (cs : ICert P) :
    whirErrorSum (whirSpec' En P) (whirBounds En P cs) (whirErrors P cs) ≤ iErrorBound P cs := by
  induction cs with
  | @close k c n D t A L =>
    change 0 + (_ + acfy24MissErr n t A + 0 + 0) ≤ _
    rw [zero_add, add_zero, add_zero]
    exact add_le_add (sum_fold_le D k c t A L) le_rfl
  | @level k k' c' n n' D p rest A L tail ih =>
    change (levelErrorSum _ (levelBounds En (c' := c') D rest.domain p.ood p.queries
      A L tail.thr tail.list) (stageErrors D k (k' + c') p.queries A) + _) + _ ≤ _
    rw [add_assoc]
    refine add_le_add ?_ ih
    simp only [levelErrorSum, levelBounds, levelBatchError, Interleaved.levelSpec, oodStageErrorSum,
      batchError, evasionError, BatchSchedule.power_evasionProbBound,
      Rat.cast_div, Rat.cast_natCast]
    gcongr
    all_goals first
      | exact sum_fold_le D k (k' + c') p.queries A L
      | exact ood_le _ _ _
      | exact le_of_eq rfl
      | omega

/-- **The errors along every path** of the interleaved model sum to at most `iErrorBound`. -/
theorem rbrError_sum_le (En : Encoder F) {k c n : ℕ} (P : IParams F k c n) (cs : ICert P)
    (path : FreeM.Path (whirSpec (whirSpec' En P))) :
    ∑ c ∈ challengeNodesOn oracleRoles (whirSpec (whirSpec' En P)) path,
        whirRbrError (whirSpec' En P) (whirBounds En P cs) (whirErrors P cs) c ≤
      iErrorBound P cs :=
  (whirRbrError_sum_le _ _ _ path).trans (whirErrorSum_le En P cs)

open Composition.Ziren.Ark.Bound in
/-- **`iErrorBound` of a Ziren shape is at most `boundR`.** -/
theorem ierrorBound_le {m : ℕ} (D : ∀ j, j ≤ m → (Fin (2 ^ j) ↪ F))
    (cert : Word → ℕ × ℕ) (fold : Word → ℝ) (hf0 : ∀ w, 0 ≤ fold w) :
    ∀ (s : Shape) (h : s.Folded m), s.Chained →
      (∀ w ∈ s.words, acfy24FoldBound (Fintype.card F) (2 ^ w.folded) (2 ^ w.code - 1)
        (cert w).1 ≤ ENNReal.ofReal (fold w)) →
      iErrorBound (toIParams D s h).2.2.2 (toICert D cert s h) ≤
        ENNReal.ofReal (boundR (Fintype.card F) cert fold s)
  | .close w t, h, _, hf => by
    have hq : 0 < Fintype.card F := Fintype.card_pos
    show acfy24FoldBoundSum _ w.rows w.code w.folded _ _ + acfy24MissErr _ _ _ ≤ _
    rw [boundR, ENNReal.ofReal_add (by have := hf0 w; positivity) (by positivity)]
    gcongr
    · exact foldSum_le _ _ _ _ _ _ hq _ (hf0 w) (hf w (by simp [Shape.words]))
    · exact le_rfl
  | .level w s t rest, h, chain, hf => by
    have hq : 0 < Fintype.card F := Fintype.card_pos
    have ih := ierrorBound_le D cert fold hf0 rest (Shape.folded_level h).2 chain.2
      (fun v hv => hf v (by simp [Shape.words, hv]))
    obtain ⟨h1, -, h3⟩ := toIParams_fst D rest (Shape.folded_level h).2
    have e : (toIParams D rest (Shape.folded_level h).2).1 +
        (toIParams D rest (Shape.folded_level h).2).2.1 = w.code := by
      have := h3 chain.2; have := chain.1; omega
    have hl := toICert_list D cert rest (Shape.folded_level h).2
    show acfy24FoldBoundSum _ w.rows (_ + _) w.folded _ _ +
        ENNReal.ofReal (((_ : ℕ) : ℝ) / _) + acfy24MissErr _ _ _ +
        ((toICert D cert rest _).list : ENNReal) * ENNReal.ofReal (((s + t : ℕ) : ℝ) / _) +
        iErrorBound _ (toICert D cert rest _) ≤ _
    rw [e, hl, boundR]
    have q0 : (0 : ℝ) ≤ Fintype.card F := by positivity
    have n0 := boundR_nonneg _ cert fold q0 hf0 rest
    have f0 := hf0 w
    rw [ENNReal.ofReal_add (by positivity) n0, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · exact foldSum_le _ _ _ _ _ _ hq _ f0 (hf w (by simp [Shape.words]))
    · exact le_of_eq (by unfold acfy24MissErr; rfl)
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end Composition.Ziren.Ark.IBound
