module

public import Composition.Ziren.Ark.Params

/-!
# Evaluating ArkLib's closed-form error bound for a shape

`acfy24ErrorBound` is ArkLib's closed form above the sum of the round-by-round errors
(`acfy24ErrorSum_le`). This file bounds it by a real expression `boundR` over the shape, so a
concrete schedule can be evaluated by `norm_num`.

- `errorBound_le`: for a chained shape whose fold terms are each bounded by `fold w`, the error
  bound is at most `ENNReal.ofReal (boundR …)`.
- `foldBound_unique`: in the unique-decoding regime the fold term is `2 ^ n / |F|`.
- `foldBound_johnson_le`: in the Johnson regime, with a threshold at least `(7/6) · hi · 2 ^ n`
  for some `hi ≥ √ρ₋`, the multiplicity is 3. The fold term is then at most the exception count,
  with `μ` replaced by `⌈(7/2)/lo⌉ - 1` for some `lo ≤ √ρ₋`, divided by `|F|`.
-/

@[expose] public section

open Whir Whir.ACFY24 Domain ReedSolomon.HiddenDerivative
open Composition.Ziren.ACFY24

namespace Composition.Ziren.Ark.Bound

/-- The real upper bound of `acfy24ErrorBound`: per word, the fold terms `k (fold + 2 L / q)` and
    the miss term `(A / 2 ^ n) ^ t`; per level also the OOD collision term
    `C(L', 2) (2 ^ c - 1) ^ s / q ^ s` and the batching term `L' (s + t) / q`. -/
noncomputable def boundR (q : ℝ) (cert : Word → ℕ × ℕ) (fold : Word → ℝ) : Shape → ℝ
  | .close w t => w.rows * (fold w + (cert w).2 * 2 / q) + ((cert w).1 / 2 ^ w.folded) ^ t
  | .level w s t rest =>
    w.rows * (fold w + (cert w).2 * 2 / q) +
      ((cert rest.word).2.choose 2 * (2 ^ w.code - 1) ^ s : ℕ) / q ^ s +
      ((cert w).1 / 2 ^ w.folded) ^ t +
      (cert rest.word).2 * ((s + t : ℕ) / q) + boundR q cert fold rest

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem natMul_div (a : ℕ) (q : ℕ) (hq : 0 < q) :
    (a : ENNReal) * 2 / q = ENNReal.ofReal (a * 2 / q) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hq), ENNReal.ofReal_mul (by positivity)]
  simp

theorem foldSum_le (q k c n A L : ℕ) (hq : 0 < q) (f : ℝ) (hf : 0 ≤ f)
    (h : acfy24FoldBound q (2 ^ n) (2 ^ c - 1) A ≤ ENNReal.ofReal f) :
    acfy24FoldBoundSum q k c n A L ≤ ENNReal.ofReal (k * (f + L * 2 / q)) := by
  unfold acfy24FoldBoundSum
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_add hf (by positivity), ← natMul_div L q hq]
  gcongr

theorem boundR_nonneg (q : ℝ) (cert : Word → ℕ × ℕ) (fold : Word → ℝ) (hq : 0 ≤ q)
    (hf0 : ∀ w, 0 ≤ fold w) : ∀ s, 0 ≤ boundR q cert fold s
  | .close w t => by have := hf0 w; simp only [boundR]; positivity
  | .level w s t rest => by
    have := hf0 w; have := boundR_nonneg q cert fold hq hf0 rest; simp only [boundR]; positivity

theorem errorBound_le {m : ℕ} (D : ∀ j, j ≤ m → SmoothCosetFftDomain j F)
    (cert : Word → ℕ × ℕ) (fold : Word → ℝ) (hf0 : ∀ w, 0 ≤ fold w) :
    ∀ (s : Shape) (h : s.Smooth m), s.Chained →
      (∀ w ∈ s.words, acfy24FoldBound (Fintype.card F) (2 ^ w.folded) (2 ^ w.code - 1)
        (cert w).1 ≤ ENNReal.ofReal (fold w)) →
      acfy24ErrorBound (toParams D s h).2.2.2 (toCert D cert s h) ≤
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
    have ih := errorBound_le D cert fold hf0 rest (Shape.smooth_level h).2 chain.2
      (fun v hv => hf v (by simp [Shape.words, hv]))
    obtain ⟨h1, -, h3⟩ := toParams_fst D rest (Shape.smooth_level h).2
    have e : (toParams D rest (Shape.smooth_level h).2).1 +
        (toParams D rest (Shape.smooth_level h).2).2.1 = w.code := by
      have := h3 chain.2; have := chain.1; omega
    have hl := toCert_list D cert rest (Shape.smooth_level h).2
    show acfy24FoldBoundSum _ w.rows (_ + _) w.folded _ _ +
        ENNReal.ofReal (((_ : ℕ) : ℝ) / _) + acfy24MissErr _ _ _ +
        ((toCert D cert rest _).list : ENNReal) * ENNReal.ofReal (((s + t : ℕ) : ℝ) / _) +
        acfy24ErrorBound _ (toCert D cert rest _) ≤ _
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

/-- **Unique decoding.** Below half the distance the fold term is `N / q`. -/
theorem foldBound_unique {q N d A : ℕ} (h : N + d < 2 * A ∧ d + 2 ≤ N) :
    acfy24FoldBound q N d A = ENNReal.ofReal ((N : ℝ) / q) := by
  simp [acfy24FoldBound, h]

/-- The exception count with multiplicity 3 and `μ` from a lower bound `lo` of `√ρ₋`. -/
noncomputable def johnsonCount3 (N d A : ℕ) (lo : ℝ) : ℝ :=
  let μ := ⌈(7 / 2 : ℝ) / lo⌉₊ - 1
  let h := ⌈(7 / 2 : ℝ) ^ 2 / (3 * ((d : ℝ) / N))⌉₊ - 1
  (2 * μ - 1 : ℕ) * h + johnsonTheta N d A * (h + μ + 4 * d * μ * h) + (N - d - 1 : ℕ) * μ

/-- **Johnson regime.** If `lo ≤ √ρ₋ ≤ hi` and the threshold is at least `(7/6) hi N`, ArkLib's
    multiplicity is 3 and the fold term is at most `johnsonCount3 N d A lo / q`. -/
theorem foldBound_johnson_le {q N d A : ℕ} {lo hi : ℝ} (hU : ¬ (N + d < 2 * A ∧ d + 2 ≤ N))
    (hJ : 1 ≤ d ∧ d + 2 ≤ N ∧ d * N < A ^ 2) (hlo : 0 < lo) (hlo2 : lo ^ 2 ≤ (d : ℝ) / N)
    (hhi : 0 ≤ hi) (hhi2 : (d : ℝ) / N ≤ hi ^ 2) (hA : 7 * hi * N ≤ 6 * A) :
    acfy24FoldBound q N d A ≤ ENNReal.ofReal (johnsonCount3 N d A lo / q) := by
  unfold acfy24FoldBound
  rw [if_neg hU, if_pos hJ]
  refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hN : (0 : ℝ) < N := by have := hJ.2.1; exact_mod_cast (by omega : 0 < N)
  set sq := √(johnsonRhoMinus N d) with hsq
  have hs_lo : lo ≤ sq := Real.le_sqrt_of_sq_le hlo2
  have hs_hi : sq ≤ hi := by
    rw [hsq, johnsonRhoMinus]; exact Real.sqrt_le_iff.mpr ⟨hhi, hhi2⟩
  have hs0 : 0 < sq := hlo.trans_le hs_lo
  have hη : 0 < (A : ℝ) / N - sq := by
    have : 7 * sq * N ≤ 6 * A := le_trans (by gcongr) hA
    rw [sub_pos, lt_div_iff₀ hN]; nlinarith
  have hM : johnsonM N d ((A : ℝ) / N - sq) = 3 := by
    unfold johnsonM
    rw [← hsq]
    have : sq / (2 * ((A : ℝ) / N - sq)) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have : 7 * sq * N ≤ 6 * A := le_trans (by gcongr) hA
      have : 7 * sq ≤ 6 * ((A : ℝ) / N) := by rw [mul_div_assoc', le_div_iff₀ hN]; linarith
      linarith
    exact max_eq_right (Nat.ceil_le.mpr (by exact_mod_cast this))
  have hT : johnsonT N d ((A : ℝ) / N - sq) = 7 / 2 := by
    rw [johnsonT, hM]; norm_num
  have hmu : johnsonMu N d ((A : ℝ) / N - sq) ≤ ⌈(7 / 2 : ℝ) / lo⌉₊ - 1 := by
    unfold johnsonMu
    rw [hT, ← hsq]
    exact Nat.sub_le_sub_right (Nat.ceil_mono (div_le_div_of_nonneg_left (by norm_num) hlo hs_lo)) 1
  have hh : johnsonH N d ((A : ℝ) / N - sq) =
      ⌈(7 / 2 : ℝ) ^ 2 / (3 * ((d : ℝ) / N))⌉₊ - 1 := by
    unfold johnsonH; rw [hT, johnsonRhoMinus]
  unfold johnsonExceptionCount johnsonCount3
  simp only []
  rw [hh]
  have hθ : 0 ≤ johnsonTheta N d A := by unfold johnsonTheta; positivity
  have c1 : ((2 * johnsonMu N d ((A : ℝ) / N - sq) - 1 : ℕ) : ℝ) ≤
      ((2 * (⌈(7 / 2 : ℝ) / lo⌉₊ - 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hmu) 1
  have c2 : (johnsonMu N d ((A : ℝ) / N - sq) : ℝ) ≤ ((⌈(7 / 2 : ℝ) / lo⌉₊ - 1 : ℕ) : ℝ) := by
    exact_mod_cast hmu
  gcongr

end Composition.Ziren.Ark.Bound
