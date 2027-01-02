module

public import Composition.Ziren.Ark.NodeBound
public import Composition.Ziren.Ark.IBound
public import Composition.Ziren.Ark.InterleavedParams

/-!
# Per-node conditions on the interleaved model

`Holds` lists, level by level, the stage terms of the interleaved model of `Interleaved.lean`
against their grinding bits. The terms are ArkLib's fold bound plus the claim term at each fold
challenge, the OOD collision term, the miss error at the positions, and the batching term.
`iGood_whirGood` proves ArkLib's per-stage conditions `WhirGood` from them, so `whir_node_good`
and `whir_fiatShamir_nodeBits` apply.
-/

@[expose] public section

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp
  PFunctor CompPoly Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved
  Composition.Ziren.Ark.NodeBound
open scoped ENNReal

namespace Composition.Ziren.Ark.IGood

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

theorem good_mono {e e' : ℝ≥0∞} {b : ℕ} (h : e ≤ e') (h' : Good e' b) : Good e b := by
  unfold Good at *; exact (mul_le_mul_left h _).trans h'

/-- The fold-challenge term of a word with `c` code bits on `2 ^ n` points. -/
noncomputable def foldTerm (n c A L : ℕ) : ℝ≥0∞ :=
  acfy24FoldBound (Fintype.card F) (2 ^ n) (2 ^ c - 1) A + L * 2 / Fintype.card F

/-- **The stage terms against their bits.** `bs i` holds the fold bits (indexed by ArkLib's
    round) and the query bits of level `i`; `(cfb, cqb)` those of the closing stage. -/
def Holds : {k c n : ℕ} → (P : IParams F k c n) → ICert P → LevelBitsSeq → (ℕ → ℕ) → ℕ → Prop
  | k, c, n, _, @ICert.close _ _ _ _ _ _ t A L, _, cfb, cqb =>
    (∀ j : Fin k, Good (foldTerm (F := F) n c A L) (cfb j)) ∧ Good (acfy24MissErr n t A) cqb
  | k, _, n, _, @ICert.level _ _ _ k' c' _ _ _ p _ A L tail, bs, cfb, cqb =>
    (∀ j : Fin k, Good (foldTerm (F := F) n (k' + c') A L) ((bs 0).1 j)) ∧
    Good (ENNReal.ofReal (((tail.list.choose 2 * (2 ^ (k' + c') - 1) ^ p.ood : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ^ p.ood)) 0 ∧
    Good (acfy24MissErr n p.queries A) (bs 0).2 ∧
    Good (tail.list * ENNReal.ofReal (((p.ood + p.queries : ℕ) : ℝ) / Fintype.card F)) 0 ∧
    Holds _ tail (bs ∘ Nat.succ) cfb cqb

theorem fold_le {n : ℕ} (D : Fin (2 ^ n) ↪ F) (k c t A L : ℕ) (j : ℕ) :
    foldChalError (FoldingRound.scalar F (Fin (2 ^ n)) c) ((stageErrors D k c t A).main j) L ≤
      foldTerm (F := F) n c A L := by
  simp only [foldChalError, StageErrors.main, stageErrors, foldThr, FoldingRound.scalar,
    Option.getD_none, mul_zero, add_zero, foldTerm]
  gcongr
  · exact IBound.scalarMcaError_le_foldBound D _ _
  · norm_num

theorem pre_zero {n : ℕ} (D : Fin (2 ^ n) ↪ F) (k c t A : ℕ) (j : ℕ) :
    (stageErrors D k c t A).pre j = 0 := rfl

variable (En : Encoder F)

/-- **`Holds` gives ArkLib's per-stage conditions** on the interleaved model. -/
theorem iGood_whirGood {k c n : ℕ} (P : IParams F k c n) (cs : ICert P) (bs : LevelBitsSeq)
    (cfb : ℕ → ℕ) (cqb : ℕ) (h : Holds P cs bs cfb cqb) :
    WhirGood (whirSpec' En P) (whirBounds En P cs) (whirErrors P cs) bs cfb cqb := by
  induction cs generalizing bs with
  | @close k c n D t A L =>
    refine ⟨trivial, fun j => good_zero _, fun j => good_mono (fold_le D k c t A L j) (h.1 j),
      h.2, fun _ => good_zero 0, fun _ => good_zero 0⟩
  | @level k k' c' n n' D p rest A L tail ih =>
    obtain ⟨hf, ho, hm, hb, hr⟩ := h
    obtain ⟨hl, hc⟩ := ih (bs ∘ Nat.succ) hr
    refine ⟨⟨⟨fun j => good_zero _, fun j => good_mono (fold_le D k (k' + c') p.queries A L j) (hf j),
      ?_, hm, ?_⟩, hl⟩, hc⟩
    · intro c
      refine combineDraw_pred oracleRoles (fun x => Good x 0) _ _ _ _ (fun _ => ?_)
        (fun _ _ => good_zero 0) c
      refine good_mono ?_ ho
      apply ENNReal.ofReal_le_ofReal
      exact IBound.ood_le (F := F) _ _ tail.list
    · refine good_mono (le_of_eq ?_) hb
      simp only [levelBatchError, Interleaved.levelSpec, levelBounds, batchError, evasionError,
        BatchSchedule.power_evasionProbBound, Rat.cast_div, Rat.cast_natCast]
      rw [show 1 + p.ood + p.queries - 1 = p.ood + p.queries by omega]
      rfl

/-- A real term `x` meets the target after `b` bits: `x · 2 ^ 128 ≤ 2 ^ b`. -/
def RGood (x : ℝ) (b : ℕ) : Prop := x * 2 ^ 128 ≤ 2 ^ b

theorem good_of_rgood {e : ℝ≥0∞} {x : ℝ} {b : ℕ} (hx : 0 ≤ x) (he : e ≤ ENNReal.ofReal x)
    (h : RGood x b) : Good e b := by
  refine good_mono he ?_
  unfold Good RGood at *
  have h2 : ((2 : ℝ≥0∞) ^ b)⁻¹ = ENNReal.ofReal ((2 ^ b)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
  have h3 : ((2 : ℝ≥0∞) ^ 128)⁻¹ = ENNReal.ofReal ((2 ^ 128)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
  rw [h2, h3, ← ENNReal.ofReal_mul hx]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- **The stage terms of a shape against their bits**, in real numbers, with fold terms bounded
    by `fold w`. -/
def ShapeGood (q : ℝ) (cert : Word → ℕ × ℕ) (fold : Word → ℝ) :
    Shape → LevelBitsSeq → (ℕ → ℕ) → ℕ → Prop
  | .close w t, _, cfb, cqb =>
    (∀ j : Fin w.rows, RGood (fold w + (cert w).2 * 2 / q) (cfb j)) ∧
      RGood (((cert w).1 / 2 ^ w.folded) ^ t) cqb
  | .level w s t rest, bs, cfb, cqb =>
    (∀ j : Fin w.rows, RGood (fold w + (cert w).2 * 2 / q) ((bs 0).1 j)) ∧
      RGood (((cert rest.word).2.choose 2 * (2 ^ w.code - 1) ^ s : ℕ) / q ^ s) 0 ∧
      RGood (((cert w).1 / 2 ^ w.folded) ^ t) (bs 0).2 ∧
      RGood ((cert rest.word).2 * ((s + t : ℕ) / q)) 0 ∧
      ShapeGood q cert fold rest (bs ∘ Nat.succ) cfb cqb

theorem foldTerm_le (n c A L : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hf : acfy24FoldBound (Fintype.card F) (2 ^ n) (2 ^ c - 1) A ≤ ENNReal.ofReal x) :
    foldTerm (F := F) n c A L ≤ ENNReal.ofReal (x + L * 2 / Fintype.card F) := by
  rw [ENNReal.ofReal_add hx (by positivity), ← Bound.natMul_div _ _ Fintype.card_pos]
  exact add_le_add hf le_rfl

/-- **`ShapeGood` gives `Holds`** on the interleaved parameters of a shape. -/
theorem holds_of_shapeGood {m : ℕ} (D : ∀ j, j ≤ m → (Fin (2 ^ j) ↪ F))
    (cert : Word → ℕ × ℕ) (fold : Word → ℝ) (hf0 : ∀ w, 0 ≤ fold w) :
    ∀ (s : Shape) (h : s.Folded m) (bs : LevelBitsSeq) (cfb : ℕ → ℕ) (cqb : ℕ), s.Chained →
      (∀ w ∈ s.words, acfy24FoldBound (Fintype.card F) (2 ^ w.folded) (2 ^ w.code - 1)
        (cert w).1 ≤ ENNReal.ofReal (fold w)) →
      ShapeGood (Fintype.card F) cert fold s bs cfb cqb →
      Holds (toIParams D s h).2.2.2 (toICert D cert s h) bs cfb cqb
  | .close w t, h, bs, cfb, cqb, _, hf, hg => by
    have f0 := hf0 w
    refine ⟨fun j => good_of_rgood (by positivity)
      (foldTerm_le _ _ _ _ _ f0 (hf w (by simp [Shape.words]))) (hg.1 j), ?_⟩
    exact good_of_rgood (by positivity) le_rfl hg.2
  | .level w s t rest, h, bs, cfb, cqb, chain, hf, hg => by
    have ih := holds_of_shapeGood D cert fold hf0 rest (Shape.folded_level h).2 (bs ∘ Nat.succ)
      cfb cqb chain.2 (fun v hv => hf v (by simp [Shape.words, hv])) hg.2.2.2.2
    obtain ⟨h1, -, h3⟩ := toIParams_fst D rest (Shape.folded_level h).2
    have e : (toIParams D rest (Shape.folded_level h).2).1 +
        (toIParams D rest (Shape.folded_level h).2).2.1 = w.code := by
      have := h3 chain.2; have := chain.1; omega
    have hl := toICert_list D cert rest (Shape.folded_level h).2
    have f0 := hf0 w
    obtain ⟨g1, g2, g3, g4, -⟩ := hg
    refine ⟨fun j => ?_, ?_, ?_, ?_, ih⟩
    · refine good_of_rgood (by positivity) (foldTerm_le _ _ _ _ _ f0 ?_) (g1 j)
      show acfy24FoldBound _ _ (2 ^ (_ + _) - 1) _ ≤ _
      rw [e]; exact hf w (by simp [Shape.words])
    · refine good_of_rgood (by positivity) (le_of_eq ?_) g2
      show ENNReal.ofReal ((((toICert D cert rest _).list.choose 2 *
        (2 ^ (_ + _) - 1) ^ s : ℕ) : ℝ) / _) = _
      rw [e, hl]
    · exact good_of_rgood (by positivity) le_rfl g3
    · refine good_of_rgood (by positivity) (le_of_eq ?_) g4
      show ((toICert D cert rest _).list : ℝ≥0∞) * ENNReal.ofReal (((s + t : ℕ) : ℝ) / _) = _
      rw [hl, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end Composition.Ziren.Ark.IGood
