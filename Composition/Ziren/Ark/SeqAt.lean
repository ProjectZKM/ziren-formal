module

public import Composition.Ziren.Ark.Seq
public import Composition.Ziren.Ark.NodeRel
public import Composition.Ziren.Ark.Grind.Compress

/-!
# The sequential order with a per-node target above `2^-128`

`Seq.fsGrind` needs the single-sample collision term `C(L, 2) · κ / |F|` to be at most `2^-128`
at every level (`Seq.OodShape`). This file states the same theorem for a target `T ≥ 2^-128`:
the collision terms are at most `T` (`OodShapeAt`), every other stage term meets `2^-128` as
before (`IGood.ShapeGood`), and the Fiat–Shamir error is `(Q + k) · T` (`fsGrindAt`).

`Compress.fs` is the instance for the compress schedule with `T = 105 · 2^-128`: its third
level has collision term between `104.3 · 2^-128` and `104.4 · 2^-128`
(`Evaluated.Compress.seq2`).
-/

@[expose] public section

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp
  OracleSpec PFunctor CompPoly Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved
  Composition.Ziren.Ark.NodeBound Composition.Ziren.Ark.IGood Spec.Ziren.Whir
  Composition.Ziren.Ark.ScheduleBits
open scoped ENNReal

open Composition.Ziren.Ark.NodeRel

namespace Composition.Ziren.Ark.Seq.At

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (En : Encoder F)

/-- The collision term of every level is at most `tgt`. -/
def OodHoldsAt (tgt : ℝ≥0∞) : {k c n : ℕ} → (P : IParams F k c n) → ICert P → Prop
  | _, _, _, _, .close _ _ => True
  | _, _, _, _, @ICert.level _ _ _ k' c' _ _ _ _ _ _ _ tail =>
    GoodAt tgt
      (ENNReal.ofReal ((OutOfDomainSample.eq F (k' + c')).collisionProbBound tail.list)) 0 ∧
      OodHoldsAt tgt _ tail

variable [SampleableType F]

/-- **`Holds` and `OodHoldsAt` give the per-stage conditions at target `tgt`.** -/
theorem whirRel {tgt : ℝ≥0∞} (ht : ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ tgt) {k c n : ℕ} (P : IParams F k c n)
    (cs : ICert P) (bs : LevelBitsSeq)
    (cfb : ℕ → ℕ) (cqb : ℕ) (h : Holds P cs bs cfb cqb) (ho : OodHoldsAt tgt P cs) :
    WhirRel (GoodAt tgt) (whirSpec' En P) (whirBounds En P cs) (whirErrors P cs) bs cfb cqb := by
  induction cs generalizing bs with
  | @close k c n D t A L =>
    refine ⟨trivial, fun j => goodAt_zero tgt _,
      fun j => goodAt_of_good ht (good_mono (fold_le D k c t A L j) (h.1 j)),
      goodAt_of_good ht h.2, fun _ => goodAt_zero tgt 0, fun _ => goodAt_zero tgt 0⟩
  | @level k k' c' n n' D p rest A L tail ih =>
    obtain ⟨hf, -, hm, hb, hr⟩ := h
    obtain ⟨hl, hc⟩ := ih (bs ∘ Nat.succ) hr ho.2
    refine ⟨⟨⟨fun j => goodAt_zero tgt _,
      fun j => goodAt_of_good ht (good_mono (fold_le D k (k' + c') p.queries A L j) (hf j)),
      ?_, goodAt_of_good ht hm, ?_⟩, hl⟩, hc⟩
    · intro c
      refine combineDraw_pred oracleRoles (fun x => GoodAt tgt x 0) _ _ _ _ ?_
        (fun _ _ => goodAt_zero tgt 0) c
      refine repeatNodes_pred oracleRoles (fun x => GoodAt tgt x 0) _ _ _ _ (fun i _ => ?_)
        (fun _ => goodAt_zero tgt 0)
      split_ifs
      · exact ho.1
      · exact goodAt_zero tgt 0
    · refine goodAt_of_good ht (good_mono (le_of_eq ?_) hb)
      simp only [levelBatchError, Seq.levelSpec, batchError, evasionError,
        BatchSchedule.power_evasionProbBound, Rat.cast_div, Rat.cast_natCast]
      rw [show 1 + p.ood + p.queries - 1 = p.ood + p.queries by omega]
      rfl

/-- The single-sample collision term of a shape is at most `T` at every level. -/
def OodShapeAt (T q : ℝ) (cert : Word → ℕ × ℕ) : Shape → Prop
  | .close _ _ => True
  | .level w _ _ rest =>
    (((cert rest.word).2.choose 2 * w.code : ℕ) : ℝ) / q ≤ T ∧ OodShapeAt T q cert rest

omit [DecidableEq F] [SampleableType F] in
theorem oodHoldsAt_of_shape (T : ℝ) {m : ℕ} (D : ∀ j, j ≤ m → (Fin (2 ^ j) ↪ F))
    (cert : Word → ℕ × ℕ) :
    ∀ (s : Shape) (h : s.Folded m), s.Chained → OodShapeAt T (Fintype.card F) cert s →
      OodHoldsAt (ENNReal.ofReal T) (toIParams D s h).2.2.2 (toICert D cert s h)
  | .close _ _, _, _, _ => trivial
  | .level w s t rest, h, chain, hg => by
    obtain ⟨h1, -, h3⟩ := toIParams_fst D rest (Shape.folded_level h).2
    have e : (toIParams D rest (Shape.folded_level h).2).1 +
        (toIParams D rest (Shape.folded_level h).2).2.1 = w.code := by
      have := h3 chain.2; have := chain.1; omega
    have hl := toICert_list D cert rest (Shape.folded_level h).2
    refine ⟨?_, oodHoldsAt_of_shape T D cert rest _ chain.2 hg.2⟩
    unfold GoodAt
    rw [pow_zero, inv_one, mul_one]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hg.1)
    show (((OutOfDomainSample.eq F (_ + _)).collisionProbBound
      (toICert D cert rest _).list : ℚ) : ℝ) ≤ _
    rw [e, hl]
    exact ood_seq_le _ _

section Ziren

variable (En : Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5)

/-- **The per-schedule Fiat–Shamir claim for the sequential order at target `tgt`.** The
    statement of `Seq.FSGrind` with error `(Q + k) · tgt`. -/
def FSGrindAt (cfg : Config) (cert : Word → ℕ × ℕ) (s : Shape) (h : s.Folded 24) (k : ℕ)
    (tgt : ℝ≥0∞) : Prop :=
  whirChallenges (W En φ s h) = k ∧
  ∀ [∀ c, SampleableType (challengeSpec plainRoles (whirSpec (W En φ s h)).toPlain c)]
    (Nonce : ChallengeNode plainRoles (whirSpec (W En φ s h)).toPlain → Type)
    [DecidableEq (ExtractInput KoalaBear.Ext5 ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain φ) s h).2.2.1)⟩
      (toIParams (GenOrder.zirenDomain φ) s h).1 (toIParams (GenOrder.zirenDomain φ) s h).2.1)]
    [DecidableEq (ChallengeNode plainRoles
      ((whirSpec (W En φ s h)).toPlain.withGrinding (checks En φ cfg s h) Nonce))]
    [∀ c, SampleableType (challengeSpec plainRoles
      ((whirSpec (W En φ s h)).toPlain.withGrinding (checks En φ cfg s h) Nonce) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path
      ((whirSpec (W En φ s h)).toPlain.withGrinding (checks En φ cfg s h) Nonce))) → Type}
    (Dec : ExtractInput KoalaBear.Ext5 ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain φ) s h).2.2.1)⟩
      (toIParams (GenOrder.zirenDomain φ) s h).1 (toIParams (GenOrder.zirenDomain φ) s h).2.1 →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (FreeM.Path
          ((whirSpec (W En φ s h)).toPlain.withGrinding (checks En φ cfg s h) Nonce)))
        (roles := plainRoles) (ProverOut := ProverOut) (ExtractOutput (W En φ s h)) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput KoalaBear.Ext5
      ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain φ) s h).2.2.1)⟩
      (toIParams (GenOrder.zirenDomain φ) s h).1 (toIParams (GenOrder.zirenDomain φ) s h).2.1 ×
      ChallengeNode plainRoles
        ((whirSpec (W En φ s h)).toPlain.withGrinding (checks En φ cfg s h) Nonce))) → Prop)
    [DecidablePred counts], (∀ key, counts (.inr (.inr key))) →
    NARG.Verifier.knowledgeSoundness
      ((oracleVerifier (whir (W En φ s h))).toPlain.withGrinding
        (checks En φ cfg s h) Nonce).fiatShamir
      (world.prod (.cached _)) counts
      (whirInRel (icode En (GenOrder.zirenP φ s h).domain _)
        _ (toICert (GenOrder.zirenDomain φ) cert s h).thr)
      (whirOutRel (W En φ s h).close.terminalMode) Dec
      (fun q => (q + k : ℕ) * tgt)

/-- **Fiat–Shamir knowledge soundness with Ziren's grinding, sequential order, at a target
    `T ≥ 2^-128`.** The hypotheses of `Seq.fsGrind`, with the single-sample condition at `T`. -/
theorem fsGrindAt (cfg : Config) (cert : Word → ℕ × ℕ) (fold : Word → ℝ)
    (hf0 : ∀ w, 0 ≤ fold w) (s : Shape) (h : s.Folded 24) (hc : s.Chained) (hfit : s.Fits)
    (hs : s.Sampled) (ok : Certified cert s)
    (hfold : ∀ w ∈ s.words, acfy24FoldBound (Fintype.card KoalaBear.Ext5) (2 ^ w.folded)
      (2 ^ w.code - 1) (cert w).1 ≤ ENNReal.ofReal (fold w))
    (hgood : ShapeGood (Fintype.card KoalaBear.Ext5) cert fold s (schedBits cfg)
      (closeFoldBits cfg) cfg.finalPow)
    (T : ℝ) (hT : ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ ENNReal.ofReal T)
    (hood : OodShapeAt T (Fintype.card KoalaBear.Ext5) cert s)
    (k : ℕ) (hk : whirChallenges (W En φ s h) = k) :
    FSGrindAt En φ cfg cert s h k (ENNReal.ofReal T) := by
  refine ⟨hk, ?_⟩
  intro _ Nonce _ _ _ world _ _ Dec counts _ hcounts
  have := whir_fiatShamir_nodeBitsAt _ _ _
    (whirSecurity En _ _ (toICert_secure _ cert s h hc hfit hs ok)) _ _ _ (ENNReal.ofReal T)
    (whirRel En hT _ _ _ _ _
      (holds_of_shapeGood _ cert fold hf0 s h _ _ _ hc hfold hgood)
      (oodHoldsAt_of_shape T _ cert s h hc hood))
    Nonce world Dec counts hcounts
  rwa [hk] at this

end Ziren

namespace Compress
open Grind.Compress

theorem ood : OodShapeAt (105 * 2 ^ (-128 : ℤ)) (Fintype.card KoalaBear.Ext5) cert S := by
  rw [card_q]
  refine ⟨?_, ?_, ?_, trivial⟩ <;>
    simp only [Shape.word, cert, q, KoalaBear.fieldSize] <;>
    (rw [Nat.choose_two_right]; norm_num)

theorem target : ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ ENNReal.ofReal (105 * 2 ^ (-128 : ℤ)) := by
  rw [show ((2 : ℝ≥0∞) ^ 128)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ (-128 : ℤ)) by
    rw [zpow_neg, ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num [ENNReal.ofReal_pow]]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem challenges (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) : whirChallenges (Seq.W En φ S hF) = 41 := by
  simp [Seq.W, GenOrder.zirenP, S, toIParams, Seq.whirSpec', whirChallenges,
    whirLevelsChallenges, levelChallenges, closeChallenges, oodStageChallenges, closeCheckMoves,
    tailChallenges]

/-- **Fiat–Shamir with grinding for the compress schedule, sequential order**: 41 challenges
    per path, error `(Q + 41) · 105 · 2^-128`. -/
theorem fs (En : Interleaved.Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    FSGrindAt En φ Generated.compress cert S hF 41 (ENNReal.ofReal (105 * 2 ^ (-128 : ℤ))) :=
  fsGrindAt En φ _ cert fold fold_nonneg S hF (by decide) (by decide) (by decide) certified
    hfold good _ target ood 41 (challenges En φ)

end Compress

end Composition.Ziren.Ark.Seq.At
