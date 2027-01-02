module

public import Composition.Ziren.Ark.SingleMulti
public import Composition.Ziren.Ark.SinglePlain
public import Composition.Ziren.Ark.BatchSound
public import Composition.Ziren.Ark.Grind.Compress

/-!
# One probability statement for Ziren's verifier model

The earlier statements are about ArkLib's verifier: its Fiat–Shamir transform with grinding is
knowledge sound, and a transcript that Ziren's equations accept is one that it accepts. This
file states the bound for a verifier whose decision is Ziren's.

* `restrict V acc` is the plain verifier that accepts a transcript exactly when `acc` holds and
  `V` accepts, with the output of `V`. A knowledge state function of `V` is one of
  `restrict V acc` (`restrict_rbr`), so ArkLib's Fiat–Shamir theorem with grinding applies to it
  with the same errors (`restrict_fiatShamir_grinding`).
* `Accepts h gen P` is Ziren's decision on a transcript of the plain WHIR protocol: the
  transcript is the encoding (`Single.enc`) of a Ziren schedule and of words to which the
  openings of the schedule are bound, the statement is the claim of that schedule, and Ziren's
  opening equations `Batch` hold.
* `zirenV h P` is ArkLib's plain verifier restricted to `Accepts h gen P`. By the refinement
  (`Single.batch_iff_multi`) ArkLib's verifier accepts whenever `Accepts` holds, so `zirenV`
  with grinding accepts a transcript exactly when its proof-of-work words pass and `Accepts`
  holds (`zirenV_accepts_iff`). ArkLib's verifier does not appear in that characterization.
* `false_accept`: for every prover within the query budget `Q` in ArkLib's cached
  random-oracle model, the probability that it outputs a statement without a witness and a
  proof that the Fiat–Shamir transform of `zirenV` with grinding accepts is at most
  `(Q + challenges) · e`. `Sound` and `sound` give `e = 2^-128` for a schedule with Ziren's
  grinding bits, and `core`, `shrink`, `compress` the three pinned schedules.

What the model is: the challenges of the run and the tested proof-of-work words are the answers
of ArkLib's random oracle at ArkLib's keys, in block order for the out-of-domain samples. The
prover's proof carries the words in full. Merkle binding (`Single.Binding`) is part of
`Accepts`: the event bounded is "Ziren's equations hold and the openings show the words of the
proof". See `docs/pcs-soundness.md`, section 14.19.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Whir
open Whir Whir.ACFY24 Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor
open FreeM MeasureTheory
open Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved Composition.Ziren.Ark.Eval
  Composition.Ziren.Ark.Single Composition.Ziren.Ark.NodeBound Composition.Ziren.Ark.IGood
  Composition.Ziren.Ark.ScheduleBits
open scoped ENNReal

namespace Composition.Ziren.Ark.ZirenVerifier

section Restrict

variable {ι StmtIn StmtOut : Type} {ambient : OracleSpec ι} {p : ProtocolSpec}

/-- The verifier `V` restricted to the transcripts that `acc` accepts: it rejects when `acc`
    fails and decides as `V` otherwise. -/
noncomputable def restrict (V : Verifier ambient p StmtIn StmtOut)
    (acc : StmtIn → Transcript p → Prop) : Verifier ambient p StmtIn StmtOut where
  verify stmt tr :=
    haveI := Classical.dec (acc stmt tr)
    if acc stmt tr then V.verify stmt tr else failure

theorem restrict_verify_pos (V : Verifier ambient p StmtIn StmtOut)
    (acc : StmtIn → Transcript p → Prop) {stmt : StmtIn} {tr : Transcript p} (h : acc stmt tr) :
    (restrict V acc).verify stmt tr = V.verify stmt tr := by
  simp only [restrict, h, if_true]

theorem restrict_verify_neg (V : Verifier ambient p StmtIn StmtOut)
    (acc : StmtIn → Transcript p → Prop) {stmt : StmtIn} {tr : Transcript p} (h : ¬ acc stmt tr) :
    (restrict V acc).verify stmt tr = failure := by
  simp only [restrict, h, if_false]

/-- A valid acceptance of the restricted verifier is one of `V`. -/
theorem restrict_validAcceptance {σ : Type} (V : Verifier ambient p StmtIn StmtOut)
    (acc : StmtIn → Transcript p → Prop) (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn) (tr : Transcript p) (L : Set StmtOut)
    (hv : (restrict V acc).validAcceptanceWithImpl impl stmt tr L) :
    V.validAcceptanceWithImpl impl stmt tr L := by
  by_cases ha : acc stmt tr
  · rw [Verifier.validAcceptance_iff_support] at hv ⊢
    rwa [restrict_verify_pos V acc ha] at hv
  · rw [Verifier.validAcceptance_iff_support, restrict_verify_neg V acc ha] at hv
    obtain ⟨state, out, final, hmem, -⟩ := hv
    have hf : (failure : OptionT (OracleComp ambient) StmtOut).run = pure none := rfl
    rw [hf, simulateQ_pure] at hmem
    simp at hmem

/-- **A restriction keeps round-by-round knowledge soundness.** The knowledge state function of
    `V` serves `restrict V acc`: only its full-transcript condition mentions the verifier, and
    that condition has a stronger premise for the restriction. -/
theorem restrict_rbr {WitIn WitOut : Type} [∀ c, SampleableType (challengeSpec plainRoles p c)]
    (V : Verifier ambient p StmtIn StmtOut) (acc : StmtIn → Transcript p → Prop)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    {inRel : Set (StmtIn × WitIn)} {outRel : Set (StmtOut × WitOut)}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞}
    (h : V.rbrKnowledgeSoundness world inRel outRel ε) :
    (restrict V acc).rbrKnowledgeSoundness world inRel outRel ε := by
  obtain ⟨K, hK⟩ := h
  exact ⟨{ Witness := K.Witness
           toFun := K.toFun
           extractRoot := K.extractRoot
           extractStep := K.extractStep
           extractLeaf := K.extractLeaf
           emptyTranscript := K.emptyTranscript
           proverMove := K.proverMove
           fullTranscript := fun pathPrefix history stmt wit hv =>
             K.fullTranscript pathPrefix history stmt wit
               (restrict_validAcceptance V acc world.impl stmt _ _ hv) }, hK⟩

end Restrict

section Whir

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {D : FinDomain} {k n A : ℕ} {C : EvaluableCode F n D.carrier}

/-- **Fiat–Shamir knowledge soundness with grinding for a restriction of the plain WHIR
    verifier.** The statement of `Grinding.whir_fiatShamir_grinding` with the verifier
    restricted to any predicate `acc` on statements and transcripts. -/
theorem restrict_fiatShamir_grinding (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es)
    (acc : ExtractInput F D k n → Transcript (whirSpec W).toPlain → Prop)
    (g : ChallengeNode plainRoles (whirSpec W).toPlain → GrindingCheck)
    (Nonce : ChallengeNode plainRoles (whirSpec W).toPlain → Type)
    [DecidableEq (ExtractInput F D k n)]
    [DecidableEq (ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding g Nonce))]
    [∀ c, SampleableType
      (challengeSpec plainRoles ((whirSpec W).toPlain.withGrinding g Nonce) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg
      (Path ((whirSpec W).toPlain.withGrinding g Nonce))) → Type}
    (Dec : ExtractInput F D k n → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (Path ((whirSpec W).toPlain.withGrinding g Nonce)))
      (roles := plainRoles) (ProverOut := ProverOut) (ExtractOutput W) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding g Nonce))) → Prop)
    [DecidablePred counts] (hcounts : ∀ key, counts (.inr (.inr key))) (e : ℝ≥0∞)
    (hε : ∀ c, whirRbrError W P es c.erase * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤ e) :
    NARG.Verifier.knowledgeSoundness
      ((restrict (oracleVerifier (whir W)).toPlain acc).withGrinding g Nonce).fiatShamir
      (world.prod (.cached _)) counts (whirInRel C k A)
      (whirOutRel W.close.terminalMode) Dec (fun q => (q + whirChallenges W : ℕ) * e) :=
  (restrict (oracleVerifier (whir W)).toPlain acc).fiatShamir_knowledgeSoundness_withGrinding
    world counts Dec
    (restrict_rbr _ acc world
      (toPlain_rbrKnowledgeSoundness _ world (whir_rbrKnowledgeSoundness W P es hsec)))
    hcounts hε
    (fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain _ path).trans_le
      (card_challengeNodesOn_le_whirChallenges W _))

/-- **False acceptance by a restriction of the plain WHIR verifier.** For every prover within
    the query budget `Q`, the probability that its statement has no witness for `whirInRel` and
    the Fiat–Shamir transform of the restricted verifier with grinding accepts with a valid
    output is at most `(Q + whirChallenges W) · e`. -/
theorem restrict_false_accept [SampleableType F] (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es)
    (acc : ExtractInput F D k n → Transcript (whirSpec W).toPlain → Prop)
    (g : ChallengeNode plainRoles (whirSpec W).toPlain → GrindingCheck)
    (Nonce : ChallengeNode plainRoles (whirSpec W).toPlain → Type)
    [DecidableEq (ExtractInput F D k n)]
    [DecidableEq (ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding g Nonce))]
    [∀ c, SampleableType
      (challengeSpec plainRoles ((whirSpec W).toPlain.withGrinding g Nonce) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg
      (Path ((whirSpec W).toPlain.withGrinding g Nonce))) → Type}
    (Dec : ExtractInput F D k n → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (Path ((whirSpec W).toPlain.withGrinding g Nonce)))
      (roles := plainRoles) (ProverOut := ProverOut) (ExtractOutput W) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding g Nonce))) → Prop)
    [DecidablePred counts] (hcounts : ∀ key, counts (.inr (.inr key))) (e : ℝ≥0∞)
    (hε : ∀ c, whirRbrError W P es c.erase * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤ e)
    (Q : ℕ) (adv : NARG.BoundedProver _ (ExtractInput F D k n) _ ProverOut counts Q) :
    (((restrict (oracleVerifier (whir W)).toPlain acc).withGrinding g
        Nonce).fiatShamir.adaptiveModelOn (world.prod (.cached _))
      (fun a : NARG.BoundedProver _ (ExtractInput F D k n) _ ProverOut counts Q =>
        a.val)).outcome adv
      {z | (¬ ∃ wit, (z.1, wit) ∈ whirInRel C k A) ∧
        ((Dec z.1).judgement).valid (whirOutRel W.close.terminalMode) z.2} ≤
      (Q + whirChallenges W : ℕ) * e :=
  BatchSound.narg_false_accept _ _ counts _ _ Dec _
    (restrict_fiatShamir_grinding W P es hsec acc g Nonce world Dec counts hcounts e hε) Q adv

/-- **Ziren's decision on a transcript of the plain WHIR protocol.** There are a Ziren schedule
    `sch`, words `w`, roots, an opening point and batches of claimed values such that: the
    schedule has the shape of `P`; the point has the right length; the openings of the schedule
    are bound to the words and to the first word `stmt.2` (`Single.Binding`); the claim `stmt.1`
    is "the equality weight of the point has value `powers lambda 0` of the claimed values";
    the transcript is the encoding of the schedule and the words; and Ziren's opening equations
    `Batch` hold. -/
def Accepts (h : Hashing F) (gen : ℕ → Jagged.Base) {k c n : ℕ} (P : IParams F k c n)
    (stmt : LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F))
    (tr : Transcript (whirSpec (whirSpec' monomialEncoder P)).toPlain) : Prop :=
  ∃ (sch : Schedule F) (w : Words P) (roots : List (Digest Jagged.Base)) (point : List F)
    (batches : List (List F)),
    Shaped h gen sch P sch.layers sch.firstRate ∧ point.length = k + c ∧
    Binding h sch P sch.layers w (.initial roots (batches.map List.length)) stmt.2 ∧
    stmt.1 = inputClaim (k + c) sch.lambda point batches.flatten ∧
    (whirSpec (whirSpec' monomialEncoder P)).ofPlainTranscript tr =
      toTr monomialEncoder P (enc sch P sch.layers w) ∧
    Batch h gen sch roots point batches

/-- **The Ziren-side verifier**: ArkLib's plain WHIR verifier restricted to `Accepts`. By
    `zirenV_accepts_iff` its decision is `Accepts`. -/
noncomputable def zirenV (h : Hashing F) (gen : ℕ → Jagged.Base) {k c n : ℕ}
    (P : IParams F k c n) :
    Verifier ([]ₒ : OracleSpec PEmpty.{1}) (whirSpec (whirSpec' monomialEncoder P)).toPlain
      (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F))
      (ExtractOutput (whirSpec' monomialEncoder P)) :=
  restrict (oracleVerifier (whir (whirSpec' monomialEncoder P))).toPlain (Accepts h gen P)

/-- **The Ziren-side verifier with grinding accepts exactly Ziren's accepted openings.** It
    accepts a transcript iff every proof-of-work word passes and `Accepts` holds on the
    transcript without nonces and words. -/
theorem zirenV_accepts_iff (h : Hashing F) (gen : ℕ → Jagged.Base) {k c n : ℕ}
    (P : IParams F k c n)
    (g : ChallengeNode plainRoles (whirSpec (whirSpec' monomialEncoder P)).toPlain →
      GrindingCheck)
    (Nonce : ChallengeNode plainRoles (whirSpec (whirSpec' monomialEncoder P)).toPlain → Type)
    (stmt : LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F))
    (tr : Transcript ((whirSpec (whirSpec' monomialEncoder P)).toPlain.withGrinding g Nonce)) :
    (∃ out, (((zirenV h gen P).withGrinding g Nonce).verify stmt tr).run = pure (some out)) ↔
      Transcript.GrindPasses tr ∧ Accepts h gen P stmt (Transcript.dropGrinding tr) := by
  obtain ⟨cl, o⟩ := stmt
  by_cases ha : Accepts h gen P (cl, o) (Transcript.dropGrinding tr)
  · have e : ((zirenV h gen P).withGrinding g Nonce).verify (cl, o) tr =
        ((oracleVerifier (whir (whirSpec' monomialEncoder P))).toPlain.withGrinding g
          Nonce).verify (cl, o) tr := by
      rw [Verifier.withGrinding_verify, Verifier.withGrinding_verify, zirenV,
        restrict_verify_pos _ _ ha]
    rw [e]
    constructor
    · intro hx
      exact ⟨((plain_grind_accepts_iff monomialEncoder P g Nonce tr cl o).mp hx).1, ha⟩
    · rintro ⟨hpow, -⟩
      obtain ⟨sch, w, roots, point, batches, hs, hp, hb, hcl, henc, hB⟩ := ha
      refine (plain_grind_accepts_iff monomialEncoder P g Nonce tr cl o).mpr ⟨hpow, ?_⟩
      simp only at hcl hb
      rw [henc, hcl]
      exact ((batch_iff_multi h gen sch P w o roots point batches hs hp hb).mp hB).2.2
  · have e : ((zirenV h gen P).withGrinding g Nonce).verify (cl, o) tr = failure := by
      rw [Verifier.withGrinding_verify, zirenV, restrict_verify_neg _ _ ha]
      exact ite_self _
    rw [e]
    constructor
    · rintro ⟨out, ho⟩
      exact absurd ((OracleComp.pure_inj _ _).mp ho) (by simp)
    · rintro ⟨-, h'⟩
      exact absurd h' ha

end Whir

section Schedule

variable (h : Hashing KoalaBear.Ext5)

/-- **The probability statement for a schedule.** `zirenV` is the Ziren-side verifier for the
    shape `s` on Ziren's domains, with Ziren's generators. For every nonce type, oracle world,
    decoder and query count of ArkLib's theorem, every query budget `Q` and every prover within
    it: the probability that the prover's statement has no witness for `whirInRel` and the
    Fiat–Shamir transform of `zirenV` with Ziren's grinding bits accepts with a valid output is
    at most `(Q + kk) · 2^-128`. -/
def Sound (cfg : Spec.Ziren.Whir.Config) (cert : Word → ℕ × ℕ) (s : Shape) (hs : s.Folded 24)
    (kk : ℕ) : Prop :=
  ∀ [∀ c, SampleableType (challengeSpec plainRoles
      (whirSpec (W monomialEncoder h.cast s hs)).toPlain c)]
    (Nonce : ChallengeNode plainRoles (whirSpec (W monomialEncoder h.cast s hs)).toPlain → Type)
    [DecidableEq (ExtractInput KoalaBear.Ext5
      ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain h.cast) s hs).2.2.1)⟩
      (toIParams (GenOrder.zirenDomain h.cast) s hs).1
      (toIParams (GenOrder.zirenDomain h.cast) s hs).2.1)]
    [DecidableEq (ChallengeNode plainRoles
      ((whirSpec (W monomialEncoder h.cast s hs)).toPlain.withGrinding
        (checks monomialEncoder h.cast cfg s hs) Nonce))]
    [∀ c, SampleableType (challengeSpec plainRoles
      ((whirSpec (W monomialEncoder h.cast s hs)).toPlain.withGrinding
        (checks monomialEncoder h.cast cfg s hs) Nonce) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path
      ((whirSpec (W monomialEncoder h.cast s hs)).toPlain.withGrinding
        (checks monomialEncoder h.cast cfg s hs) Nonce))) → Type}
    (Dec : ExtractInput KoalaBear.Ext5
      ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain h.cast) s hs).2.2.1)⟩
      (toIParams (GenOrder.zirenDomain h.cast) s hs).1
      (toIParams (GenOrder.zirenDomain h.cast) s hs).2.1 →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (FreeM.Path
          ((whirSpec (W monomialEncoder h.cast s hs)).toPlain.withGrinding
            (checks monomialEncoder h.cast cfg s hs) Nonce)))
        (roles := plainRoles) (ProverOut := ProverOut)
        (ExtractOutput (W monomialEncoder h.cast s hs)) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput KoalaBear.Ext5
      ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain h.cast) s hs).2.2.1)⟩
      (toIParams (GenOrder.zirenDomain h.cast) s hs).1
      (toIParams (GenOrder.zirenDomain h.cast) s hs).2.1 ×
      ChallengeNode plainRoles
        ((whirSpec (W monomialEncoder h.cast s hs)).toPlain.withGrinding
          (checks monomialEncoder h.cast cfg s hs) Nonce))) → Prop)
    [DecidablePred counts], (∀ key, counts (.inr (.inr key))) →
    ∀ (Q : ℕ) (adv : NARG.BoundedProver _ (ExtractInput KoalaBear.Ext5
      ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain h.cast) s hs).2.2.1)⟩
      (toIParams (GenOrder.zirenDomain h.cast) s hs).1
      (toIParams (GenOrder.zirenDomain h.cast) s hs).2.1) _ ProverOut counts Q),
      (((zirenV h GenOrder.gen (GenOrder.zirenP h.cast s hs)).withGrinding
          (checks monomialEncoder h.cast cfg s hs) Nonce).fiatShamir.adaptiveModelOn
        (world.prod (.cached _))
        (fun a : NARG.BoundedProver _ (ExtractInput KoalaBear.Ext5
          ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain h.cast) s hs).2.2.1)⟩
          (toIParams (GenOrder.zirenDomain h.cast) s hs).1
          (toIParams (GenOrder.zirenDomain h.cast) s hs).2.1) _ ProverOut counts Q =>
            a.val)).outcome adv
        {z | (¬ ∃ wit, (z.1, wit) ∈ whirInRel
            (icode monomialEncoder (GenOrder.zirenP h.cast s hs).domain _) _
            (toICert (GenOrder.zirenDomain h.cast) cert s hs).thr) ∧
          ((Dec z.1).judgement).valid
            (whirOutRel (W monomialEncoder h.cast s hs).close.terminalMode) z.2} ≤
        (Q + kk : ℕ) * ((2 : ℝ≥0∞) ^ 128)⁻¹

/-- **The probability statement from the conditions of the Fiat–Shamir claim.** The hypotheses
    are those of `ScheduleBits.fsGrind`. -/
theorem sound (cfg : Spec.Ziren.Whir.Config) (cert : Word → ℕ × ℕ) (fold : Word → ℝ)
    (hf0 : ∀ w, 0 ≤ fold w) (s : Shape) (hs : s.Folded 24) (hc : s.Chained) (hfit : s.Fits)
    (hsam : s.Sampled) (ok : Certified cert s)
    (hfold : ∀ w ∈ s.words, acfy24FoldBound (Fintype.card KoalaBear.Ext5) (2 ^ w.folded)
      (2 ^ w.code - 1) (cert w).1 ≤ ENNReal.ofReal (fold w))
    (hgood : ShapeGood (Fintype.card KoalaBear.Ext5) cert fold s (schedBits cfg)
      (closeFoldBits cfg) cfg.finalPow) (kk : ℕ)
    (hk : whirChallenges (W monomialEncoder h.cast s hs) = kk) : Sound h cfg cert s hs kk := by
  intro _ Nonce _ _ _ world _ ProverOut Dec counts _ hcounts Q adv
  have := restrict_false_accept (W monomialEncoder h.cast s hs) _ _
    (whirSecurity monomialEncoder _ _ (toICert_secure _ cert s hs hc hfit hsam ok))
    (Accepts h GenOrder.gen (GenOrder.zirenP h.cast s hs)) _ Nonce world Dec counts hcounts
    ((2 : ℝ≥0∞) ^ 128)⁻¹
    (fun c => (mul_le_mul_right (Grinding.powWord_pass_le _) _).trans
      (whir_node_good _ _ _ (schedBits cfg) (closeFoldBits cfg) cfg.finalPow
        (iGood_whirGood monomialEncoder _ _ _ _ _
          (holds_of_shapeGood _ cert fold hf0 s hs _ _ _ hc hfold hgood)) c.erase)) Q adv
  rwa [hk] at this

/-- **Core**: 37 challenges per path, `(Q + 37) · 2^-128`. -/
theorem core : Sound h Generated.core Grind.Core.cert Grind.Core.S Grind.Core.hF 37 :=
  sound h _ _ _ Grind.Core.fold_nonneg _ _ (by decide) (by decide) (by decide)
    Grind.Core.certified Grind.Core.hfold Grind.Core.good 37
    (Grind.Core.challenges monomialEncoder h.cast)

/-- **Shrink**: 37 challenges per path, `(Q + 37) · 2^-128`. -/
theorem shrink : Sound h Generated.shrink Grind.Shrink.cert Grind.Shrink.S Grind.Shrink.hF 37 :=
  sound h _ _ _ Grind.Shrink.fold_nonneg _ _ (by decide) (by decide) (by decide)
    Grind.Shrink.certified Grind.Shrink.hfold Grind.Shrink.good 37
    (Grind.Shrink.challenges monomialEncoder h.cast)

/-- **Compress** (block order): 38 challenges per path, `(Q + 38) · 2^-128`. -/
theorem compress :
    Sound h Generated.compress Grind.Compress.cert Grind.Compress.S Grind.Compress.hF 38 :=
  sound h _ _ _ Grind.Compress.fold_nonneg _ _ (by decide) (by decide) (by decide)
    Grind.Compress.certified Grind.Compress.hfold Grind.Compress.good 38
    (Grind.Compress.challenges monomialEncoder h.cast)

end Schedule

end Composition.Ziren.Ark.ZirenVerifier
