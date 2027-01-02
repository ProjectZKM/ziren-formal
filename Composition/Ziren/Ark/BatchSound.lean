module

public import Composition.Ziren.Soundness.InterleavedGap
public import Composition.Ziren.Ark.Grind.Core
public import Composition.Ziren.Ark.Grind.Shrink

/-!
# The batch opening from ArkLib's knowledge-soundness theorem

`Soundness.batch_opening_count` and `Soundness.multi_commit_union` take the single-word bound as
a premise `single`, in counting form. This file derives that bound from the theorem ArkLib
proves, which is a probability statement, and restates the batch-opening bound in `ENNReal`.

* `narg_false_accept`: knowledge soundness of a non-interactive argument bounds, for every
  prover within the query budget `Q`, the probability that the statement it chooses has no
  witness and the verifier accepts with a valid output. This is the probabilistic form of
  `single`. The proof is ArkLib's `relationSoundness_of_knowledgeSoundnessWithExtractor`,
  restated for the non-interactive interface.
* `whir_mem_iff_oneRel`: a WHIR statement has a witness for `whirInRel` exactly when
  `Soundness.OneRel` holds, for the linear encoder `encL` (`interleavedWord`) and the claim
  `valL`.
* `batch_false_accept`: the batch-opening bound. The stripes `U` and claims `cs` are fixed, `λ`
  is uniform, and for each `λ` a prover of budget `Q` attacks the single-word verifier. If the
  batch relation fails, the probability that the prover's statement is the `λ`-combination and
  the verifier accepts is at most `(l + 2^n·l)/|F| + err Q`.
* `core_batch_sound`, `shrink_batch_sound`: the instances for the pinned core and shrink
  schedules, with ArkLib's Fiat–Shamir-with-grinding verifier and `err Q = (Q + 37)·2^-128`.
  Their premises contain no soundness claim.

The `λ` round is interactive in these statements: `λ` is drawn uniformly after the stripes and
the claims are fixed. Ziren derives `λ` from its duplex sponge after a `batchPow`-bit grind.
That Fiat–Shamir step for `λ` is not proved here.
-/

@[expose] public section

open Whir Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor MeasureTheory
  Finset Composition.Ziren.Soundness Composition.Ziren.Ark.Interleaved
  Composition.Ziren.Ark.ScheduleBits Composition.Ziren.ACFY24
open scoped ENNReal

namespace Composition.Ziren.Ark.BatchSound

section Narg

variable {ι StmtIn ProofType StmtOut WitIn DecodedWit : Type} {ambient : OracleSpec ι}
  {ProverOut : Transcript (ProtocolSpec.narg ProofType) → Type}

/-- **False acceptance from knowledge soundness.** If the non-interactive verifier `V` is
    knowledge sound with error `err`, then for every prover within the query budget `Q`, the
    probability that its chosen statement has no witness and the verifier accepts with a valid
    output is at most `err Q`. -/
theorem narg_false_accept (V : NARG.Verifier ambient StmtIn ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (inRel : Set (StmtIn × WitIn)) (outRel : Set (StmtOut × DecodedWit))
    (Dec : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit) (err : ℕ → ℝ≥0∞)
    (h : NARG.Verifier.knowledgeSoundness V world counts inRel outRel Dec err) (Q : ℕ)
    (adv : NARG.BoundedProver ambient StmtIn ProofType ProverOut counts Q) :
    (V.adaptiveModelOn world (fun a : NARG.BoundedProver ambient StmtIn ProofType ProverOut
        counts Q => a.val)).outcome adv
      {z | (¬ ∃ wit, (z.1, wit) ∈ inRel) ∧ ((Dec z.1).judgement).valid outRel z.2} ≤ err Q := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨hmarginal, -, hbad⟩ := hE Q adv
  let : MeasurableSpace (StmtIn × Outcome plainRoles (ProtocolSpec.narg ProofType) ProverOut
    StmtOut) := ⊤
  let : MeasurableSpace (StmtIn × Outcome plainRoles (ProtocolSpec.narg ProofType) ProverOut
    StmtOut × Option WitIn) := ⊤
  rw [← hmarginal, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  refine (measure_mono ?_).trans hbad
  rintro ⟨stmt, obs, extracted⟩ ⟨hfalse, hvalid⟩
  exact ⟨hvalid, fun wit _ hw => hfalse ⟨wit, hw⟩⟩

end Narg

section Encoder

variable {F : Type} [Field F] {k c n : ℕ}

/-- The interleaved encoding `m ↦ interleavedWord k m` as a linear map. -/
def encL (C : EvaluableCode F c (Fin (2 ^ n))) (k : ℕ) :
    (Fin (2 ^ (k + c)) → F) →ₗ[F] (Fin (2 ^ n) → Fin (2 ^ k) → F) where
  toFun m := C.interleavedWord k m
  map_add' m m' := by
    funext y r
    have : rows k (m + m') r = rows k m r + rows k m' r := rfl
    simpa [EvaluableCode.interleavedWord, this] using EvaluableWeight.inner_add_right _ _ _
  map_smul' a m := by
    funext y r
    have : rows k (a • m) r = a • rows k m r := rfl
    simpa [EvaluableCode.interleavedWord, this] using EvaluableWeight.inner_smul_right a _ _

/-- The claim `m ↦ ⟨w, m⟩` as a linear map. -/
def valL (w : EvaluableWeight F (k + c)) : (Fin (2 ^ (k + c)) → F) →ₗ[F] F where
  toFun m := w.inner m
  map_add' m m' := EvaluableWeight.inner_add_right _ m m'
  map_smul' a m := EvaluableWeight.inner_smul_right a _ m

variable (E : ProductEncoding F c (Fin (2 ^ n)))

theorem encL_row (m : Fin (2 ^ (k + c)) → F) (r : Fin (2 ^ k)) :
    (fun y => encL E.toEvaluableCode k m y r) ∈ ReedSolomon.code E.dom (2 ^ c) := by
  rw [← E.range_enc]
  exact ⟨rows k m r, rfl⟩

theorem encL_surj (cw : Fin (2 ^ k) → Fin (2 ^ n) → F)
    (h : ∀ r, cw r ∈ ReedSolomon.code E.dom (2 ^ c)) :
    ∃ m, ∀ y r, encL E.toEvaluableCode k m y r = cw r y := by
  have h' : ∀ r, ∃ L : Fin (2 ^ c) → F, E.toEvaluableCode.enc L = cw r := fun r => by
    have := h r
    rwa [← E.range_enc] at this
  choose L hL using h'
  refine ⟨ofRows k L, fun y r => ?_⟩
  change E.toEvaluableCode.enc (rows k (ofRows k L) r) y = cw r y
  rw [rows_ofRows, hL]

theorem encL_injective (hcn : c ≤ n) : Function.Injective (encL E.toEvaluableCode k) := by
  intro m m' h
  rw [← ofRows_rows k m, ← ofRows_rows k m']
  congr 1
  funext r
  apply E.enc_injective (by simpa using Nat.pow_le_pow_right (by norm_num) hcn)
  funext y
  exact congrFun (congrFun h y) r

variable [Fintype F] [DecidableEq F]

/-- A WHIR statement has a witness for `whirInRel` exactly when `OneRel` holds. -/
theorem whir_mem_iff_oneRel (C : EvaluableCode F c (Fin (2 ^ n))) (A : ℕ)
    (w : EvaluableWeight F (k + c)) (v : F) (W : Fin (2 ^ n) → Fin (2 ^ k) → F) :
    (∃ m, (((⟨w, v⟩ : LinearClaim F (k + c)), W), m) ∈ whirInRel C k A) ↔
      OneRel (encL C k) (valL w) A v W := by
  refine exists_congr fun m => ?_
  rw [whirInRel_iff]
  rfl

end Encoder

section Batch

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k c n : ℕ}
  {ι ProofType StmtOut DecodedWit : Type} {ambient : OracleSpec ι}
  {ProverOut : Transcript (ProtocolSpec.narg ProofType) → Type}

/-- **The batch-opening bound from knowledge soundness.** Let `V` be a non-interactive verifier
    for WHIR statements (a linear claim and an interleaved word), knowledge sound for
    `whirInRel` with threshold `A` within unique decoding (`2^n + 2^c ≤ 2 A`) and error `err`.
    Fix the claim weight `w`, the claimed values `cs` and the committed stripes `U`, and suppose
    the batch relation fails. For each `λ` let `adv λ` be a prover within the query budget `Q`.
    Then, with `λ` uniform, the probability that `adv λ` chooses the `λ`-combined statement and
    the verifier accepts it with a valid output is at most `(l + 2^n·l)/|F| + err Q`. -/
theorem batch_false_accept (E : ProductEncoding F c (Fin (2 ^ n))) (hcn : c ≤ n) (A : ℕ)
    (hA : 2 ^ n + 2 ^ c ≤ 2 * A) (hAn : A ≤ 2 ^ n)
    (V : NARG.Verifier ambient (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F))
      ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (outRel : Set (StmtOut × DecodedWit))
    (Dec : LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F) →
      Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) StmtOut DecodedWit)
    (err : ℕ → ℝ≥0∞)
    (hks : NARG.Verifier.knowledgeSoundness V world counts (whirInRel E.toEvaluableCode k A)
      outRel Dec err)
    {l : ℕ} (w : EvaluableWeight F (k + c)) (cs : Fin (l + 1) → F)
    (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → F)
    (hbad : ¬ BatchRel (encL E.toEvaluableCode k) (valL w) A cs U) (Q : ℕ)
    (adv : F → NARG.BoundedProver ambient
      (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F)) ProofType ProverOut counts Q) :
    (∑ x : F, (V.adaptiveModelOn world (fun a : NARG.BoundedProver ambient
          (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F)) ProofType ProverOut
          counts Q => a.val)).outcome (adv x)
        {z | z.1 = (⟨w, ∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j⟩, combineRows U x) ∧
          ((Dec z.1).judgement).valid outRel z.2}) / Fintype.card F ≤
      ((l + 2 ^ n * l : ℕ) : ℝ≥0∞) / Fintype.card F + err Q := by
  classical
  let S : Finset F := univ.filter fun x =>
    OneRel (encL E.toEvaluableCode k) (valL w) A (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j)
      (combineRows U x)
  have hS : #S ≤ l + 2 ^ n * l :=
    interleaved_lambda_count (domain := E.dom) (by positivity)
      (Nat.pow_le_pow_right (by norm_num) hcn) hA hAn _ (encL_injective E hcn) (encL_row E)
      (encL_surj E) (valL w) cs U hbad S fun x hx => (mem_filter.mp hx).2
  have : Nonempty F := ⟨0⟩
  refine (avg_le_of_exceptional S _ (err Q) (fun x => ?_) fun x hx => ?_).trans ?_
  · exact (measure_mono (Set.subset_univ _)).trans (AdversaryModel.mass_le_one _ _)
  · refine (measure_mono ?_).trans (narg_false_accept V world counts _ outRel Dec err hks Q (adv x))
    rintro z ⟨hz, hvalid⟩
    refine ⟨fun hwit => hx (mem_filter.mpr ⟨mem_univ _, ?_⟩), hvalid⟩
    rw [hz] at hwit
    exact (whir_mem_iff_oneRel _ A w _ _).mp hwit
  · gcongr

end Batch

section Schedule

variable (En : Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5)

/-- The rows, message bits and domain bits of word 0 of a shape on Ziren's domains. -/
noncomputable abbrev rows0 (s : Shape) (h : s.Folded 24) : ℕ :=
  (toIParams (GenOrder.zirenDomain φ) s h).1
noncomputable abbrev code0 (s : Shape) (h : s.Folded 24) : ℕ :=
  (toIParams (GenOrder.zirenDomain φ) s h).2.1
noncomputable abbrev dom0 (s : Shape) (h : s.Folded 24) : ℕ :=
  (toIParams (GenOrder.zirenDomain φ) s h).2.2.1

/-- The product encoding of word 0. -/
noncomputable abbrev enc0 (s : Shape) (h : s.Folded 24) :
    ProductEncoding KoalaBear.Ext5 (code0 φ s h) (Fin (2 ^ dom0 φ s h)) :=
  En.enc (GenOrder.zirenP φ s h).domain (code0 φ s h)

/-- The agreement threshold of word 0. -/
noncomputable abbrev thr0 (cert : Word → ℕ × ℕ) (s : Shape) (h : s.Folded 24) : ℕ :=
  (toICert (GenOrder.zirenDomain φ) cert s h).thr

/-- The batch relation of a schedule: messages with the claimed values whose interleaved
    codewords agree with all the stripes on a common set of at least `thr0` positions. -/
def Rel (cert : Word → ℕ × ℕ) (s : Shape) (h : s.Folded 24) {l : ℕ}
    (w : EvaluableWeight KoalaBear.Ext5 (rows0 φ s h + code0 φ s h))
    (cs : Fin (l + 1) → KoalaBear.Ext5)
    (U : Fin (l + 1) → Fin (2 ^ dom0 φ s h) → Fin (2 ^ rows0 φ s h) → KoalaBear.Ext5) : Prop :=
  BatchRel (encL (enc0 En φ s h).toEvaluableCode (rows0 φ s h)) (valL w) (thr0 φ cert s h) cs U

/-- **The batch-opening statement of a schedule.** For ArkLib's Fiat–Shamir-with-grinding WHIR
    verifier with Ziren's bits, every nonce type, oracle world, decoder and query count: if the
    batch relation fails for the weight `w`, the claims `cs` and the stripes `U`, then with `λ`
    uniform and any provers `adv λ` within the query budget `Q`, the probability that `adv λ`
    chooses the `λ`-combined statement and the verifier accepts it is at most
    `(l + 2^n·l)/|F| + (Q + kk)·2^-128`. -/
def Sound (cfg : Spec.Ziren.Whir.Config) (cert : Word → ℕ × ℕ) (s : Shape) (h : s.Folded 24)
    (kk : ℕ) : Prop :=
  ∀ [∀ c, SampleableType (challengeSpec plainRoles (whirSpec (W En φ s h)).toPlain c)]
    (Nonce : ChallengeNode plainRoles (whirSpec (W En φ s h)).toPlain → Type)
    [DecidableEq (ExtractInput KoalaBear.Ext5 ⟨Fin (2 ^ dom0 φ s h)⟩ (rows0 φ s h) (code0 φ s h))]
    [DecidableEq (ChallengeNode plainRoles
      ((whirSpec (W En φ s h)).toPlain.withGrinding (checks En φ cfg s h) Nonce))]
    [∀ c, SampleableType (challengeSpec plainRoles
      ((whirSpec (W En φ s h)).toPlain.withGrinding (checks En φ cfg s h) Nonce) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path
      ((whirSpec (W En φ s h)).toPlain.withGrinding (checks En φ cfg s h) Nonce))) → Type}
    (Dec : ExtractInput KoalaBear.Ext5 ⟨Fin (2 ^ dom0 φ s h)⟩ (rows0 φ s h) (code0 φ s h) →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (FreeM.Path
          ((whirSpec (W En φ s h)).toPlain.withGrinding (checks En φ cfg s h) Nonce)))
        (roles := plainRoles) (ProverOut := ProverOut) (ExtractOutput (W En φ s h)) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput KoalaBear.Ext5 ⟨Fin (2 ^ dom0 φ s h)⟩
      (rows0 φ s h) (code0 φ s h) × ChallengeNode plainRoles
        ((whirSpec (W En φ s h)).toPlain.withGrinding (checks En φ cfg s h) Nonce))) → Prop)
    [DecidablePred counts], (∀ key, counts (.inr (.inr key))) →
    ∀ {l : ℕ} (w : EvaluableWeight KoalaBear.Ext5 (rows0 φ s h + code0 φ s h))
      (cs : Fin (l + 1) → KoalaBear.Ext5)
      (U : Fin (l + 1) → Fin (2 ^ dom0 φ s h) → Fin (2 ^ rows0 φ s h) → KoalaBear.Ext5),
      ¬ Rel En φ cert s h w cs U →
    ∀ (Q : ℕ) (adv : KoalaBear.Ext5 → NARG.BoundedProver _
      (ExtractInput KoalaBear.Ext5 ⟨Fin (2 ^ dom0 φ s h)⟩ (rows0 φ s h) (code0 φ s h)) _
      ProverOut counts Q),
      (∑ x : KoalaBear.Ext5,
        (((oracleVerifier (whir (W En φ s h))).toPlain.withGrinding
            (checks En φ cfg s h) Nonce).fiatShamir.adaptiveModelOn (world.prod (.cached _))
          (fun a : NARG.BoundedProver _ (ExtractInput KoalaBear.Ext5 ⟨Fin (2 ^ dom0 φ s h)⟩
            (rows0 φ s h) (code0 φ s h)) _ ProverOut counts Q => a.val)).outcome (adv x)
          {z | z.1 = (⟨w, ∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j⟩, combineRows U x) ∧
            ((Dec z.1).judgement).valid (whirOutRel (W En φ s h).close.terminalMode) z.2}) /
          Fintype.card KoalaBear.Ext5 ≤
        ((l + 2 ^ dom0 φ s h * l : ℕ) : ℝ≥0∞) / Fintype.card KoalaBear.Ext5 +
          (Q + kk : ℕ) * ((2 : ℝ≥0∞) ^ 128)⁻¹

/-- The batch-opening statement follows from the Fiat–Shamir claim of the schedule when word 0
    is within unique decoding. -/
theorem sound_of_fsGrind (cfg : Spec.Ziren.Whir.Config) (cert : Word → ℕ × ℕ) (s : Shape)
    (h : s.Folded 24) (kk : ℕ) (hfs : FSGrind En φ cfg cert s h kk)
    (hcn : code0 φ s h ≤ dom0 φ s h)
    (hA : 2 ^ dom0 φ s h + 2 ^ code0 φ s h ≤ 2 * thr0 φ cert s h)
    (hAn : thr0 φ cert s h ≤ 2 ^ dom0 φ s h) : Sound En φ cfg cert s h kk := by
  intro _ Nonce _ _ _ world _ ProverOut Dec counts _ hcounts l w cs U hbad Q adv
  exact batch_false_accept (enc0 En φ s h) hcn _ hA hAn _ _ counts _ Dec _
    (hfs.2 Nonce world Dec counts hcounts) w cs U hbad Q adv

/-- **The batch opening of the core schedule**: word 0 has `2^3` rows, `2^18` message entries per
    row, `2^19` positions and threshold `393216`, and the bound is
    `(l + 2^19·l)/|F| + (Q + 37)·2^-128`. -/
theorem core (En : Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    Sound En φ Generated.core Grind.Core.cert Grind.Core.S Grind.Core.hF 37 :=
  sound_of_fsGrind En φ _ _ _ _ _ (Grind.Core.fs En φ)
    (show 18 ≤ 19 by norm_num) (show 2 ^ 19 + 2 ^ 18 ≤ 2 * 393216 by norm_num)
    (show 393216 ≤ 2 ^ 19 by norm_num)

/-- **The batch opening of the shrink schedule**: word 0 has `2^3` rows, `2^18` message entries
    per row, `2^20` positions and threshold `655360`, and the bound is
    `(l + 2^20·l)/|F| + (Q + 37)·2^-128`. -/
theorem shrink (En : Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    Sound En φ Generated.shrink Grind.Shrink.cert Grind.Shrink.S Grind.Shrink.hF 37 :=
  sound_of_fsGrind En φ _ _ _ _ _ (Grind.Shrink.fs En φ)
    (show 18 ≤ 20 by norm_num) (show 2 ^ 20 + 2 ^ 18 ≤ 2 * 655360 by norm_num)
    (show 655360 ≤ 2 ^ 20 by norm_num)

/-- The parameters of word 0, core and shrink. -/
theorem core_word0 (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    rows0 φ Grind.Core.S Grind.Core.hF = 3 ∧ code0 φ Grind.Core.S Grind.Core.hF = 18 ∧
      dom0 φ Grind.Core.S Grind.Core.hF = 19 ∧
      thr0 φ Grind.Core.cert Grind.Core.S Grind.Core.hF = 393216 := ⟨rfl, rfl, rfl, rfl⟩

theorem shrink_word0 (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    rows0 φ Grind.Shrink.S Grind.Shrink.hF = 3 ∧ code0 φ Grind.Shrink.S Grind.Shrink.hF = 18 ∧
      dom0 φ Grind.Shrink.S Grind.Shrink.hF = 20 ∧
      thr0 φ Grind.Shrink.cert Grind.Shrink.S Grind.Shrink.hF = 655360 := ⟨rfl, rfl, rfl, rfl⟩

end Schedule

end Composition.Ziren.Ark.BatchSound
