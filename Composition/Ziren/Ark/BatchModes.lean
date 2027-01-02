module

public import Composition.Ziren.Ark.BatchSound
public import Composition.Ziren.Ark.SeqSchedules
public import Composition.Ziren.Ark.TupleList

/-!
# The batch-opening bound for any WHIR spec and any count of exceptional `λ`

`BatchSound.batch_false_accept` is tied to the unique-decoding count and `BatchSound.Sound` to
the block-mode spec. Here both are parameters.

* `batch_false_accept_count`: if at most `N` values of `λ` admit a close message for the
  combined claim, the average acceptance probability is at most `N/|F| + err Q`.
* `FS W chk A kk`: the Fiat–Shamir claim of a WHIR spec `W` with grinding checks `chk`, at
  threshold `A` and error `(Q + kk)·2^-128`. `ScheduleBits.FSGrind` and `Seq.FSGrind` are
  instances.
* `Sound W chk A kk num`: the batch-opening statement with the bound
  `num l/|F| + (Q + kk)·2^-128`.
* `sound`: `FS` and a count bound give `Sound`.
* `core_seq`, `shrink_seq`: the batch openings of core and shrink for the sequential order.
* `compress`: the batch opening of the compress schedule in block mode, with the Johnson-regime
  count of `TupleList.compress_lambda_count`.
-/

@[expose] public section

open Whir Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor MeasureTheory
  Finset Composition.Ziren.Soundness Composition.Ziren.Ark.Interleaved
  Composition.Ziren.ACFY24 Composition.Ziren.Ark.BatchSound
open scoped ENNReal

namespace Composition.Ziren.Ark.BatchModes

section Count

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k c n : ℕ}
  {ι ProofType StmtOut DecodedWit : Type} {ambient : OracleSpec ι}
  {ProverOut : Transcript (ProtocolSpec.narg ProofType) → Type}

/-- **The batch-opening bound from knowledge soundness and a count of exceptional `λ`.** -/
theorem batch_false_accept_count (C : EvaluableCode F c (Fin (2 ^ n))) (A N : ℕ)
    (V : NARG.Verifier ambient (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F))
      ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (outRel : Set (StmtOut × DecodedWit))
    (Dec : LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F) →
      Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) StmtOut DecodedWit)
    (err : ℕ → ℝ≥0∞)
    (hks : NARG.Verifier.knowledgeSoundness V world counts (whirInRel C k A) outRel Dec err)
    {l : ℕ} (w : EvaluableWeight F (k + c)) (cs : Fin (l + 1) → F)
    (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → F)
    (hcount : ∀ S : Finset F, (∀ x ∈ S, OneRel (encL C k) (valL w) A
      (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) → #S ≤ N) (Q : ℕ)
    (adv : F → NARG.BoundedProver ambient
      (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F)) ProofType ProverOut counts Q) :
    (∑ x : F, (V.adaptiveModelOn world (fun a : NARG.BoundedProver ambient
          (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F)) ProofType ProverOut
          counts Q => a.val)).outcome (adv x)
        {z | z.1 = (⟨w, ∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j⟩, combineRows U x) ∧
          ((Dec z.1).judgement).valid outRel z.2}) / Fintype.card F ≤
      (N : ℝ≥0∞) / Fintype.card F + err Q := by
  classical
  let S : Finset F := univ.filter fun x =>
    OneRel (encL C k) (valL w) A (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)
  have hS : #S ≤ N := hcount S fun x hx => (mem_filter.mp hx).2
  have : Nonempty F := ⟨0⟩
  refine (avg_le_of_exceptional S _ (err Q) (fun x => ?_) fun x hx => ?_).trans ?_
  · exact (measure_mono (Set.subset_univ _)).trans (AdversaryModel.mass_le_one _ _)
  · refine (measure_mono ?_).trans (narg_false_accept V world counts _ outRel Dec err hks Q (adv x))
    rintro z ⟨hz, hvalid⟩
    refine ⟨fun hwit => hx (mem_filter.mpr ⟨mem_univ _, ?_⟩), hvalid⟩
    rw [hz] at hwit
    exact (whir_mem_iff_oneRel _ A w _ _).mp hwit
  · gcongr

end Count

section Spec

abbrev K := KoalaBear.Ext5

variable {k c n : ℕ} {C : EvaluableCode K c (Fin (2 ^ n))}

/-- The Fiat–Shamir claim of a WHIR spec with grinding checks `chk`: knowledge soundness for
    `whirInRel C k A` with error `(Q + kk)·2^-128`, for every nonce type, oracle world, decoder
    and query count. -/
def FS (W : WhirSpec K ⟨Fin (2 ^ n)⟩ k C)
    (chk : ChallengeNode plainRoles (whirSpec W).toPlain → GrindingCheck) (A kk : ℕ) : Prop :=
  ∀ [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    (Nonce : ChallengeNode plainRoles (whirSpec W).toPlain → Type)
    [DecidableEq (ExtractInput K ⟨Fin (2 ^ n)⟩ k c)]
    [DecidableEq (ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding chk Nonce))]
    [∀ c, SampleableType (challengeSpec plainRoles
      ((whirSpec W).toPlain.withGrinding chk Nonce) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path
      ((whirSpec W).toPlain.withGrinding chk Nonce))) → Type}
    (Dec : ExtractInput K ⟨Fin (2 ^ n)⟩ k c →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (FreeM.Path ((whirSpec W).toPlain.withGrinding chk Nonce)))
        (roles := plainRoles) (ProverOut := ProverOut) (ExtractOutput W) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput K ⟨Fin (2 ^ n)⟩ k c × ChallengeNode plainRoles
        ((whirSpec W).toPlain.withGrinding chk Nonce))) → Prop)
    [DecidablePred counts], (∀ key, counts (.inr (.inr key))) →
    NARG.Verifier.knowledgeSoundness
      ((oracleVerifier (whir W)).toPlain.withGrinding chk Nonce).fiatShamir
      (world.prod (.cached _)) counts (whirInRel C k A) (whirOutRel W.close.terminalMode) Dec
      (fun q => (q + kk : ℕ) * ((2 : ℝ≥0∞) ^ 128)⁻¹)

/-- **The batch-opening statement** of a WHIR spec: for stripes for which the batch relation
    fails, with `λ` uniform and provers within the query budget `Q`, the
    `λ`-combined statement is accepted with probability at most `num l/|F| + (Q + kk)·2^-128`. -/
def Sound (W : WhirSpec K ⟨Fin (2 ^ n)⟩ k C)
    (chk : ChallengeNode plainRoles (whirSpec W).toPlain → GrindingCheck) (A kk : ℕ)
    (num : ℕ → ℕ) : Prop :=
  ∀ [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    (Nonce : ChallengeNode plainRoles (whirSpec W).toPlain → Type)
    [DecidableEq (ExtractInput K ⟨Fin (2 ^ n)⟩ k c)]
    [DecidableEq (ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding chk Nonce))]
    [∀ c, SampleableType (challengeSpec plainRoles
      ((whirSpec W).toPlain.withGrinding chk Nonce) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path
      ((whirSpec W).toPlain.withGrinding chk Nonce))) → Type}
    (Dec : ExtractInput K ⟨Fin (2 ^ n)⟩ k c →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (FreeM.Path ((whirSpec W).toPlain.withGrinding chk Nonce)))
        (roles := plainRoles) (ProverOut := ProverOut) (ExtractOutput W) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput K ⟨Fin (2 ^ n)⟩ k c × ChallengeNode plainRoles
        ((whirSpec W).toPlain.withGrinding chk Nonce))) → Prop)
    [DecidablePred counts], (∀ key, counts (.inr (.inr key))) →
    ∀ {l : ℕ} (w : EvaluableWeight K (k + c)) (cs : Fin (l + 1) → K)
      (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → K),
      ¬ BatchRel (encL C k) (valL w) A cs U →
    ∀ (Q : ℕ) (adv : K → NARG.BoundedProver _ (ExtractInput K ⟨Fin (2 ^ n)⟩ k c) _
      ProverOut counts Q),
      (∑ x : K,
        (((oracleVerifier (whir W)).toPlain.withGrinding chk Nonce).fiatShamir.adaptiveModelOn
          (world.prod (.cached _))
          (fun a : NARG.BoundedProver _ (ExtractInput K ⟨Fin (2 ^ n)⟩ k c) _ ProverOut
            counts Q => a.val)).outcome (adv x)
          {z | z.1 = (⟨w, ∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j⟩, combineRows U x) ∧
            ((Dec z.1).judgement).valid (whirOutRel W.close.terminalMode) z.2}) /
          Fintype.card K ≤
        ((num l : ℕ) : ℝ≥0∞) / Fintype.card K + (Q + kk : ℕ) * ((2 : ℝ≥0∞) ^ 128)⁻¹

/-- The Fiat–Shamir claim and a count of exceptional `λ` give the batch-opening statement. -/
theorem sound (W : WhirSpec K ⟨Fin (2 ^ n)⟩ k C)
    (chk : ChallengeNode plainRoles (whirSpec W).toPlain → GrindingCheck) (A kk : ℕ)
    (num : ℕ → ℕ) (hfs : FS W chk A kk)
    (hcount : ∀ {l : ℕ} (w : EvaluableWeight K (k + c)) (cs : Fin (l + 1) → K)
      (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → K),
      ¬ BatchRel (encL C k) (valL w) A cs U → ∀ S : Finset K,
        (∀ x ∈ S, OneRel (encL C k) (valL w) A (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j)
          (combineRows U x)) → #S ≤ num l) :
    Sound W chk A kk num := by
  intro _ Nonce _ _ _ world _ ProverOut Dec counts _ hcounts l w cs U hbad Q adv
  exact batch_false_accept_count C A (num l) _ _ counts _ Dec _
    (hfs Nonce world Dec counts hcounts) w cs U (hcount w cs U hbad) Q adv

end Spec

section Ziren

variable (En : Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5)

/-- The count of exceptional `λ` within unique decoding, for a product encoding. -/
theorem unique_count {k c n : ℕ} (E : ProductEncoding K c (Fin (2 ^ n))) (hcn : c ≤ n) (A : ℕ)
    (hA : 2 ^ n + 2 ^ c ≤ 2 * A) (hAn : A ≤ 2 ^ n) {l : ℕ} (w : EvaluableWeight K (k + c))
    (cs : Fin (l + 1) → K) (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → K)
    (hbad : ¬ BatchRel (encL E.toEvaluableCode k) (valL w) A cs U) (S : Finset K)
    (hS : ∀ x ∈ S, OneRel (encL E.toEvaluableCode k) (valL w) A
      (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (combineRows U x)) : #S ≤ l + 2 ^ n * l :=
  interleaved_lambda_count (domain := E.dom) (by positivity)
    (Nat.pow_le_pow_right (by norm_num) hcn) hA hAn _ (encL_injective E hcn) (encL_row E)
    (encL_surj E) (valL w) cs U hbad S hS

/-- **The batch opening of the core schedule, sequential order**: the bound is
    `(l + 2^19·l)/|F| + (Q + 39)·2^-128`. -/
theorem core_seq : Sound (Seq.W En φ Grind.Core.S Grind.Core.hF)
    (Seq.checks En φ Generated.core Grind.Core.S Grind.Core.hF) 393216 39
    (fun l => l + 2 ^ 19 * l) := by
  refine sound _ _ _ _ _ ?_ fun w cs U hbad S hS =>
    unique_count (enc0 En φ Grind.Core.S Grind.Core.hF) (show 18 ≤ 19 by norm_num) 393216
      (show 2 ^ 19 + 2 ^ 18 ≤ 2 * 393216 by norm_num) (show 393216 ≤ 2 ^ 19 by norm_num)
      w cs U hbad S hS
  intro _ Nonce _ _ _ world _ _ Dec counts _ hcounts
  exact (SeqSchedules.Core.fs En φ).2 Nonce world Dec counts hcounts

/-- **The batch opening of the shrink schedule, sequential order**: the bound is
    `(l + 2^20·l)/|F| + (Q + 39)·2^-128`. -/
theorem shrink_seq : Sound (Seq.W En φ Grind.Shrink.S Grind.Shrink.hF)
    (Seq.checks En φ Generated.shrink Grind.Shrink.S Grind.Shrink.hF) 655360 39
    (fun l => l + 2 ^ 20 * l) := by
  refine sound _ _ _ _ _ ?_ fun w cs U hbad S hS =>
    unique_count (enc0 En φ Grind.Shrink.S Grind.Shrink.hF) (show 18 ≤ 20 by norm_num) 655360
      (show 2 ^ 20 + 2 ^ 18 ≤ 2 * 655360 by norm_num) (show 655360 ≤ 2 ^ 20 by norm_num)
      w cs U hbad S hS
  intro _ Nonce _ _ _ world _ _ Dec counts _ hcounts
  exact (SeqSchedules.Shrink.fs En φ).2 Nonce world Dec counts hcounts

/-- **The batch opening of the compress schedule** (block mode): the bound is
    `(4·2^36 + 97)·l/|F| + (Q + 38)·2^-128`. -/
theorem compress : Sound (ScheduleBits.W En φ Grind.Compress.S Grind.Compress.hF)
    (ScheduleBits.checks En φ Generated.compress Grind.Compress.S Grind.Compress.hF) 3460189 38
    (fun l => (4 * 2 ^ 36 + 97) * l) := by
  refine sound _ _ _ _ _ ?_ fun w cs U hbad S hS =>
    TupleList.compress_lambda_count (enc0 En φ Grind.Compress.S Grind.Compress.hF) w cs U hbad S hS
  intro _ Nonce _ _ _ world _ _ Dec counts _ hcounts
  exact (Grind.Compress.fs En φ).2 Nonce world Dec counts hcounts

end Ziren

end Composition.Ziren.Ark.BatchModes
