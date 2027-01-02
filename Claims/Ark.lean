module

public import Claims.Pcs
public import Composition.Ziren.Ark.Params
public import Composition.Ziren.Ark.Schedules
public import Composition.Ziren.Ark.InterleavedParams
public import Composition.Ziren.Ark.Grinding
public import Composition.Ziren.Ark.Refinement
public import Composition.Ziren.Ark.FinalCheck
public import Composition.Ziren.Ark.Weights
public import Composition.Ziren.Ark.IBound
public import Composition.Ziren.Ark.DomainId
public import Composition.Ziren.Ark.GenOrder
public import Composition.Ziren.Ark.Grind.Core
public import Composition.Ziren.Ark.Grind.Shrink
public import Composition.Ziren.Ark.Grind.Compress
public import Composition.Ziren.Ark.Word0
public import Composition.Ziren.Ark.Eval
public import Composition.Ziren.Ark.Single
public import Composition.Ziren.Ark.SinglePlain
public import Composition.Ziren.Ark.SingleMulti
public import Composition.Ziren.Ark.SingleMerkle
public import Composition.Ziren.Ark.SingleExample
public import Composition.Ziren.Ark.SingleExample2
public import Composition.Ziren.Ark.SingleLoaded
public import Composition.Ziren.Ark.BatchSound
public import Composition.Ziren.Soundness.Virtual
public import Composition.Ziren.Ark.Layout
public import Composition.Ziren.Ark.Stripes
public import Composition.Ziren.Ark.SeqSchedules
public import Composition.Ziren.Ark.JohnsonCompress
public import Composition.Ziren.Ark.OodSplit
public import Composition.Ziren.Ark.BatchModes
public import Composition.Ziren.Ark.Evaluated
public import Composition.Ziren.Ark.ZirenVerifier
public import Composition.Ziren.Ark.SeqAt
public import Composition.Ziren.Ark.ShrinkStripes
public import Composition.Ziren.Ark.SpecTranscript
public import Composition.Ziren.Ark.StripeBound
public import Composition.Ziren.Ark.ZirenAccept

open Spec.Ziren Spec.Ziren.Whir Composition.Ziren.ACFY24 Composition.Ziren.Ark
open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor CompPoly

namespace Formal
variable {E : Type}

/-- **ArkLib round-by-round knowledge soundness for any product encoding.** If Compress or Shrink
    loads a WHIR schedule whose folded domains have at most `2 ^ 24` points, which samples out of
    domain at every level, and whose words all have list-size certificates, then ArkLib's WHIR
    verifier over `KoalaBear.Ext5` with that schedule's parameters is round-by-round knowledge
    sound with ArkLib's per-stage errors. The verifier uses Ziren's multilinear OOD samples,
    interleaved two-adic domains, and any product encoding `En`. The errors do not depend on
    `En`. -/
public theorem whir_arklib_rbr (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) {cfg : Config} {n : Nat}
    {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) (cert : Word → ℕ × ℕ)
    (hs : (shape tr tr.layers tr.firstRate).Folded 24)
    (ho : (shape tr tr.layers tr.firstRate).Sampled)
    (ok : Certified cert (shape tr tr.layers tr.firstRate)) :
    let P := GenOrder.zirenP φ _ hs
    let cs := toICert (GenOrder.zirenDomain φ) cert _ hs
    (oracleVerifier (whir (Interleaved.whirSpec' En P))).rbrKnowledgeSoundness
      (whirInRel (Interleaved.icode En P.domain _) _ cs.thr)
      (whirOutRel (Interleaved.whirSpec' En P).close.terminalMode)
      (whirRbrError (Interleaved.whirSpec' En P) (Interleaved.whirBounds En P cs)
        (Interleaved.whirErrors P cs)) :=
  have hshape := whir_acfy24_shape h
  GenOrder.zirenP_rbr En φ cert _ hs hshape.2.1 hshape.2.2.1 ho ok

/-- A smooth shape has folded domains of at most `2 ^ m` points. -/
public theorem smooth_folded {m : ℕ} {s : Shape} (h : s.Smooth m) : s.Folded m :=
  fun w hw => le_trans (Nat.le_add_left _ _) (h w hw)

/-- **Ziren's encoding on smooth schedules.** Under the hypotheses of `whir_arklib_rbr`, with the
    domains of `2 ^ (rows + folded)` points of `Smooth 24` (core and shrink), the WHIR verifier
    with Ziren's monomial encoding is round-by-round knowledge sound with ArkLib's per-stage
    errors. -/
public theorem whir_arklib_mle_rbr (φ : KoalaBear.Field →+* KoalaBear.Ext5) {cfg : Config} {n : Nat} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) (cert : Word → ℕ × ℕ)
    (hs : (shape tr tr.layers tr.firstRate).Smooth 24)
    (ho : (shape tr tr.layers tr.firstRate).Sampled)
    (ok : Certified cert (shape tr tr.layers tr.firstRate)) :
    let P := GenOrder.zirenP φ _ (smooth_folded hs)
    let cs := toICert (GenOrder.zirenDomain φ) cert _ (smooth_folded hs)
    (oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder P))).rbrKnowledgeSoundness
      (whirInRel (Interleaved.icode Interleaved.monomialEncoder P.domain _) _ cs.thr)
      (whirOutRel (Interleaved.whirSpec' Interleaved.monomialEncoder P).close.terminalMode)
      (whirRbrError (Interleaved.whirSpec' Interleaved.monomialEncoder P)
        (Interleaved.whirBounds Interleaved.monomialEncoder P cs) (Interleaved.whirErrors P cs)) :=
  whir_arklib_rbr _ φ h cert _ ho ok

/-- **The pinned core and shrink schedules.** A WHIR schedule loaded with the recorded core or
    shrink configuration of the pinned Ziren meets every structural hypothesis of
    `whir_arklib_rbr` and `whir_arklib_mle_rbr`: chained, fitting, sampled at every level and
    with domains of at most `2 ^ 24` points. Only the list-size certificates remain. -/
public theorem whir_pinned_admissible {cfg : Config} {n : Nat} {p : ProofData E}
    {tr : Schedule E} {w : Parameters} (h : Loaded cfg n p tr w)
    (hc : (cfg, n) = (Generated.core, Generated.coreHeight) ∨
      (cfg, n) = (Generated.shrink, Generated.shrinkHeight)) :
    Schedules.Admissible (shape tr tr.layers tr.firstRate) := by
  rw [Schedules.loaded_shape h]
  rcases hc with hc | hc <;> cases hc
  · exact Schedules.core_admissible
  · exact Schedules.shrink_admissible

/-- **Ziren's encoding on interleaved domains.** The instance of `whir_arklib_rbr` with Ziren's
    monomial encoding `m ↦ (x ↦ Σ_w m_w x^w)`, which matches its final check
    (`refine_final_expansion`). No domain of `2 ^ (rows + folded)` points is needed. -/
public theorem whir_interleaved_rbr (φ : KoalaBear.Field →+* KoalaBear.Ext5) {cfg : Config} {n : Nat} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) (cert : Word → ℕ × ℕ)
    (hs : (shape tr tr.layers tr.firstRate).Folded 24)
    (ho : (shape tr tr.layers tr.firstRate).Sampled)
    (ok : Certified cert (shape tr tr.layers tr.firstRate)) :
    let P := GenOrder.zirenP φ _ hs
    let cs := toICert (GenOrder.zirenDomain φ) cert _ hs
    (oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder P))).rbrKnowledgeSoundness
      (whirInRel (Interleaved.icode Interleaved.monomialEncoder P.domain _) _ cs.thr)
      (whirOutRel (Interleaved.whirSpec' Interleaved.monomialEncoder P).close.terminalMode)
      (whirRbrError (Interleaved.whirSpec' Interleaved.monomialEncoder P)
        (Interleaved.whirBounds Interleaved.monomialEncoder P cs) (Interleaved.whirErrors P cs)) :=
  whir_arklib_rbr _ φ h cert hs ho ok

/-- A schedule loaded with the recorded compress configuration meets every structural hypothesis
    of `whir_interleaved_rbr`, and not `Smooth 24`. -/
public theorem whir_compress_admissible {cfg : Config} {n : Nat} {p : ProofData E}
    {tr : Schedule E} {w : Parameters} (h : Loaded cfg n p tr w)
    (hc : cfg = Generated.compress) (hn : n = Generated.compressHeight) :
    (shape tr tr.layers tr.firstRate).Folded 24 ∧ (shape tr tr.layers tr.firstRate).Sampled ∧
      ¬ (shape tr tr.layers tr.firstRate).Smooth 24 := by
  rw [Schedules.loaded_shape h, hc, hn]
  exact ⟨compress_admissible.2.2.2, compress_admissible.2.2.1, compress_not_smooth⟩

/-- **Fiat–Shamir with grinding** (ArkLib's reduction, composed with ArkLib's WHIR theorem). For
    any WHIR specification meeting ArkLib's security hypotheses, the Fiat–Shamir transform of the
    plain verifier with proof-of-work checks `g` is knowledge sound in ArkLib's cached random
    oracle model with error `(Q + whirChallenges W) · e` at query budget `Q`, whenever every node
    error times its pass probability is at most `e`. -/
public theorem whir_fiatShamir_grinding {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] {D : FinDomain} {k n A : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es)
    (g : ChallengeNode plainRoles (whirSpec W).toPlain → GrindingCheck)
    (Nonce : ChallengeNode plainRoles (whirSpec W).toPlain → Type)
    [DecidableEq (ExtractInput F D k n)]
    [DecidableEq (ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding g Nonce))]
    [∀ c, SampleableType
      (challengeSpec plainRoles ((whirSpec W).toPlain.withGrinding g Nonce) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg
      (FreeM.Path ((whirSpec W).toPlain.withGrinding g Nonce))) → Type}
    (Dec : ExtractInput F D k n → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (FreeM.Path ((whirSpec W).toPlain.withGrinding g Nonce)))
      (roles := plainRoles) (ProverOut := ProverOut) (ExtractOutput W) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding g Nonce))) → Prop)
    [DecidablePred counts] (hcounts : ∀ key, counts (.inr (.inr key))) (e : ENNReal)
    (hε : ∀ c, whirRbrError W P es c.erase * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤ e) :
    NARG.Verifier.knowledgeSoundness
      ((oracleVerifier (whir W)).toPlain.withGrinding g Nonce).fiatShamir
      (world.prod (.cached _)) counts (whirInRel C k A)
      (whirOutRel W.close.terminalMode) Dec (fun q => (q + whirChallenges W : ℕ) * e) :=
  Grinding.whir_fiatShamir_grinding W P es hsec g Nonce world Dec counts hcounts e hε

/-- **Refinement, sum-check codec.** Ziren's round equations over messages `(a, b, c)` hold exactly
    when each message passes its sum check and ArkLib's scalar claim chain over the encoded
    messages `(a, b + 2a)` ends at the final claim. -/
public theorem refine_sumcheck_codec {F : Type} [Field F] (y σ : F) (ms : List (Message F)) :
    RoundEquations y σ (ms.map asRound) ↔
      Refinement.Checks σ ms ∧
        Refinement.arkFold σ (ms.map fun m => (Refinement.encode m, m.challenge)) = y :=
  Refinement.roundEquations_iff y σ ms

/-- **Refinement, batching exponents.** Ziren's claim update `y + Σ ρ^(1+i) v_i` is ArkLib's
    power-schedule combination of the claim list `y :: vs`. -/
public theorem refine_batch_exponents {F : Type} [Field F] (ρ y : F) (vs : List F) :
    y + powers ρ 1 vs =
      (BatchSchedule.power F (y :: vs).length).combine ρ (fun i => (y :: vs).get i) :=
  Refinement.batch_eq_combine ρ y vs

/-- **Final-check identification.** Ziren's `expansion poly` at the power point of `y` is the
    codeword at `y` of ArkLib's monomial product encoding of `w ↦ poly[w]`. -/
public theorem refine_final_expansion {F : Type} [Field F] (n : ℕ) (poly : List F)
    (h : poly.length = 2 ^ n) (y : F) :
    expansion poly (FinalCheck.pows y n) =
      (ProductEncoding.monomial (Function.Embedding.refl F) n).toEvaluableCode.enc
        (fun w => poly.getD w 0) y :=
  FinalCheck.expansion_eq_monomial_enc n poly h y

/-- **Refinement, bit order.** Ziren's `multilinear vs p`, which folds a leaf by the round
    challenges, is ArkLib's `tableEval` of the table of `vs` at `p`: list entry `i` is table entry
    `i`, and point entry `l` is variable `l`, the lowest first. -/
public theorem refine_bit_order {F : Type} [Field F] (vs p : List F)
    (h : vs.length = 2 ^ p.length) :
    Logup.multilinear vs p = tableEval (Weights.tab p.length vs) (Weights.pt p.length p) :=
  Weights.multilinear_eq_tableEval vs p h

/-- **Refinement, query weights.** A query term of Ziren's closing sum at the power point of `y`
    contributes its coefficient times the inner product of `poly` with the monomial weight of `y`,
    folded by the term's challenges oldest first on the lowest bit, as ArkLib's scalar round
    does. -/
public theorem refine_query_weight {F : Type} [Field F] (n final : ℕ) (fr poly : List F)
    (y a : F) (rs : List F) (hp : poly.length = 2 ^ final)
    (hrs : (fr.drop (n - (final + rs.length))).take rs.length = rs) :
    contribution n final fr poly ⟨.monomial, FinalCheck.pows y (rs.length + final), a,
        final + rs.length⟩ =
      a * Weights.inner (Weights.foldAll (c := final) rs (Weights.monoT y (final + rs.length)))
        (Weights.tab final poly) :=
  Weights.contribution_monomial n final fr poly y a rs hp hrs

/-- **Refinement, OOD weights.** An OOD term at `z` contributes its coefficient times the inner
    product of `poly` with the equality weight of `z`, folded the same way. -/
public theorem refine_ood_weight {F : Type} [Field F] (n final : ℕ) (fr poly z : List F) (a : F)
    (rs : List F) (hp : poly.length = 2 ^ final) (hz : z.length = final + rs.length)
    (hrs : (fr.drop (n - (final + rs.length))).take rs.length = rs) :
    contribution n final fr poly ⟨.lagrange, z, a, final + rs.length⟩ =
      a * Weights.inner (Weights.foldAll (c := final) rs (Weights.eqT (final + rs.length) z))
        (Weights.tab final poly) :=
  Weights.contribution_lagrange n final fr poly z a rs hp hz hrs

/-- **Refinement, claim order.** The terms a Ziren level adds have the coefficients
    `ρ^1, …, ρ^(s+t)`, OOD terms first and query terms second. That is ArkLib's power schedule over
    the folded claim followed by the OOD and read claims. -/
public theorem refine_claim_order {F : Type} [Field F] (n : ℕ) (ρ : F)
    (ood stir : List (F × List F)) :
    (termsAt .lagrange n ρ 1 ood ++ termsAt .monomial n ρ (1 + ood.length) stir).map Term.coeff =
      (List.range (ood ++ stir).length).map fun i => ρ ^ (i + 1) :=
  Weights.level_coeffs n ρ ood stir

/-- **The error sum of the claimed model.** Along every path of the interleaved WHIR protocol, for
    any encoder, the round-by-round errors sum to at most `iErrorBound`, which is ArkLib's
    closed-form ACFY24 error bound read off the interleaved parameters. -/
public theorem whir_interleaved_error_sum {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] (En : Interleaved.Encoder F) {k c n : ℕ} (P : Interleaved.IParams F k c n)
    (cs : Interleaved.ICert P) (path : FreeM.Path (whirSpec (Interleaved.whirSpec' En P))) :
    ∑ c ∈ challengeNodesOn oracleRoles (whirSpec (Interleaved.whirSpec' En P)) path,
        whirRbrError (Interleaved.whirSpec' En P) (Interleaved.whirBounds En P cs)
          (Interleaved.whirErrors P cs) c ≤
      IBound.iErrorBound P cs :=
  IBound.rbrError_sum_le En P cs path

/-- **The bound in closed form.** For a chained Ziren shape on the two-adic domains of
    `KoalaBear.Ext5` whose fold bounds are at most `fold w`, `iErrorBound` is at most the real
    expression `Bound.boundR`. -/
public theorem whir_interleaved_bound_real (φ : KoalaBear.Field →+* KoalaBear.Ext5) (cert : Word → ℕ × ℕ) (fold : Word → ℝ)
    (hf0 : ∀ w, 0 ≤ fold w) (s : Shape) (h : s.Folded 24) (hc : s.Chained)
    (hf : ∀ w ∈ s.words, acfy24FoldBound (Fintype.card KoalaBear.Ext5) (2 ^ w.folded)
        (2 ^ w.code - 1) (cert w).1 ≤ ENNReal.ofReal (fold w)) :
    IBound.iErrorBound (GenOrder.zirenP φ s h) (toICert (GenOrder.zirenDomain φ) cert s h) ≤
      ENNReal.ofReal (Bound.boundR (Fintype.card KoalaBear.Ext5) cert fold s) :=
  IBound.ierrorBound_le _ cert fold hf0 s h hc hf

/-- **Refinement, domain identification.** If `g` has order `2 ^ m`, a Ziren query point
    `point g bits n` with at most `m` bits is the power point of the domain point at position
    `index bits` of the embedding `i ↦ g ^ i`. -/
public theorem refine_domain {F : Type} [Field F] {m : ℕ} (g : F) (hg : orderOf g = 2 ^ m)
    (bits : List Bool) (hb : bits.length ≤ m) (n : ℕ) :
    point g bits n = FinalCheck.pows
      (DomainId.powEmbedding g hg ⟨Spec.Ziren.Whir.index bits,
        lt_of_lt_of_le (DomainId.index_lt bits) (Nat.pow_le_pow_right (by norm_num) hb)⟩) n :=
  DomainId.point_eq_pows_embedding g hg bits hb n

/-- **Generator order.** Ziren's two-adic generator `gen j`, CompPoly's
    `KoalaBear.twoAdicGenerators[j]`, has order `2 ^ j` in `KoalaBear.Ext5` for `j ≤ 24`, under any
    ring hom. -/
public theorem ziren_gen_order (φ : KoalaBear.Field →+* KoalaBear.Ext5) (j : ℕ) (hj : j ≤ 24) :
    orderOf (φ (GenOrder.gen j)) = 2 ^ j :=
  GenOrder.gen_order φ j hj

/-- The quintic extension has a smooth domain of every size up to `2 ^ 24`. -/
public theorem ext5_smooth_domains {m : ℕ} (hm : m ≤ 24) :
    Nonempty (SmoothCosetFftDomain m KoalaBear.Ext5) :=
  ext5_smooth_domain hm

/-! Regression guard for the encoding: Ziren's final check and the model's encoder must read the
    same non-symmetric message the same way. The multilinear-table encoding would read `[1, 2]` at
    `3` as `(1 - 3)·1 + 3·2 = 4`, not `7`. -/

/-- Ziren's final check reads `[1, 2]` at `3` as `1 + 2·3 = 7`. -/
example : expansion ([1, 2] : List ℚ) (FinalCheck.pows 3 1) = 7 := by
  simp [expansion, FinalCheck.pows, Spec.Ziren.Logup.vertices, Spec.Ziren.Whir.monomial]; norm_num

/-- The model's encoder reads the same message at the domain point `3` as `7`. -/
example : (Interleaved.icode Interleaved.monomialEncoder
    (⟨fun i : Fin (2 ^ 1) => (i : ℚ) + 3,
      fun a b h => Fin.ext (by exact_mod_cast add_right_cancel h)⟩) 1).enc
    (Weights.tab 1 [1, 2]) 0 = 7 := by
  rw [ProductEncoding.monomial_enc_apply]
  simp [Weights.tab, Fin.sum_univ_two]; norm_num

/-- **Per-node grinding bound.** If every stage term of a WHIR spec meets `2^-128` after its
    grinding bits (`WhirGood`), then at every challenge node `c`,
    `whirRbrError c · 2^-(whirBits c) ≤ 2^-128`. -/
public theorem whir_node_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {D : FinDomain} {k n A : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors) (bs : NodeBound.LevelBitsSeq)
    (cfb : ℕ → ℕ) (cqb : ℕ) (h : NodeBound.WhirGood W P es bs cfb cqb) (c) :
    whirRbrError W P es c * ((2 : ENNReal) ^ NodeBound.whirBits W bs cfb cqb c)⁻¹ ≤
      ((2 : ENNReal) ^ 128)⁻¹ :=
  NodeBound.whir_node_good W P es bs cfb cqb h c

/-- **Fiat–Shamir with Ziren's grinding, core schedule.** On Ziren's domains, with the bits of
    the generated core schedule at each challenge node, every path has 37 challenges and the
    Fiat–Shamir transform is knowledge sound with error `(Q + 37) · 2^-128`. -/
public theorem core_fiatShamir_grinding (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    Schedules.shapeOf Generated.core Generated.coreHeight = Grind.Core.S ∧
      ScheduleBits.FSGrind En φ Generated.core Grind.Core.cert Grind.Core.S Grind.Core.hF 37 :=
  ⟨Grind.Core.S_eq, Grind.Core.fs En φ⟩

/-- **Fiat–Shamir with Ziren's grinding, shrink schedule**: 37 challenges per path, error
    `(Q + 37) · 2^-128`. -/
public theorem shrink_fiatShamir_grinding (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    Schedules.shapeOf Generated.shrink Generated.shrinkHeight = Grind.Shrink.S ∧
      ScheduleBits.FSGrind En φ Generated.shrink Grind.Shrink.cert Grind.Shrink.S
        Grind.Shrink.hF 37 :=
  ⟨Grind.Shrink.S_eq, Grind.Shrink.fs En φ⟩

/-- **Fiat–Shamir with Ziren's grinding, compress schedule**: 38 challenges per path, error
    `(Q + 38) · 2^-128`. -/
public theorem compress_fiatShamir_grinding (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    Schedules.shapeOf Generated.compress Generated.compressHeight = Grind.Compress.S ∧
      ScheduleBits.FSGrind En φ Generated.compress Grind.Compress.cert Grind.Compress.S
        Grind.Compress.hF 38 :=
  ⟨Grind.Compress.S_eq, Grind.Compress.fs En φ⟩

/-! Regression guards for the bit map. ArkLib's round 0 of a level is Ziren's last fold round;
    a zero error meets the target at any bits, and error 1 with no bits does not. -/
example : ScheduleBits.foldBits ⟨4, [20, 19, 18, 17], 26, 28, 2, 11⟩ 0 = 17 := rfl
example : ScheduleBits.foldBits ⟨4, [20, 19, 18, 17], 26, 28, 2, 11⟩ 3 = 20 := rfl
example : NodeBound.Good 0 0 := NodeBound.good_zero 0
example : ¬ NodeBound.Good 1 0 := by
  unfold NodeBound.Good
  simp only [pow_zero, inv_one, mul_one, not_le]
  exact ENNReal.inv_lt_one.mpr (by norm_num)

/-- **The combined word is ArkLib's polynomial curve.** Position `p` of Ziren's
    `λ`-combination `powers λ 0 [u 0 p, …, u l p]` is `Curve.polynomialCurveEval u λ p`. -/
public theorem lambda_combined_curve {F : Type} [Field F] {n m : ℕ} (u : Fin m → Fin n → F)
    (x : F) (p : Fin n) :
    powers x 0 (List.ofFn fun i => u i p) = Curve.polynomialCurveEval (F := F) (A := F) u x p :=
  Composition.Ziren.Soundness.combined_eq_curve u x p

/-- **The lambda step, BCIKS20 Theorem 6.1.** If no codeword tuple is in correlated agreement
    with `u` within `δ` at most the unique-decoding radius, then at most `n·l` values of `λ`
    make the combined word `δ`-close to the Reed–Solomon code. -/
public theorem lambda_far_count {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] {n : ℕ} [NeZero n] {l deg : ℕ} (hdeg : 0 < deg) {domain : Fin n ↪ F}
    {δ : NNReal}
    (hδ : δ ≤ Code.relativeUniqueDecodingRadius (ReedSolomon.code domain deg : Set (Fin n → F)))
    (u : Fin (l + 1) → Fin n → F) (hfar : ∀ v, ¬ Composition.Ziren.Soundness.Correlated domain deg δ u v) :
    (ProximityGap.coeffs_of_close_proximity_curve (F := F) δ u
      (ReedSolomon.toFinset domain deg)).card ≤ n * l :=
  Composition.Ziren.Soundness.far_lambda_count hdeg hδ u hfar

/-- **The batch-opening bound.** If the claims differ from the values of every codeword tuple in
    correlated agreement with the committed words, and the single-word verifier accepts at most
    `e` inner outcomes whenever the combined word is far, or is close to a codeword with another
    value, then at most `(l + n·l)·|Ω| + |F|·e` pairs `(λ, ω)` are accepted. -/
public theorem batch_opening_count {F Ω : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] [Fintype Ω] {n : ℕ} [NeZero n] {l deg : ℕ} (hdeg : 0 < deg)
    {domain : Fin n ↪ F} {δ : NNReal}
    (hδ : δ ≤ Code.relativeUniqueDecodingRadius (ReedSolomon.code domain deg : Set (Fin n → F)))
    (u : Fin (l + 1) → Fin n → F) (val : (Fin n → F) →ₗ[F] F) (cs : Fin (l + 1) → F)
    (hbad : ∀ v, Composition.Ziren.Soundness.Correlated domain deg δ u v → cs ≠ fun i => val (v i))
    (accept : F → Ω → Prop) [∀ x ω, Decidable (accept x ω)] (e : ℕ)
    (single : ∀ x : F,
      (x ∉ ProximityGap.coeffs_of_close_proximity_curve (F := F) δ u
          (ReedSolomon.toFinset domain deg) ∨
        ∃ w ∈ ReedSolomon.code domain deg,
          δᵣ(Curve.polynomialCurveEval (F := F) (A := F) u x, w) ≤ δ ∧
          powers x 0 (List.ofFn cs) ≠ val w) →
      (Finset.univ.filter fun ω => accept x ω).card ≤ e) :
    (Finset.univ.filter fun p : F × Ω => accept p.1 p.2).card ≤
      (l + n * l) * Fintype.card Ω + Fintype.card F * e :=
  Composition.Ziren.Soundness.batch_opening_count hdeg hδ u val cs hbad accept e single

/-- **Word 0 is in the unique-decoding regime.** The Reed–Solomon code of word 0 on Ziren's domain
    has unique-decoding radius `1/4` for core and `3/8` for shrink. -/
public theorem word0_radius (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    Code.relativeUniqueDecodingRadius
      (ReedSolomon.code (GenOrder.zirenDomain φ 19 (by norm_num)) (2 ^ 18) :
        Set (Fin (2 ^ 19) → KoalaBear.Ext5)) = 1 / 4 ∧
    Code.relativeUniqueDecodingRadius
      (ReedSolomon.code (GenOrder.zirenDomain φ 20 (by norm_num)) (2 ^ 18) :
        Set (Fin (2 ^ 20) → KoalaBear.Ext5)) = 3 / 8 :=
  ⟨Word0.core_radius φ, Word0.shrink_radius φ⟩

/-! Cases of the lambda step: two words combine as `u 0 + λ·u 1`, and a set of `λ` with no
    accepted inner outcome outside an empty exceptional set gives the bound `|F|·0`. -/
example (x c₀ c₁ : ℚ) : powers x 0 (List.ofFn ![c₀, c₁]) = c₀ + x * c₁ := by
  rw [Composition.Ziren.Soundness.powers_ofFn]; simp [Fin.sum_univ_two]
example : (Finset.univ.filter fun _ : ZMod 5 × Bool => False).card ≤
    (∅ : Finset (ZMod 5)).card * 2 + 5 * 0 := by simp

/-- **ArkLib's WHIR verifier on a run, in closed form.** On the interleaved instance with any
    product encoding, the oracle verifier accepts the transcript of the moves `d` exactly when
    `Eval.Accepts` holds: level by level the claim becomes the batched claim, and at the end every
    read claim and the folded claim hold on the final message. Every transcript is the transcript
    of some moves (`Eval.toTr_surjective`). -/
public theorem whir_arklib_accepts_iff {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (En : Interleaved.Encoder K) {k c n : ℕ} (P : Interleaved.IParams K k c n)
    (d : Eval.IData P) (cl : LinearClaim K (k + c)) (o : Fin (2 ^ n) → Fin (2 ^ k) → K) :
    ((oracleVerifier (whir (Interleaved.whirSpec' En P))).verifyWith cl
      (toView _ (Eval.toTr En P d)) (o, viewMessages _ (Eval.toTr En P d))).isSome ↔
      Eval.Accepts En P d cl o :=
  Eval.verify_iff En P d cl o

/-- **Single-commitment refinement.** Take one commitment `root` to a batch with claimed values
    `b` at `point`, a schedule `tr` with the shape of the parameters `P` (`Single.Shaped`), words
    `o` and `w`, and assume Merkle binding (`Single.Binding`): every authenticated opening of a
    source shows the column of its word. Then Ziren's opening equations `Batch` hold exactly when

    * Ziren's extra checks hold (`Single.Side`): each sum-check message passes
      `p(0) + p(1) = σ`, and each opening buffer authenticates against its source; and
    * ArkLib's WHIR oracle verifier, with Ziren's monomial encoding, accepts the encoded
      transcript `Single.enc` on the input claim "the equality weight of `point` has value
      `powers lambda 0 b`", reading `o` and the words `w`.

    The encoding drops the third coefficient of each sum-check message, which the sum check
    determines. Merkle binding is a hypothesis and is not proved. -/
public theorem whir_single_refinement {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h : Hashing K) (gen : ℕ → Jagged.Base) (tr : Schedule K) {k c n : ℕ}
    (P : Interleaved.IParams K k c n) (w : Single.Words P) (o : Fin (2 ^ n) → Fin (2 ^ k) → K)
    (root : Digest Jagged.Base) (point b : List K)
    (hs : Single.Shaped h gen tr P tr.layers tr.firstRate) (hp : point.length = k + c)
    (hb : Single.Binding h tr P tr.layers w (.initial [root] [b.length]) o) :
    Batch h gen tr [root] point [b] ↔
      Single.Side h tr P tr.layers w (.initial [root] [b.length]) o (powers tr.lambda 0 b) ∧
      ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder P))).verifyWith
        (Single.inputClaim (k + c) tr.lambda point b)
        (toView _ (Eval.toTr Interleaved.monomialEncoder P (Single.enc tr P tr.layers w)))
        (o, viewMessages _
          (Eval.toTr Interleaved.monomialEncoder P (Single.enc tr P tr.layers w)))).isSome :=
  Single.batch_iff h gen tr P w o root point b hs hp hb

/-! Cases of the refinement on the instance `Single.Tiny` (one sum-check round, no query, one
    final coefficient `q`, point `[0]`, challenge `0`). The message `(q, 0, v - 2 q)` passes the
    sum check and the closing equation, and ArkLib's verifier accepts its encoding. The message
    `(q + 1, 0, v - 2 (q + 1))` passes the sum check and fails the closing equation, and ArkLib's
    verifier rejects its encoding. -/
example {K : Type} [Field K] [Fintype K] [DecidableEq K] (h : Hashing K) (gen : ℕ → Jagged.Base)
    (lam v q : K) (root : Digest Jagged.Base) (o : Fin (2 ^ 0) → Fin (2 ^ 1) → K) :
    let tr := Single.Tiny.tr lam q ⟨q, 0, v - 2 * q, 0⟩
    ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder
        Single.Tiny.P))).verifyWith (Single.inputClaim (1 + 0) tr.lambda [0] [v])
      (toView _ (Eval.toTr Interleaved.monomialEncoder Single.Tiny.P
        (Single.enc tr Single.Tiny.P tr.layers PUnit.unit)))
      (o, viewMessages _ (Eval.toTr Interleaved.monomialEncoder Single.Tiny.P
        (Single.enc tr Single.Tiny.P tr.layers PUnit.unit)))).isSome := by
  intro tr
  have hb : Batch h gen tr [root] [0] [[v]] :=
    (Single.Tiny.batch_iff' h gen lam v q 0 _ root).mpr ⟨by ring, by ring⟩
  exact ((whir_single_refinement h gen tr Single.Tiny.P PUnit.unit o root [0] [v]
    (Single.Tiny.shaped h gen lam q _) rfl (Single.Tiny.binding h lam q _ root o)).mp hb).2

example {K : Type} [Field K] [Fintype K] [DecidableEq K] (h : Hashing K) (gen : ℕ → Jagged.Base)
    (lam v q : K) (root : Digest Jagged.Base) (o : Fin (2 ^ 0) → Fin (2 ^ 1) → K) :
    let tr := Single.Tiny.tr lam q ⟨q + 1, 0, v - 2 * (q + 1), 0⟩
    ¬ ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder
        Single.Tiny.P))).verifyWith (Single.inputClaim (1 + 0) tr.lambda [0] [v])
      (toView _ (Eval.toTr Interleaved.monomialEncoder Single.Tiny.P
        (Single.enc tr Single.Tiny.P tr.layers PUnit.unit)))
      (o, viewMessages _ (Eval.toTr Interleaved.monomialEncoder Single.Tiny.P
        (Single.enc tr Single.Tiny.P tr.layers PUnit.unit)))).isSome := by
  intro tr hacc
  have hside := (Single.Tiny.side_iff h lam q v ⟨q + 1, 0, v - 2 * (q + 1), 0⟩ root o).mpr
    (by ring)
  have hb := (whir_single_refinement h gen tr Single.Tiny.P PUnit.unit o root [0] [v]
    (Single.Tiny.shaped h gen lam q _) rfl (Single.Tiny.binding h lam q _ root o)).mpr
    ⟨hside, hacc⟩
  have h2 := ((Single.Tiny.batch_iff' h gen lam v q 0 _ root).mp hb).2
  simp at h2

/-- **Single-commitment refinement for a loaded schedule.** `Single.Shaped` is discharged: for a
    schedule loaded by the recursive verifier from a configuration and a proof (`Loaded`), whose
    folded domains have at most `2 ^ 24` points, the parameters are those of the schedule's shape
    on Ziren's domains `i ↦ h.cast (gen j) ^ i` (`SingleLoaded.paramsOf`, the parameters of
    `GenOrder.zirenP`). `Loaded` gives the lengths, the number of bits of each sampled index and
    the length of each out-of-domain point. Merkle binding stays a hypothesis. -/
public theorem whir_single_refinement_loaded {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h : Hashing K) {cfg : Config} {n : ℕ} {p : ProofData K} {tr : Schedule K} {w : Parameters}
    (hl : Loaded cfg n p tr w) (hf : (shape tr tr.layers tr.firstRate).Folded 24)
    (ws : Single.Words (SingleLoaded.paramsOf h tr tr.layers tr.firstRate hf).2.2.2)
    (o : Fin (2 ^ (SingleLoaded.paramsOf h tr tr.layers tr.firstRate hf).2.2.1) →
      Fin (2 ^ (SingleLoaded.paramsOf h tr tr.layers tr.firstRate hf).1) → K)
    (root : Digest Jagged.Base) (point b : List K) (hp : point.length = n)
    (hb : Single.Binding h tr (SingleLoaded.paramsOf h tr tr.layers tr.firstRate hf).2.2.2
      tr.layers ws (.initial [root] [b.length]) o) :
    Batch h GenOrder.gen tr [root] point [b] ↔
      Single.Side h tr (SingleLoaded.paramsOf h tr tr.layers tr.firstRate hf).2.2.2 tr.layers ws
        (.initial [root] [b.length]) o (powers tr.lambda 0 b) ∧
      ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder
          (SingleLoaded.paramsOf h tr tr.layers tr.firstRate hf).2.2.2))).verifyWith
        (Single.inputClaim _ tr.lambda point b)
        (toView _ (Eval.toTr Interleaved.monomialEncoder _ (Single.enc tr _ tr.layers ws)))
        (o, viewMessages _
          (Eval.toTr Interleaved.monomialEncoder _ (Single.enc tr _ tr.layers ws)))).isSome :=
  SingleLoaded.batch_iff_loaded h hl hf ws o root point b hp hb

/-! Cases of the refinement on the instance `Single.Queried`: two variables, one level with one
    fold and one query, one final fold and one final query, on domains of one point. The
    openings authenticate (the root is the hash of the opened leaf), the shape and the binding
    hypotheses hold, and with the honest last message `a2 = q + ρ q` Ziren's equations hold and
    ArkLib's verifier accepts. With `a2 = q + ρ q + 1` every sum check and authentication still
    passes, and ArkLib's verifier rejects. -/
example {K : Type} [Field K] [Fintype K] [DecidableEq K] (h : Hashing K) (gen : ℕ → Jagged.Base)
    (q0 : Jagged.Base) (lam v rho : K) :
    let tr := Single.Queried.tr h q0 lam v rho (h.cast q0 + rho * h.cast q0)
    Batch h gen tr [Single.Queried.root0 h q0] [0, 0] [[v]] ∧
    ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder
        Single.Queried.P))).verifyWith (Single.inputClaim (1 + (1 + 0)) tr.lambda [0, 0] [v])
      (toView _ (Eval.toTr Interleaved.monomialEncoder Single.Queried.P
        (Single.enc tr Single.Queried.P tr.layers (Single.Queried.words h q0))))
      (Single.Queried.word0 h q0, viewMessages _ (Eval.toTr Interleaved.monomialEncoder
        Single.Queried.P
        (Single.enc tr Single.Queried.P tr.layers (Single.Queried.words h q0))))).isSome := by
  intro tr
  have hb : Batch h gen tr [Single.Queried.root0 h q0] [0, 0] [[v]] :=
    (Single.Queried.batch_iff' h gen q0 lam v rho _).mpr rfl
  exact ⟨hb, ((whir_single_refinement h gen tr Single.Queried.P (Single.Queried.words h q0)
    (Single.Queried.word0 h q0) _ [0, 0] [v] (Single.Queried.shaped h gen q0 lam v rho _) rfl
    (Single.Queried.binding h q0 lam v rho _)).mp hb).2⟩

example {K : Type} [Field K] [Fintype K] [DecidableEq K] (h : Hashing K) (gen : ℕ → Jagged.Base)
    (q0 : Jagged.Base) (lam v rho : K) :
    let tr := Single.Queried.tr h q0 lam v rho (h.cast q0 + rho * h.cast q0 + 1)
    ¬ ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder
        Single.Queried.P))).verifyWith (Single.inputClaim (1 + (1 + 0)) tr.lambda [0, 0] [v])
      (toView _ (Eval.toTr Interleaved.monomialEncoder Single.Queried.P
        (Single.enc tr Single.Queried.P tr.layers (Single.Queried.words h q0))))
      (Single.Queried.word0 h q0, viewMessages _ (Eval.toTr Interleaved.monomialEncoder
        Single.Queried.P
        (Single.enc tr Single.Queried.P tr.layers (Single.Queried.words h q0))))).isSome := by
  intro tr hacc
  have hb := (whir_single_refinement h gen tr Single.Queried.P (Single.Queried.words h q0)
    (Single.Queried.word0 h q0) _ [0, 0] [v] (Single.Queried.shaped h gen q0 lam v rho _) rfl
    (Single.Queried.binding h q0 lam v rho _)).mpr
    ⟨Single.Queried.side h q0 lam v rho _, hacc⟩
  have h2 := (Single.Queried.batch_iff' h gen q0 lam v rho _).mp hb
  simp at h2

/-! Cases of the refinement on the instance `Single.Deep`: two variables; one level with one
    fold, one out-of-domain sample at `[z]` and one query on the domain `{1, -1}`, opened at the
    index `[true]` through a Merkle path of one sibling; one final fold and one final query.
    With the honest last message ArkLib's verifier accepts; with the honest value plus one every
    sum check and authentication still passes and ArkLib's verifier rejects. -/
example {K : Type} [Field K] [Fintype K] [DecidableEq K] (h : Hashing K) (h2 : (1 : K) ≠ -1)
    (q0 : Jagged.Base) (lam v rho z : K) :
    let tr := Single.Deep.tr h q0 lam v rho z (Single.Deep.a2h h q0 rho z)
    Batch h Single.Deep.gen tr [Single.Deep.root0 h q0] [0, 0] [[v]] ∧
    ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder
        (Single.Deep.P h2)))).verifyWith (Single.inputClaim (1 + (1 + 0)) tr.lambda [0, 0] [v])
      (toView _ (Eval.toTr Interleaved.monomialEncoder (Single.Deep.P h2)
        (Single.enc tr (Single.Deep.P h2) tr.layers (Single.Deep.words h h2 q0))))
      (Single.Deep.word0 h q0, viewMessages _ (Eval.toTr Interleaved.monomialEncoder
        (Single.Deep.P h2)
        (Single.enc tr (Single.Deep.P h2) tr.layers (Single.Deep.words h h2 q0))))).isSome := by
  intro tr
  have hb : Batch h Single.Deep.gen tr [Single.Deep.root0 h q0] [0, 0] [[v]] :=
    (Single.Deep.batch_iff' h q0 lam v rho z _).mpr rfl
  exact ⟨hb, ((whir_single_refinement h Single.Deep.gen tr (Single.Deep.P h2)
    (Single.Deep.words h h2 q0) (Single.Deep.word0 h q0) _ [0, 0] [v]
    (Single.Deep.shaped h h2 q0 lam v rho z _) rfl
    (Single.Deep.binding h h2 q0 lam v rho z _)).mp hb).2⟩

example {K : Type} [Field K] [Fintype K] [DecidableEq K] (h : Hashing K) (h2 : (1 : K) ≠ -1)
    (q0 : Jagged.Base) (lam v rho z : K) :
    let tr := Single.Deep.tr h q0 lam v rho z (Single.Deep.a2h h q0 rho z + 1)
    ¬ ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder
        (Single.Deep.P h2)))).verifyWith (Single.inputClaim (1 + (1 + 0)) tr.lambda [0, 0] [v])
      (toView _ (Eval.toTr Interleaved.monomialEncoder (Single.Deep.P h2)
        (Single.enc tr (Single.Deep.P h2) tr.layers (Single.Deep.words h h2 q0))))
      (Single.Deep.word0 h q0, viewMessages _ (Eval.toTr Interleaved.monomialEncoder
        (Single.Deep.P h2)
        (Single.enc tr (Single.Deep.P h2) tr.layers (Single.Deep.words h h2 q0))))).isSome := by
  intro tr hacc
  have hb := (whir_single_refinement h Single.Deep.gen tr (Single.Deep.P h2)
    (Single.Deep.words h h2 q0) (Single.Deep.word0 h q0) _ [0, 0] [v]
    (Single.Deep.shaped h h2 q0 lam v rho z _) rfl
    (Single.Deep.binding h h2 q0 lam v rho z _)).mpr
    ⟨Single.Deep.side h h2 q0 lam v rho z _, hacc⟩
  have h3 := (Single.Deep.batch_iff' h q0 lam v rho z _).mp hb
  simp at h3

/-- **Merkle binding, or a collision.** Suppose the words of the run are committed under the
    roots of their sources at the sampled indices (`Single.Committed`: each sampled column has
    an authenticated opening; for the first source, rows of width `2 ^ k` whose combination by
    `lambda` is the column), the limb encoding is injective of fixed length, and the parameters
    have at least one level. Then `Single.Binding` holds for these words, or the leaf hash or
    the compression function has a collision. The proof applies `Formal.model_merkle_extract`
    to each authenticated opening. `Committed` is assumed: the extraction of the words from the
    prover's hash queries and the probability of a collision are not part of this statement. -/
public theorem whir_binding_or_collision {K : Type} [Field K] (h : Hashing K)
    (hl : Single.LimbsInj h) (tr : Schedule K) {k c n : ℕ} (P : Interleaved.IParams K k c n)
    (ls : List (Whir.Layer K)) (w : Single.Words P) (root : Digest Jagged.Base) (count : ℕ)
    (o : Fin (2 ^ n) → Fin (2 ^ k) → K)
    (hc : Single.Committed h tr P ls w (.initial [root] [count]) o) (hP : Single.HasLevel P) :
    Single.Binding h tr P ls w (.initial [root] [count]) o ∨ Single.Collision h :=
  Single.binding_or_collision h hl tr P ls w _ o hc (fun _ _ _ => hP)

/-- **Ziren's opening equations against the sound verifier (interactive model).** For a loaded
    schedule over `KoalaBear.Ext5` under the hypotheses of `whir_interleaved_rbr`, let `V` be
    ArkLib's WHIR oracle verifier with the parameters of the schedule's shape on Ziren's
    domains and the monomial encoding. Then:

    * `V` is round-by-round knowledge sound with ArkLib's per-stage errors, for the relation
      "the input word is within the certified distance of a codeword whose message meets the
      input claim" (`whirInRel`); and
    * every transcript on which Ziren's equations `Batch` hold, for words bound to the openings
      (`Single.Binding`), encodes to a transcript that this same `V` accepts on the input claim
      "the equality weight of `point` has value `powers lambda 0 b`".

    The first part is a statement about `V` in ArkLib's interactive game, where each challenge
    is uniform and independent of the earlier moves. The second part is deterministic. Together
    they bound Ziren's false acceptance only for transcripts whose challenges are drawn as in
    that game. No statement is made here about transcripts whose challenges come from Ziren's
    sponge, nor about the Fiat–Shamir claims, which concern ArkLib's plain verifier with
    grinding in ArkLib's cached random-oracle model. -/
public theorem whir_batch_interactive (h : Hashing KoalaBear.Ext5) {cfg : Config} {n : Nat}
    {p : ProofData KoalaBear.Ext5} {tr : Schedule KoalaBear.Ext5} {w : Parameters}
    (hl : Loaded cfg n p tr w) (cert : Word → ℕ × ℕ)
    (hs : (shape tr tr.layers tr.firstRate).Folded 24)
    (ho : (shape tr tr.layers tr.firstRate).Sampled)
    (ok : Certified cert (shape tr tr.layers tr.firstRate)) :
    let P := GenOrder.zirenP h.cast _ hs
    let cs := toICert (GenOrder.zirenDomain h.cast) cert _ hs
    (oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder P))).rbrKnowledgeSoundness
      (whirInRel (Interleaved.icode Interleaved.monomialEncoder P.domain _) _ cs.thr)
      (whirOutRel (Interleaved.whirSpec' Interleaved.monomialEncoder P).close.terminalMode)
      (whirRbrError (Interleaved.whirSpec' Interleaved.monomialEncoder P)
        (Interleaved.whirBounds Interleaved.monomialEncoder P cs) (Interleaved.whirErrors P cs)) ∧
    ∀ (ws : Single.Words P) (o : Fin (2 ^ _) → Fin (2 ^ _) → KoalaBear.Ext5)
      (root : Digest Jagged.Base) (point b : List KoalaBear.Ext5), point.length = n →
      Single.Binding h tr P tr.layers ws (.initial [root] [b.length]) o →
      Batch h GenOrder.gen tr [root] point [b] →
      ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder P))).verifyWith
        (Single.inputClaim _ tr.lambda point b)
        (toView _ (Eval.toTr Interleaved.monomialEncoder P (Single.enc tr P tr.layers ws)))
        (o, viewMessages _
          (Eval.toTr Interleaved.monomialEncoder P (Single.enc tr P tr.layers ws)))).isSome :=
  ⟨whir_interleaved_rbr h.cast hl cert hs ho ok, fun ws o root point b hp hb hB =>
    ((whir_single_refinement_loaded h hl hs ws o root point b hp hb).mp hB).2⟩

/-- **Refinement for several commitments.** With several roots, each with a batch of claimed
    values, Ziren's opening equations hold exactly when the numbers of roots and batches agree,
    Ziren's extra checks hold (`Single.Side`), and ArkLib's WHIR oracle verifier accepts the
    encoded transcript on the claim "the equality weight of `point` has value
    `powers lambda 0 batches.flatten`". The first word `o` is the word that the first source
    binds to: the combination by powers of `lambda` of all opened rows
    (`whir_binds_of_stripes`). The hypotheses are those of `whir_single_refinement`. -/
public theorem whir_multi_refinement {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h : Hashing K) (gen : ℕ → Jagged.Base) (tr : Schedule K) {k c n : ℕ}
    (P : Interleaved.IParams K k c n) (w : Single.Words P) (o : Fin (2 ^ n) → Fin (2 ^ k) → K)
    (roots : List (Digest Jagged.Base)) (point : List K) (batches : List (List K))
    (hs : Single.Shaped h gen tr P tr.layers tr.firstRate) (hp : point.length = k + c)
    (hb : Single.Binding h tr P tr.layers w (.initial roots (batches.map List.length)) o) :
    Batch h gen tr roots point batches ↔
      roots.length = batches.length ∧
      Single.Side h tr P tr.layers w (.initial roots (batches.map List.length)) o
        (powers tr.lambda 0 batches.flatten) ∧
      ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder P))).verifyWith
        (Single.inputClaim (k + c) tr.lambda point batches.flatten)
        (toView _ (Eval.toTr Interleaved.monomialEncoder P (Single.enc tr P tr.layers w)))
        (o, viewMessages _
          (Eval.toTr Interleaved.monomialEncoder P (Single.enc tr P tr.layers w)))).isSome :=
  Single.batch_iff_multi h gen tr P w o roots point batches hs hp hb

/-- **Binding of the first source from the stripes.** If every authenticated query of the first
    source opens, at its position, the rows of the stripe words `U`, then the first source binds
    to the combination of the stripes by powers of `lambda`, row by row (`Soundness.combineRows`).
    This is the combined word of the batch-opening bounds (`interleaved_lambda_count`,
    `batch_false_accept`). -/
public theorem whir_binds_of_stripes {K : Type} [Field K] (h : Hashing K) (x : K)
    (roots : List (Digest Jagged.Base)) (counts : List ℕ) (last : Bool) {l k n : ℕ}
    (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → K) (raw : Openings K)
    (hU : ∀ qs, Packed (.initial roots counts) raw qs →
      (∀ q ∈ qs, Valid h (.initial roots counts) last (2 ^ k) q) → ∀ q ∈ qs,
      (q.leaves.flatMap Leaf.rows).map (List.map h.cast) =
        List.ofFn fun j => List.ofFn fun r => U j (Single.posOf n q.bits) r) :
    Single.Binds h x (.initial roots counts) last k n (Composition.Ziren.Soundness.combineRows U x) raw :=
  Single.binds_of_stripes h x _ last U raw ⟨roots, counts, rfl⟩ hU

/-! The combination of two stripes is `U 0 + λ·U 1`, entry by entry. -/
example (x : ℚ) (U : Fin 2 → Fin 1 → Fin 1 → ℚ) (y : Fin 1) (r : Fin 1) :
    Composition.Ziren.Soundness.combineRows U x y r = U 0 y r + x * U 1 y r := by
  simp [Composition.Ziren.Soundness.combineRows, Fin.sum_univ_two]

/-- **The plain verifier with grinding decides as the oracle verifier plus the proof-of-work
    tests.** ArkLib's plain WHIR verifier with grinding accepts a transcript exactly when every
    proof-of-work word passes the test of its node and the oracle verifier accepts the
    transcript without nonces and words, its oracle queries answered by the words in the
    transcript. From ArkLib's `Verifier.withGrinding_verify` and
    `OracleVerifier.toPlain_verify`. -/
public theorem whir_plain_grind_accepts_iff {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {k c n : ℕ} (En : Interleaved.Encoder K) (P : Interleaved.IParams K k c n)
    (g : ChallengeNode plainRoles (whirSpec (Interleaved.whirSpec' En P)).toPlain →
      GrindingCheck)
    (Nonce : ChallengeNode plainRoles (whirSpec (Interleaved.whirSpec' En P)).toPlain → Type)
    (tr : Transcript ((whirSpec (Interleaved.whirSpec' En P)).toPlain.withGrinding g Nonce))
    (cl : LinearClaim K (k + c)) (o : Fin (2 ^ n) → Fin (2 ^ k) → K) :
    (∃ out, (((oracleVerifier (whir (Interleaved.whirSpec' En P))).toPlain.withGrinding g
        Nonce).verify (cl, o) tr).run = pure (some out)) ↔
      Transcript.GrindPasses tr ∧
      ((oracleVerifier (whir (Interleaved.whirSpec' En P))).verifyWith cl
        (toView _ ((whirSpec (Interleaved.whirSpec' En P)).ofPlainTranscript
          (Transcript.dropGrinding tr)))
        (o, viewMessages _ ((whirSpec (Interleaved.whirSpec' En P)).ofPlainTranscript
          (Transcript.dropGrinding tr)))).isSome :=
  Single.plain_grind_accepts_iff En P g Nonce tr cl o

/-- **A Ziren-accepted opening is a proof that ArkLib's Fiat–Shamir verifier with grinding
    accepts.** Hypotheses: the shape and binding hypotheses of `whir_single_refinement`; a
    transcript `tr` of ArkLib's plain protocol with grinding which, without its nonces and
    proof-of-work words, is the encoding of Ziren's schedule and words (`henc`); every
    proof-of-work word of `tr` passes (`hpow`); `Batch` holds (`hB`); and the cache of ArkLib's
    random oracle holds every challenge of `tr`, a proof-of-work word with a challenge of the
    protocol, at the key (statement, challenge node), where the statement is the input claim
    with the first word and the node is the list of prover messages before the challenge
    (`hit`). Conclusion: the Fiat–Shamir transform of the plain verifier with grinding, run in
    the cached random-oracle world from that cache, accepts the proof whose messages are the
    prover messages of `tr`, and leaves the state unchanged. Such a `tr` exists for every
    encoding (`whir_grinded_exists`). -/
public theorem whir_batch_fiatShamir {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h : Hashing K) (gen : ℕ → Jagged.Base) (sch : Schedule K) {k c n : ℕ}
    (P : Interleaved.IParams K k c n) (w : Single.Words P) (o : Fin (2 ^ n) → Fin (2 ^ k) → K)
    (root : Digest Jagged.Base) (point b : List K)
    (hs : Single.Shaped h gen sch P sch.layers sch.firstRate) (hp : point.length = k + c)
    (hb : Single.Binding h sch P sch.layers w (.initial [root] [b.length]) o)
    (g : ChallengeNode plainRoles
      (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain → GrindingCheck)
    (Nonce : ChallengeNode plainRoles
      (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain → Type)
    [DecidableEq (LinearClaim K (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → K))]
    [DecidableEq (ChallengeNode plainRoles
      ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
        Nonce))]
    [∀ q, SampleableType (challengeSpec plainRoles
      ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
        Nonce) q)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1}))
    (tr : Transcript ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder
      P)).toPlain.withGrinding g Nonce))
    (henc : (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).ofPlainTranscript
      (Transcript.dropGrinding tr) =
        Eval.toTr Interleaved.monomialEncoder P (Single.enc sch P sch.layers w))
    (hpow : Transcript.GrindPasses tr)
    (hB : Batch h gen sch [root] point [b])
    (s : world.State) (cache : (keyedChallengeSpec _ _).QueryCache)
    (hit : ∀ e ∈ tr.challengeEntries,
      cache ((Single.inputClaim (k + c) sch.lambda point b, o), e.1) = some e.2)
    (proof : Transcript (ProtocolSpec.narg (FreeM.Path
      ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
        Nonce))))
    (hproof : ProtocolSpec.narg.pathEquiv proof.path = tr.path) :
    ∃ out, (simulateQ (world.prod (.cached _)).withImports.impl
      (liftComp ((((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder
        P))).toPlain.withGrinding g Nonce).fiatShamir.verify
          (Single.inputClaim (k + c) sch.lambda point b, o) proof).run)
        (unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) + keyedChallengeSpec _ _)))).run (s, cache) =
      pure (some out, (s, cache)) :=
  Single.batch_fiatShamir h gen sch P w o root point b hs hp hb g Nonce world tr henc hpow hB s
    cache hit proof hproof

/-- **A transcript with grinding exists above every oracle transcript**, for any nonces and any
    proof-of-work words that pass: its words pass and, without nonces and words, it is the
    oracle transcript. -/
public theorem whir_grinded_exists (p : OracleProtocolSpec)
    (g : ChallengeNode plainRoles p.toPlain → GrindingCheck)
    (Nonce : ChallengeNode plainRoles p.toPlain → Type) (nonce : ∀ c, Nonce c)
    (word : ∀ c, (g c).Word) (hword : ∀ c, (g c).pass (word c) = true)
    (T : OracleTranscript p) :
    ∃ tr : Transcript (p.toPlain.withGrinding g Nonce),
      p.ofPlainTranscript (Transcript.dropGrinding tr) = T ∧ Transcript.GrindPasses tr :=
  Single.exists_grinded p g Nonce nonce word hword T

/-- **Ziren's opening equations against the Fiat–Shamir verifier with grinding.** Write `W` for
    the WHIR specification `whirSpec' monomialEncoder P` and `V` for the Fiat–Shamir transform
    of ArkLib's plain verifier of `W` with the proof-of-work checks `g`.

    Hypotheses of the first part, those of `whir_fiatShamir_grinding`: bounds `B` and errors
    `es` with `WhirSecurity W B es`; a world; a decoder; a counting predicate that counts every
    challenge query; and `e` with every node error times its pass probability at most `e`.

    Hypotheses of the second part: the shape hypothesis `Single.Shaped`; the words committed
    under the roots (`Single.Committed`), an injective limb encoding of fixed length and at
    least one level, in place of Merkle binding; a transcript `tr` with grinding that encodes
    the schedule and the words; its proof-of-work words pass; `Batch` holds; and the cache of
    the random oracle holds every challenge of `tr` at its key.

    Conclusions: (1) `V` is knowledge sound in ArkLib's cached random-oracle model with error
    `(Q + whirChallenges W) · e` against provers with `Q` counted queries. (2) `V` accepts the
    proof made of the prover messages of `tr`, or the hash or the compression function has a
    collision.

    The two parts are about the same `V`. `ziren_verifier_sound` states one inequality for a
    verifier whose decision is Ziren's, run inside ArkLib's experiment. The identification of
    that experiment's oracle with Ziren's sponge is the hypothesis `hit` here and the open item
    of Section 14.14. -/
public theorem whir_batch_fiatShamir_sound {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [SampleableType K] {k c n A : ℕ} (P : Interleaved.IParams K k c n)
    [HasUniformChallenges (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P))]
    [∀ q, SampleableType (challengeSpec plainRoles
      (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain q)]
    (B : WhirBounds (Interleaved.whirSpec' Interleaved.monomialEncoder P) A) (es : WhirErrors)
    (hsec : WhirSecurity (Interleaved.whirSpec' Interleaved.monomialEncoder P) B es)
    (g : ChallengeNode plainRoles
      (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain → GrindingCheck)
    (Nonce : ChallengeNode plainRoles
      (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain → Type)
    [DecidableEq (ExtractInput K ⟨Fin (2 ^ n)⟩ k c)]
    [DecidableEq (ChallengeNode plainRoles
      ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
        Nonce))]
    [∀ q, SampleableType (challengeSpec plainRoles
      ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
        Nonce) q)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path
      ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
        Nonce))) → Type}
    (Dec : ExtractInput K ⟨Fin (2 ^ n)⟩ k c → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (FreeM.Path
        ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
          Nonce)))
      (roles := plainRoles) (ProverOut := ProverOut)
      (ExtractOutput (Interleaved.whirSpec' Interleaved.monomialEncoder P)) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput K ⟨Fin (2 ^ n)⟩ k c ×
      ChallengeNode plainRoles
        ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
          Nonce))) → Prop)
    [DecidablePred counts] (hcounts : ∀ key, counts (.inr (.inr key))) (e : ENNReal)
    (hε : ∀ c', whirRbrError (Interleaved.whirSpec' Interleaved.monomialEncoder P) B es c'.erase *
      Pr{let w ← $ᵗ (g c').Word}[(g c').pass w = true] ≤ e) :
    NARG.Verifier.knowledgeSoundness
      ((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder
        P))).toPlain.withGrinding g Nonce).fiatShamir
      (world.prod (.cached _)) counts
      (whirInRel (Interleaved.icode Interleaved.monomialEncoder P.domain c) k A)
      (whirOutRel (Interleaved.whirSpec' Interleaved.monomialEncoder P).close.terminalMode) Dec
      (fun q => (q + whirChallenges (Interleaved.whirSpec' Interleaved.monomialEncoder P) : ℕ) *
        e) ∧
    ∀ (h : Hashing K) (gen : ℕ → Jagged.Base) (sch : Schedule K) (w : Single.Words P)
      (o : Fin (2 ^ n) → Fin (2 ^ k) → K) (root : Digest Jagged.Base) (point b : List K)
      (_hs : Single.Shaped h gen sch P sch.layers sch.firstRate) (_hp : point.length = k + c)
      (_hc : Single.Committed h sch P sch.layers w (.initial [root] [b.length]) o)
      (_hl : Single.LimbsInj h) (_hP : Single.HasLevel P)
      (tr : Transcript ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder
        P)).toPlain.withGrinding g Nonce))
      (_henc : (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder
        P)).ofPlainTranscript (Transcript.dropGrinding tr) =
          Eval.toTr Interleaved.monomialEncoder P (Single.enc sch P sch.layers w))
      (_hpow : Transcript.GrindPasses tr) (_hB : Batch h gen sch [root] point [b])
      (s : world.State) (cache : (keyedChallengeSpec _ _).QueryCache)
      (_hit : ∀ e' ∈ tr.challengeEntries,
        cache ((Single.inputClaim (k + c) sch.lambda point b, o), e'.1) = some e'.2)
      (proof : Transcript (ProtocolSpec.narg (FreeM.Path
        ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
          Nonce))))
      (_hproof : ProtocolSpec.narg.pathEquiv proof.path = tr.path),
      (∃ out, (simulateQ (world.prod (.cached _)).withImports.impl
        (liftComp ((((oracleVerifier (whir (Interleaved.whirSpec' Interleaved.monomialEncoder
          P))).toPlain.withGrinding g Nonce).fiatShamir.verify
            (Single.inputClaim (k + c) sch.lambda point b, o) proof).run)
          (unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) + keyedChallengeSpec _ _)))).run
            (s, cache) = pure (some out, (s, cache))) ∨ Single.Collision h := by
  refine ⟨whir_fiatShamir_grinding _ B es hsec g Nonce world Dec counts hcounts e hε, ?_⟩
  intro h gen sch w o root point b hs hp hc hl hP tr henc hpow hB s cache hit proof hproof
  rcases whir_binding_or_collision h hl sch P sch.layers w root b.length o hc hP with hb | hcol
  · exact Or.inl (whir_batch_fiatShamir h gen sch P w o root point b hs hp hb g Nonce world tr
      henc hpow hB s cache hit proof hproof)
  · exact Or.inr hcol
/-- **The lambda step for interleaved words.** Stripes are interleaved words with Reed–Solomon
    rows, combined with powers of `λ` row by row. Let the encoder be linear and injective with
    codewords exactly the stacks of Reed–Solomon rows, and the threshold `A` within unique
    decoding (`n + deg ≤ 2 A`). If no messages have the claimed values and codewords agreeing with
    all stripes on `A` common positions, then at most `l + n·l` values of `λ` admit a message with
    the combined claim value whose codeword agrees with the combined word on `A` positions. -/
public theorem interleaved_lambda_count {F R M : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype R] [AddCommGroup M] [Module F M] {n : ℕ} [NeZero n] {l deg A : ℕ} (hdeg : 0 < deg)
    {domain : Fin n ↪ F} (hdn : deg ≤ n) (hA : n + deg ≤ 2 * A) (hAn : A ≤ n)
    (enc : M →ₗ[F] (Fin n → R → F)) (hinj : Function.Injective enc)
    (hrow : ∀ m r, (fun y => enc m y r) ∈ ReedSolomon.code domain deg)
    (hsurj : ∀ c : R → Fin n → F, (∀ r, c r ∈ ReedSolomon.code domain deg) →
      ∃ m, ∀ y r, enc m y r = c r y)
    (val : M →ₗ[F] F) (cs : Fin (l + 1) → F) (U : Fin (l + 1) → Fin n → R → F)
    (hbad : ¬ Composition.Ziren.Soundness.BatchRel enc val A cs U) (S : Finset F)
    (hS : ∀ x ∈ S, Composition.Ziren.Soundness.OneRel enc val A
      (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (Composition.Ziren.Soundness.combineRows U x)) :
    S.card ≤ l + n * l :=
  Composition.Ziren.Soundness.interleaved_lambda_count hdeg hdn hA hAn enc hinj hrow hsurj val cs
    U hbad S hS

/-- **False acceptance from knowledge soundness.** If a non-interactive verifier is knowledge
    sound with error `err` (ArkLib's `NARG.Verifier.knowledgeSoundness`), then for every prover
    within the query budget `Q`, the probability that the statement it chooses has no witness
    and the verifier accepts with a valid output is at most `err Q`. -/
public theorem narg_false_accept {ι StmtIn ProofType StmtOut WitIn DecodedWit : Type}
    {ambient : OracleSpec ι} {ProverOut : Transcript (ProtocolSpec.narg ProofType) → Type}
    (V : NARG.Verifier ambient StmtIn ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (inRel : Set (StmtIn × WitIn)) (outRel : Set (StmtOut × DecodedWit))
    (Dec : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit) (err : ℕ → ENNReal)
    (h : NARG.Verifier.knowledgeSoundness V world counts inRel outRel Dec err) (Q : ℕ)
    (adv : NARG.BoundedProver ambient StmtIn ProofType ProverOut counts Q) :
    (V.adaptiveModelOn world (fun a : NARG.BoundedProver ambient StmtIn ProofType ProverOut
        counts Q => a.val)).outcome adv
      {z | (¬ ∃ wit, (z.1, wit) ∈ inRel) ∧ ((Dec z.1).judgement).valid outRel z.2} ≤ err Q :=
  BatchSound.narg_false_accept V world counts inRel outRel Dec err h Q adv

/-- **The batch-opening bound from knowledge soundness** (`ENNReal` form). Let a non-interactive
    verifier for WHIR statements be knowledge sound for `whirInRel` of a product encoding with
    threshold `A` within unique decoding (`2^n + 2^c ≤ 2 A`) and error `err`. Fix the weight `w`,
    the claims `cs` and the stripes `U`, and suppose the batch relation fails. With `λ` uniform
    and a prover `adv λ` within the query budget `Q` for each `λ`, the probability that `adv λ`
    chooses the `λ`-combined statement and the verifier accepts it with a valid output is at most
    `(l + 2^n·l)/|F| + err Q`. -/
public theorem batch_false_accept {F : Type} [Field F] [Fintype F] [DecidableEq F] {k c n : ℕ}
    {ι ProofType StmtOut DecodedWit : Type} {ambient : OracleSpec ι}
    {ProverOut : Transcript (ProtocolSpec.narg ProofType) → Type}
    (E : ProductEncoding F c (Fin (2 ^ n))) (hcn : c ≤ n) (A : ℕ)
    (hA : 2 ^ n + 2 ^ c ≤ 2 * A) (hAn : A ≤ 2 ^ n)
    (V : NARG.Verifier ambient (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F))
      ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (outRel : Set (StmtOut × DecodedWit))
    (Dec : LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F) →
      Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) StmtOut DecodedWit)
    (err : ℕ → ENNReal)
    (hks : NARG.Verifier.knowledgeSoundness V world counts (whirInRel E.toEvaluableCode k A)
      outRel Dec err)
    {l : ℕ} (w : EvaluableWeight F (k + c)) (cs : Fin (l + 1) → F)
    (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → F)
    (hbad : ¬ Composition.Ziren.Soundness.BatchRel (BatchSound.encL E.toEvaluableCode k)
      (BatchSound.valL w) A cs U) (Q : ℕ)
    (adv : F → NARG.BoundedProver ambient
      (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F)) ProofType ProverOut counts Q) :
    (∑ x : F, (V.adaptiveModelOn world (fun a : NARG.BoundedProver ambient
          (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F)) ProofType ProverOut
          counts Q => a.val)).outcome (adv x)
        {z | z.1 = (⟨w, ∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j⟩,
            Composition.Ziren.Soundness.combineRows U x) ∧
          ((Dec z.1).judgement).valid outRel z.2}) / Fintype.card F ≤
      ((l + 2 ^ n * l : ℕ) : ENNReal) / Fintype.card F + err Q :=
  BatchSound.batch_false_accept E hcn A hA hAn V world counts outRel Dec err hks w cs U hbad Q adv

/-- **The batch opening of the core schedule.** Word 0 has `2^3` rows of `2^18` message entries
    on `2^19` positions with agreement threshold `393216`. For ArkLib's Fiat–Shamir WHIR verifier
    with Ziren's grinding bits: if no messages have the claimed values and interleaved codewords
    agreeing with all committed stripes on `393216` common positions, then with `λ` uniform and
    provers of query budget `Q`, the `λ`-combined statement is accepted with probability at most
    `(l + 2^19·l)/|F| + (Q + 37)·2^-128`. No premise is a soundness claim. -/
public theorem core_batch_sound (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    (BatchSound.rows0 φ Grind.Core.S Grind.Core.hF = 3 ∧
      BatchSound.code0 φ Grind.Core.S Grind.Core.hF = 18 ∧
      BatchSound.dom0 φ Grind.Core.S Grind.Core.hF = 19 ∧
      BatchSound.thr0 φ Grind.Core.cert Grind.Core.S Grind.Core.hF = 393216) ∧
    BatchSound.Sound En φ Generated.core Grind.Core.cert Grind.Core.S Grind.Core.hF 37 :=
  ⟨BatchSound.core_word0 φ, BatchSound.core En φ⟩

/-- **The batch opening of the shrink schedule**: `2^3` rows of `2^18` message entries on `2^20`
    positions, threshold `655360`, bound `(l + 2^20·l)/|F| + (Q + 37)·2^-128`. -/
public theorem shrink_batch_sound (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    (BatchSound.rows0 φ Grind.Shrink.S Grind.Shrink.hF = 3 ∧
      BatchSound.code0 φ Grind.Shrink.S Grind.Shrink.hF = 18 ∧
      BatchSound.dom0 φ Grind.Shrink.S Grind.Shrink.hF = 20 ∧
      BatchSound.thr0 φ Grind.Shrink.cert Grind.Shrink.S Grind.Shrink.hF = 655360) ∧
    BatchSound.Sound En φ Generated.shrink Grind.Shrink.cert Grind.Shrink.S Grind.Shrink.hF 37 :=
  ⟨BatchSound.shrink_word0 φ, BatchSound.shrink En φ⟩

/-! Cases of the batch relation. The zero messages satisfy it for zero claims at threshold 0, so
    the premise `¬ BatchRel` of the bounds can fail. A zero claim functional cannot reach the
    claim 1, so the premise can hold. Two stripes combine as `U 0 + λ·U 1` in every row. -/
example (enc : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 4 → Fin 2 → ℚ)) (val : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)
    (U : Fin 2 → Fin 4 → Fin 2 → ℚ) :
    Composition.Ziren.Soundness.BatchRel enc val 0 (fun _ => 0) U :=
  ⟨fun _ => 0, fun _ => by simp, Nat.zero_le _⟩
example (enc : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 4 → Fin 2 → ℚ)) (U : Fin 2 → Fin 4 → Fin 2 → ℚ) :
    ¬ Composition.Ziren.Soundness.BatchRel enc 0 3 (fun _ => 1) U := by
  rintro ⟨ms, h, -⟩
  simpa using h 0
example (U : Fin 2 → Fin 4 → Fin 2 → ℚ) (x : ℚ) (y : Fin 4) (r : Fin 2) :
    Composition.Ziren.Soundness.combineRows U x y r = U 0 y r + x * U 1 y r := by
  simp [Composition.Ziren.Soundness.combineRows, Fin.sum_univ_two]

/-- **Ziren's virtual leaf is the row-by-row combination.** At a position `y` of the first oracle,
    Ziren opens one leaf row per stripe, each with `width` entries, and `Whir.virtual` combines
    them with powers of `λ` entry by entry. With stripe `j` read as the interleaved word `U j`,
    the virtual leaf lists `combineRows U λ y`, the combined word of
    `interleaved_lambda_count`. -/
public theorem virtual_combine_rows {F : Type} [Field F] {l n width : ℕ}
    (U : Fin (l + 1) → Fin n → Fin width → F) (x : F) (y : Fin n) :
    Spec.Ziren.Whir.virtual x width (List.ofFn fun j => List.ofFn fun r => U j y r) =
      List.ofFn fun r => Composition.Ziren.Soundness.combineRows U x y r :=
  Composition.Ziren.Soundness.virtual_eq_combineRows U x y

/-- **Rows of the combined word are curves.** Row `r` of `combineRows U λ` is ArkLib's polynomial
    curve through the rows `r` of the stripes, the word of `lambda_far_count`. -/
public theorem combine_rows_curve {F R : Type} [Field F] {l n : ℕ}
    (U : Fin (l + 1) → Fin n → R → F) (x : F) (y : Fin n) (r : R) :
    Composition.Ziren.Soundness.combineRows U x y r =
      Curve.polynomialCurveEval (F := F) (A := F) (fun j y => U j y r) x y :=
  Composition.Ziren.Soundness.combineRows_eq_curve U x y r

/-! A virtual leaf of two stripes with two entries each: `[a₀ + λ b₀, a₁ + λ b₁]`. Swapping the
    entries of one stripe changes it, so the combination is entry by entry. -/
example (x a₀ a₁ b₀ b₁ : ℚ) :
    Spec.Ziren.Whir.virtual x 2 [[a₀, a₁], [b₀, b₁]] = [a₀ + x * b₀, a₁ + x * b₁] := by
  simp [Spec.Ziren.Whir.virtual, powers, List.range_succ, mul_comm]
example : Spec.Ziren.Whir.virtual (2 : ℚ) 2 [[1, 0], [0, 1]] ≠
    Spec.Ziren.Whir.virtual (2 : ℚ) 2 [[1, 0], [1, 0]] := by
  simp [Spec.Ziren.Whir.virtual, powers, List.range_succ]

/-- **Transcript layout.** Ziren's extracted challenger order `events`, with values erased, is the
    concatenation of the expansions `Layout.expand` of the nodes `Layout.nodes`, which are listed
    in ArkLib's stage order: per level the folding rounds (pre-challenge, message, challenge), the
    commitment, all out-of-domain points and then their answers, the positions and the seed;
    then the closing rounds, the final message and the final positions. The claims and `λ` come
    first. -/
public theorem whir_layout (bs : List (List E)) (tr : Schedule E) (w : Parameters) :
    (events bs tr w).map Layout.tok = (Layout.nodes bs tr w).flatMap Layout.expand :=
  Layout.events_tok bs tr w

/-- **Grinding bits of a loaded schedule.** The `λ` node has `batchPow` bits and is the second
    node after the claims, the final positions have `finalPow` bits, and the folding and query
    inputs have the bits of the slots of the configuration's widths. -/
public theorem whir_layout_bits {cfg : Config} {n : ℕ} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) (bs : List (List E)) :
    (Layout.nodes bs tr w).take 2 = [.claims bs.flatten.length, .batch cfg.batchPow] ∧
      w.closing.bits = cfg.finalPow ∧
      (flatWork w).map Work.bits = (slots tr cfg.widths).map Layout.slotBits :=
  ⟨Layout.loaded_batch_node h bs, (Layout.loaded_bits h).2⟩

/-- **The `λ` node with `batchPow`.** For core with at most `2^21 + 1` stripes and shrink with at
    most `2^20 + 1`, the fraction of exceptional `λ` of `core_batch_sound` and
    `shrink_batch_sound`, times the pass probability of the `batchPow`-bit check, is at most
    `2^-128`. -/
public theorem batch_pow_node :
    (∀ l ≤ 2 ^ 21, NodeBound.Good (Layout.lambdaError 19 l) Generated.core.batchPow) ∧
    (∀ l ≤ 2 ^ 20, NodeBound.Good (Layout.lambdaError 20 l) Generated.shrink.batchPow) :=
  ⟨Layout.core_batch_good, Layout.shrink_batch_good⟩

/-! Cases of the layout. A folding round with 9 bits expands to three absorbed coefficients, the
    check and the challenge. Drawing two out-of-domain points before their answers is a different
    event order from Ziren's. Ungrinded challenge nodes carry 0 bits and messages carry none. -/
example : ([.foldPre, .foldMsg, .foldChal 9] : List Layout.Node).flatMap Layout.expand =
    [.msg, .msg, .msg, .pow 9, .chal] := by decide
example : ([.oodChal 1, .oodAns, .oodChal 1, .oodAns] : List Layout.Node).flatMap Layout.expand ≠
    ([.oodChal 1, .oodChal 1, .oodAns, .oodAns] : List Layout.Node).flatMap Layout.expand := by
  decide
example : Layout.challengeBits [.claims 3, .batch 14, .foldPre, .foldMsg, .foldChal 9, .commit,
    .oodChal 18, .oodAns, .positions 60 22, .seed] = [14, 0, 9, 0, 22, 0] := by decide

/-- **The `λ` node of an opening of the verified caller.** For a grouped opening (`Grouped o`:
    round `r` contributes `r.stripes` claims) whose rounds at stacking height `h` have total
    area at most `544 · 2^h` (core), `1024 · 2^h` (shrink) or `768 · 2^h` (compress), the `λ`
    node over the opening's claims meets the per-node target with the schedule's `batchPow`.
    The area bound is a hypothesis on natural numbers here; `checked_batch_nodes` derives
    `768 · 2^21` from the layout checks of the recursive verifier. -/
public theorem opening_batch_node (o : Spec.Ziren.Jagged.Opening E) (g : Spec.Ziren.Jagged.Grouped o)
    (h : ℕ) :
    ((o.rounds.map (Spec.Ziren.Jagged.Layout.area h)).sum ≤ 544 * 2 ^ h →
      NodeBound.Good (Layout.lambdaError 19 (o.stack.batches.flatten.length - 1))
        Generated.core.batchPow) ∧
    ((o.rounds.map (Spec.Ziren.Jagged.Layout.area h)).sum ≤ 1024 * 2 ^ h →
      NodeBound.Good (Layout.lambdaError 20 (o.stack.batches.flatten.length - 1))
        Generated.shrink.batchPow) ∧
    ((o.rounds.map (Spec.Ziren.Jagged.Layout.area h)).sum ≤ 768 * 2 ^ h →
      ∀ (En : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ},
        l + 1 = o.stack.batches.flatten.length →
        ∀ (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
          (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5),
          ¬ Composition.Ziren.Soundness.BatchRel (BatchSound.encL En.toEvaluableCode 2)
            (BatchSound.valL w) 3460189 cs U →
          ∀ S : Finset KoalaBear.Ext5, (∀ x ∈ S, Composition.Ziren.Soundness.OneRel
            (BatchSound.encL En.toEvaluableCode 2) (BatchSound.valL w) 3460189
            (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j)
            (Composition.Ziren.Soundness.combineRows U x)) →
          NodeBound.Good ((S.card : ENNReal) / Fintype.card KoalaBear.Ext5)
            Generated.compress.batchPow) :=
  ⟨Stripes.core_opening_good o g h, Stripes.shrink_opening_good o g h,
    fun area En _ hl w cs U hbad S hS =>
      StripeBound.compress_opening_good o g h area En hl w cs U hbad S hS⟩

/-- **The `λ` node at the stripe counts of the pinned verifier**, with no hypothesis: up to 544
    stripes for core (32 preprocessed and 512 main), up to 1024 for shrink, and up to 768 for
    compress (`3 · 2^29` committed cells at stacking height 21). -/
public theorem batch_node_counts :
    (∀ l < 544, NodeBound.Good (Layout.lambdaError 19 l) Generated.core.batchPow) ∧
    (∀ l < 1024, NodeBound.Good (Layout.lambdaError 20 l) Generated.shrink.batchPow) ∧
    (∀ (En : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))), ∀ l < 768,
      ∀ (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
        (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5),
        ¬ Composition.Ziren.Soundness.BatchRel (BatchSound.encL En.toEvaluableCode 2)
          (BatchSound.valL w) 3460189 cs U →
        ∀ S : Finset KoalaBear.Ext5, (∀ x ∈ S, Composition.Ziren.Soundness.OneRel
          (BatchSound.encL En.toEvaluableCode 2) (BatchSound.valL w) 3460189
          (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j)
          (Composition.Ziren.Soundness.combineRows U x)) →
        NodeBound.Good ((S.card : ENNReal) / Fintype.card KoalaBear.Ext5)
          Generated.compress.batchPow) :=
  ⟨Stripes.core_batch_node, Stripes.shrink_batch_node, StripeBound.compress_batch_node⟩

/-- **The committed area from the layout checks.** Under the layout checks of the recursive
    verifier (`Soundness.LayoutChecks`), with `3 · 2^29 + 2^ρ < p` for the row cube and a
    committed area below `p`, the committed area is below `3 · 2^29`: the last bit row is the
    sum of the heights, which is the committed area, and the start bound keeps every row below
    `3 · 2^29`. -/
public theorem checked_area {chip : Bool} {ρ N n : ℕ} {rounds : List Spec.Ziren.Jagged.Layout}
    {bs : List (List Spec.Ziren.Jagged.Base)}
    (c : Composition.Ziren.Soundness.LayoutChecks chip ρ N rounds bs)
    (dim : Spec.Ziren.Jagged.Dimensions n bs) (cube : 3 * 2 ^ 29 + 2 ^ ρ < KoalaBear.fieldSize)
    (areaP : (rounds.map (Spec.Ziren.Jagged.Layout.area N)).sum < KoalaBear.fieldSize) :
    (rounds.map (Spec.Ziren.Jagged.Layout.area N)).sum < 3 * 2 ^ 29 :=
  StripeBound.area_of_checks c dim cube areaP

/-- **The `λ` node of a checked opening, core, shrink and compress.** An opening that passes
    `ChecksOpening` at the stacking height 21 of the pinned Ziren, with bit rows of one width,
    `3 · 2^29 + 2^ρ < p` for the row cube and a committed area below `p`, has fewer than 768
    stripes, and its `λ` node meets the per-node target with the `batchPow` of each of the
    three schedules. -/
public theorem checked_batch_nodes {F : Type} [Field F] {n : ℕ} (cfg : Spec.Ziren.Jagged.Config F)
    (ω : F) (o : Spec.Ziren.Jagged.Opening F) (row : List F)
    (checks : Spec.Ziren.Jagged.ChecksOpening cfg ω o row) (g : Spec.Ziren.Jagged.Grouped o)
    (dim : Spec.Ziren.Jagged.Dimensions n o.bits)
    (cube : 3 * 2 ^ 29 + 2 ^ row.length < KoalaBear.fieldSize)
    (areaP : (o.rounds.map (Spec.Ziren.Jagged.Layout.area o.stack.height)).sum <
      KoalaBear.fieldSize)
    (height : o.stack.height = 21) :
    o.stack.batches.flatten.length < 768 ∧
    NodeBound.Good (Layout.lambdaError 19 (o.stack.batches.flatten.length - 1))
      Generated.core.batchPow ∧
    NodeBound.Good (Layout.lambdaError 20 (o.stack.batches.flatten.length - 1))
      Generated.shrink.batchPow ∧
    ∀ (En : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ},
      l + 1 = o.stack.batches.flatten.length →
      ∀ (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
        (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5),
        ¬ Composition.Ziren.Soundness.BatchRel (BatchSound.encL En.toEvaluableCode 2)
          (BatchSound.valL w) 3460189 cs U →
        ∀ S : Finset KoalaBear.Ext5, (∀ x ∈ S, Composition.Ziren.Soundness.OneRel
          (BatchSound.encL En.toEvaluableCode 2) (BatchSound.valL w) 3460189
          (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j)
          (Composition.Ziren.Soundness.combineRows U x)) →
        NodeBound.Good ((S.card : ENNReal) / Fintype.card KoalaBear.Ext5)
          Generated.compress.batchPow :=
  ⟨StripeBound.checked_stripes cfg ω o row checks g dim cube areaP height,
    StripeBound.checked_nodes cfg ω o row checks g dim cube areaP height⟩

/-! Two rounds of 32 and 512 stripes at height 21 have 544 stripes and meet the area bound. A
    round of 545 stripes does not. -/
example : (([⟨[], [], 32, []⟩, ⟨[], [], 512, []⟩] : List Spec.Ziren.Jagged.Layout).map
    (Spec.Ziren.Jagged.Layout.area 21)).sum ≤ 544 * 2 ^ 21 := by decide
example : ¬ (([⟨[], [], 545, []⟩] : List Spec.Ziren.Jagged.Layout).map
    (Spec.Ziren.Jagged.Layout.area 21)).sum ≤ 544 * 2 ^ 21 := by decide

/-- **Fiat–Shamir with Ziren's grinding, sequential out-of-domain order, core and shrink.** The
    model is that of `core_fiatShamir_grinding` with ArkLib's `OodMode.seq` in every level: each
    out-of-domain point is followed by its answer, as in Ziren's transcript before PR #670 (the
    pinned Ziren has the block order of `core_fiatShamir_grinding`). Every path has 39
    challenges and the Fiat–Shamir transform is knowledge sound with error `(Q + 39) · 2^-128`.
    The out-of-domain condition is that of one sample, `C(L, 2) · κ / |F| ≤ 2^-128`. -/
public theorem seq_fiatShamir_grinding (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    Seq.FSGrind En φ Generated.core Grind.Core.cert Grind.Core.S Grind.Core.hF 39 ∧
      Seq.FSGrind En φ Generated.shrink Grind.Shrink.cert Grind.Shrink.S Grind.Shrink.hF 39 :=
  ⟨SeqSchedules.Core.fs En φ, SeqSchedules.Shrink.fs En φ⟩

/-- **The sequential model with stated conditions.** For any shape, certificate and schedule
    that meet the hypotheses of the block-mode claim (`ShapeGood` and the fold bounds) and the
    single-sample condition `Seq.OodShape`, the Fiat–Shamir transform of the sequential model
    with Ziren's grinding bits is knowledge sound with error `(Q + k) · 2^-128`. -/
public theorem seq_fiatShamir_of_conditions (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) (cfg : Spec.Ziren.Whir.Config)
    (cert : Word → ℕ × ℕ) (fold : Word → ℝ)
    (hf0 : ∀ w, 0 ≤ fold w) (s : Shape) (h : s.Folded 24) (hc : s.Chained) (hfit : s.Fits)
    (hs : s.Sampled) (ok : Certified cert s)
    (hfold : ∀ w ∈ s.words, acfy24FoldBound (Fintype.card KoalaBear.Ext5) (2 ^ w.folded)
      (2 ^ w.code - 1) (cert w).1 ≤ ENNReal.ofReal (fold w))
    (hgood : IGood.ShapeGood (Fintype.card KoalaBear.Ext5) cert fold s (ScheduleBits.schedBits cfg)
      (ScheduleBits.closeFoldBits cfg) cfg.finalPow)
    (hood : Seq.OodShape (Fintype.card KoalaBear.Ext5) cert s)
    (k : ℕ) (hk : Whir.whirChallenges (Seq.W En φ s h) = k) :
    Seq.FSGrind En φ cfg cert s h k :=
  Seq.fsGrind En φ cfg cert fold hf0 s h hc hfit hs ok hfold hgood hood k hk

/-! The single-sample condition is not vacuous: a closing shape has no out-of-domain stage, and
    a level whose next list has 3 words on a field of 2 elements fails it. -/
example : Seq.OodShape 1 (fun _ => (0, 0)) (.close ⟨1, 1, 2⟩ 1) := trivial
example : ¬ Seq.OodShape 2 (fun _ => (0, 3))
    (.level ⟨1, 2, 4⟩ 1 1 (.close ⟨1, 1, 2⟩ 1)) := by
  simp only [Seq.OodShape, IGood.RGood, and_true, not_le]
  norm_num [Nat.choose_two_right]

/-- **The lambda step from mutual correlated agreement per row and a list bound.** `enc` is
    linear and injective with codewords the stacks of Reed–Solomon rows. Outside `bad r`,
    ArkLib's exact power agreement holds for the rows `r` of the stripes at threshold `A`.
    `Lst` contains every tuple of messages in joint agreement with the stripes on at least `A`
    positions. If the batch relation fails, the single-word relation holds for the combined
    claim and word at no more than `Σ_r #(bad r) + #Lst · l` values of `λ`. -/
public theorem interleaved_lambda_mca {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {R M : Type} [Fintype R] [AddCommGroup M] [Module F M] {l deg A : ℕ} {domain : Fin n ↪ F}
    (enc : M →ₗ[F] (Fin n → R → F)) (hinj : Function.Injective enc)
    (hrow : ∀ m r, (fun y => enc m y r) ∈ ReedSolomon.code domain deg)
    (hsurj : ∀ c : R → Fin n → F, (∀ r, c r ∈ ReedSolomon.code domain deg) →
      ∃ m, ∀ y r, enc m y r = c r y)
    (val : M →ₗ[F] F) (cs : Fin (l + 1) → F) (U : Fin (l + 1) → Fin n → R → F)
    (bad : R → Finset F)
    (hmca : ∀ r, ∀ z ∉ bad r, ∀ P : Polynomial F, P.degree < deg →
      A ≤ (ReedSolomon.polynomialAgreementSet domain
        (ReedSolomon.powerBatchedWord (fun j y => U j y r) z) P).card →
      ReedSolomon.HasExactPowerAgreement domain (fun j y => U j y r) (RingHom.id F) deg z P)
    (Lst : Finset (Fin (l + 1) → M))
    (hLst : ∀ ms : Fin (l + 1) → M,
      A ≤ (Finset.univ.filter fun y => ∀ j, enc (ms j) y = U j y).card → ms ∈ Lst)
    (hbad : ¬ Composition.Ziren.Soundness.BatchRel enc val A cs U) (S : Finset F)
    (hS : ∀ x ∈ S, Composition.Ziren.Soundness.OneRel enc val A (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j)
      (Composition.Ziren.Soundness.combineRows U x)) :
    S.card ≤ ∑ r, (bad r).card + Lst.card * l :=
  Composition.Ziren.Soundness.interleaved_lambda_count_mca enc hinj hrow hsurj val cs U bad hmca Lst hLst hbad S hS

/-- **The lambda step in the Johnson regime.** With `deg = D + 1`, `1 ≤ D ≤ n - 2`, `0 < η` and
    `(√ρ₋ + η) · n ≤ A`, ArkLib's Johnson-regime curve theorem gives the exceptional sets, and
    the count is at most `|R| · l · johnsonSuccExceptionCount n D A η + #Lst · l`. -/
public theorem interleaved_lambda_johnson {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {R M : Type} [Fintype R] [AddCommGroup M] [Module F M] {l D A : ℕ} {eta : ℝ}
    {domain : Fin n ↪ F} (hD : 1 ≤ D) (hDn : D ≤ n - 2) (heta : 0 < eta)
    (hthr : ReedSolomon.HiddenDerivative.johnsonAgreement n D eta * n ≤ A)
    (enc : M →ₗ[F] (Fin n → R → F)) (hinj : Function.Injective enc)
    (hrow : ∀ m r, (fun y => enc m y r) ∈ ReedSolomon.code domain (D + 1))
    (hsurj : ∀ c : R → Fin n → F, (∀ r, c r ∈ ReedSolomon.code domain (D + 1)) →
      ∃ m, ∀ y r, enc m y r = c r y)
    (val : M →ₗ[F] F) (cs : Fin (l + 1) → F) (U : Fin (l + 1) → Fin n → R → F)
    (Lst : Finset (Fin (l + 1) → M))
    (hLst : ∀ ms : Fin (l + 1) → M,
      A ≤ (Finset.univ.filter fun y => ∀ j, enc (ms j) y = U j y).card → ms ∈ Lst)
    (hbad : ¬ Composition.Ziren.Soundness.BatchRel enc val A cs U) (S : Finset F)
    (hS : ∀ x ∈ S, Composition.Ziren.Soundness.OneRel enc val A (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j)
      (Composition.Ziren.Soundness.combineRows U x)) :
    (S.card : ℝ) ≤ Fintype.card R *
      (l * ReedSolomon.HiddenDerivative.johnsonSuccExceptionCount n D A eta) + Lst.card * l :=
  Composition.Ziren.Soundness.interleaved_lambda_count_johnson hD hDn heta hthr enc hinj hrow hsurj val cs U Lst
    hLst hbad S hS

/-- **The `λ` node of the compress schedule.** Word 0 has `2^2` rows, `2^19` entries per row,
    `2^24` positions and threshold `3460189`. With at most `2^14 + 1` stripes and a list of at
    most `2^36` tuples that contains every tuple in joint agreement with the stripes: if the
    batch relation fails, the set `S` of `λ` that admit a close message for the combined claim
    has `#S ≤ 4 · l · 2^36 + #Lst · l`, and `#S/|F| · 2^-batchPow ≤ 2^-128`. -/
public theorem compress_lambda_node (φ : KoalaBear.Field →+* KoalaBear.Ext5)
    (E : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ} (hl : l ≤ 2 ^ 14)
    (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
    (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5)
    (Lst : Finset (Fin (l + 1) → Fin (2 ^ (2 + 19)) → KoalaBear.Ext5))
    (hLst : ∀ ms : Fin (l + 1) → Fin (2 ^ (2 + 19)) → KoalaBear.Ext5,
      3460189 ≤ (Finset.univ.filter fun y =>
        ∀ j, BatchSound.encL E.toEvaluableCode 2 (ms j) y = U j y).card → ms ∈ Lst)
    (hcard : Lst.card ≤ 2 ^ 36)
    (hbad : ¬ Composition.Ziren.Soundness.BatchRel (BatchSound.encL E.toEvaluableCode 2) (BatchSound.valL w)
      3460189 cs U)
    (S : Finset KoalaBear.Ext5)
    (hS : ∀ x ∈ S, Composition.Ziren.Soundness.OneRel (BatchSound.encL E.toEvaluableCode 2) (BatchSound.valL w)
      3460189 (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j) (Composition.Ziren.Soundness.combineRows U x)) :
    (BatchSound.rows0 φ Grind.Compress.S Grind.Compress.hF = 2 ∧
      BatchSound.code0 φ Grind.Compress.S Grind.Compress.hF = 19 ∧
      BatchSound.dom0 φ Grind.Compress.S Grind.Compress.hF = 24 ∧
      BatchSound.thr0 φ Grind.Compress.cert Grind.Compress.S Grind.Compress.hF = 3460189) ∧
    S.card ≤ 4 * l * 2 ^ 36 + Lst.card * l ∧
    NodeBound.Good ((S.card : ENNReal) / Fintype.card KoalaBear.Ext5)
      Generated.compress.batchPow :=
  ⟨JohnsonCompress.word0 φ, JohnsonCompress.lambda_count E w cs U Lst hLst hbad S hS,
    JohnsonCompress.lambda_good E hl w cs U Lst hLst hcard hbad S hS⟩

/-! The list hypothesis: the full set of tuples always contains the tuples in joint agreement,
    and the empty set does not when some tuple is in joint agreement. -/
example (P : (Fin 2 → Bool) → Prop) : ∀ ms, P ms → ms ∈ (Finset.univ : Finset (Fin 2 → Bool)) :=
  fun ms _ => Finset.mem_univ ms
example : ¬ ∀ ms : Fin 2 → Bool, True → ms ∈ (∅ : Finset (Fin 2 → Bool)) :=
  fun h => absurd (h (fun _ => true) trivial) (Finset.notMem_empty _)

/-- **A 0-bit proof-of-work node.** The word of `GrindingCheck.powWord 0` has one value and the
    check passes it. So at a node without grinding the check constrains nothing. The Fiat–Shamir
    claims hold for every nonce type, in particular for the one-valued nonce `PUnit` at these
    nodes, which is Ziren's transcript with no witness there. -/
public theorem zero_bit_node :
    (∀ w : (GrindingCheck.powWord 0).Word, (GrindingCheck.powWord 0).pass w = true) ∧
      ∀ w w' : (GrindingCheck.powWord 0).Word, w = w' :=
  ⟨by decide, by decide⟩

/-! A 1-bit check rejects the word 1. -/
example : (GrindingCheck.powWord 1).pass 1 = false := by decide

/-- **Counting for a threshold split of sequential out-of-domain samples.** Let `S` be an
    out-of-domain sample with its collision bound and `L` a list of messages. At most
    `#L.offDiag · maxCollisions / T` points have `T` or more colliding ordered pairs of distinct
    messages of `L`. If fewer than `T` pairs collide at `z₁`, at most `(T - 1) · maxCollisions`
    points `z₂` have a pair that collides at both. These are the step errors of a state function
    that tracks the surviving pairs; that state function is not built in ArkLib's framework. -/
public theorem ood_split_count {F : Type} [Field F] [DecidableEq F] {c : ℕ} {Chal Idx : Type}
    [Fintype Chal] [Fintype Idx] (S : OutOfDomainSample F c Chal Idx) (hS : S.CollisionBound)
    (L : Finset (Fin (2 ^ c) → F)) (T : ℕ) :
    T * (Finset.univ.filter fun z => T ≤ (OodSplit.colliding S L z).card).card ≤
        L.offDiag.card * S.maxCollisions ∧
      ∀ z₁, (OodSplit.colliding S L z₁).card < T →
        (Finset.univ.filter fun z₂ => ∃ p ∈ L.offDiag,
          Whir.AgreeOnWeights (S.weights z₁) p.1 p.2 ∧
          Whir.AgreeOnWeights (S.weights z₂) p.1 p.2).card ≤
            (T - 1) * S.maxCollisions :=
  ⟨OodSplit.ood_heavy_card S hS L T, OodSplit.ood_survivors_card S hS L T⟩

/-- **The split errors of every out-of-domain stage.** With threshold `T = 2^20` ordered pairs,
    for each stage of core, shrink and compress, given as (list size `L` of the next word,
    variables `κ`): `L(L-1)·κ/(T·|F|) ≤ 2^-128` and `(T-1)·κ/|F| ≤ 2^-128`. -/
public theorem ood_split_good :
    ∀ p ∈ [(49, 18), (391, 12), (97, 18), (781, 12), (769, 19), (6145, 15), (49493, 11)],
      OodSplit.SplitGood p.1 p.2 (2 ^ 20) :=
  OodSplit.split_good

/-! The sufficient condition of `OodSplit.splitGood_of` holds for a list of 49 words with 18
    variables at `T = 2^20` and fails for a list of `2^40` words at `T = 1`. -/
example : 49 * (49 - 1) * 18 * 2 ^ 128 ≤ 2 ^ 20 * KoalaBear.fieldSize ^ 5 := by
  simp only [KoalaBear.fieldSize]; norm_num
example : ¬ 2 ^ 40 * (2 ^ 40 - 1) * 1 * 2 ^ 128 ≤ 1 * KoalaBear.fieldSize ^ 5 := by
  simp only [KoalaBear.fieldSize]; norm_num

/-- **Johnson bound for stripe tuples.** For a product encoding with `c ≤ n`, `r, η > 0`,
    `2^c - 1 ≤ r · 2^n` and `(√r + η) · 2^n ≤ A`: at most `1 / (2 η √r)` tuples of `l + 1`
    messages have interleaved codewords that agree with the `l + 1` stripes on a common set of
    at least `A` positions. The bound does not depend on the number of stripes. -/
public theorem stripe_tuple_list {F : Type} [Field F] [Fintype F] [DecidableEq F] {k c n : ℕ}
    (E : ProductEncoding F c (Fin (2 ^ n))) (hcn : c ≤ n) (A : ℕ) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) (hD : ((2 ^ c - 1 : ℕ) : ℝ) ≤ r * ((2 ^ n : ℕ) : ℝ))
    (hA : (√r + η) * ((2 ^ n : ℕ) : ℝ) ≤ A) {l : ℕ}
    (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → F) :
    ((TupleList.tuples E k A U).card : ℝ) ≤ 1 / (2 * η * √r) :=
  TupleList.tuple_list_le E hcn k A hr hη hD hA U

/-- **The `λ` node of the compress schedule, with no list hypothesis.** Compress word 0 has at
    most 97 stripe tuples in joint agreement. If the batch relation fails, the set `S` of `λ`
    that admit a close message for the combined claim has `#S ≤ (4·2^36 + 97)·l`, and with at
    most `2^14 + 1` stripes `#S/|F| · 2^-batchPow ≤ 2^-128`. -/
public theorem compress_lambda_closed
    (E : ProductEncoding KoalaBear.Ext5 19 (Fin (2 ^ 24))) {l : ℕ}
    (w : EvaluableWeight KoalaBear.Ext5 (2 + 19)) (cs : Fin (l + 1) → KoalaBear.Ext5)
    (U : Fin (l + 1) → Fin (2 ^ 24) → Fin (2 ^ 2) → KoalaBear.Ext5)
    (hbad : ¬ Composition.Ziren.Soundness.BatchRel (BatchSound.encL E.toEvaluableCode 2)
      (BatchSound.valL w) 3460189 cs U)
    (S : Finset KoalaBear.Ext5)
    (hS : ∀ x ∈ S, Composition.Ziren.Soundness.OneRel (BatchSound.encL E.toEvaluableCode 2)
      (BatchSound.valL w) 3460189 (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j)
      (Composition.Ziren.Soundness.combineRows U x)) :
    (TupleList.tuples E 2 3460189 U).card ≤ 97 ∧ S.card ≤ (4 * 2 ^ 36 + 97) * l ∧
      (l ≤ 2 ^ 14 → NodeBound.Good ((S.card : ENNReal) / Fintype.card KoalaBear.Ext5)
        Generated.compress.batchPow) :=
  ⟨TupleList.compress_tuples E U, TupleList.compress_lambda_count E w cs U hbad S hS,
    fun hl => TupleList.compress_lambda_good E hl w cs U hbad S hS⟩

/-- **Batch openings for the sequential order, core and shrink.** `BatchModes.Sound` is the
    statement of `core_batch_sound` for a given WHIR spec, grinding checks, threshold and
    count. For ArkLib's Fiat–Shamir-with-grinding verifier of the sequential model with Ziren's
    bits: if the batch relation fails, then with `λ` uniform and provers of query budget `Q`
    the `λ`-combined statement is accepted with probability at most
    `(l + 2^19·l)/|F| + (Q + 39)·2^-128` (core) and `(l + 2^20·l)/|F| + (Q + 39)·2^-128`
    (shrink). -/
public theorem seq_batch_sound (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    BatchModes.Sound (Seq.W En φ Grind.Core.S Grind.Core.hF)
        (Seq.checks En φ Generated.core Grind.Core.S Grind.Core.hF) 393216 39
        (fun l => l + 2 ^ 19 * l) ∧
      BatchModes.Sound (Seq.W En φ Grind.Shrink.S Grind.Shrink.hF)
        (Seq.checks En φ Generated.shrink Grind.Shrink.S Grind.Shrink.hF) 655360 39
        (fun l => l + 2 ^ 20 * l) :=
  ⟨BatchModes.core_seq En φ, BatchModes.shrink_seq En φ⟩

/-- **The batch opening of the compress schedule** (block mode). If the batch relation fails at
    threshold `3460189`, then with `λ` uniform and provers of query budget `Q` the `λ`-combined
    statement is accepted with probability at most `(4·2^36 + 97)·l/|F| + (Q + 38)·2^-128`.
    No premise is a soundness claim or a list bound. -/
public theorem compress_batch_sound (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    BatchModes.Sound (ScheduleBits.W En φ Grind.Compress.S Grind.Compress.hF)
      (ScheduleBits.checks En φ Generated.compress Grind.Compress.S Grind.Compress.hF)
      3460189 38 (fun l => (4 * 2 ^ 36 + 97) * l) :=
  BatchModes.compress En φ

/-- **The batch-opening bound from a count.** For any non-interactive verifier that is knowledge
    sound for `whirInRel C k A` with error `err`: if at most `N` values of `λ` admit a close
    message for the combined claim, then with `λ` uniform the combined statement is accepted
    with probability at most `N/|F| + err Q`. -/
public theorem batch_accept_of_count {F : Type} [Field F] [Fintype F] [DecidableEq F] {k c n : ℕ}
    {ι ProofType StmtOut DecodedWit : Type} {ambient : OracleSpec ι}
    {ProverOut : Transcript (ProtocolSpec.narg ProofType) → Type}
    (C : EvaluableCode F c (Fin (2 ^ n))) (A N : ℕ)
    (V : NARG.Verifier ambient (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F))
      ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (outRel : Set (StmtOut × DecodedWit))
    (Dec : LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F) →
      Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) StmtOut DecodedWit)
    (err : ℕ → ENNReal)
    (hks : NARG.Verifier.knowledgeSoundness V world counts (whirInRel C k A) outRel Dec err)
    {l : ℕ} (w : EvaluableWeight F (k + c)) (cs : Fin (l + 1) → F)
    (U : Fin (l + 1) → Fin (2 ^ n) → Fin (2 ^ k) → F)
    (hcount : ∀ S : Finset F, (∀ x ∈ S, Composition.Ziren.Soundness.OneRel (BatchSound.encL C k)
      (BatchSound.valL w) A (∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j)
      (Composition.Ziren.Soundness.combineRows U x)) → S.card ≤ N) (Q : ℕ)
    (adv : F → NARG.BoundedProver ambient
      (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F)) ProofType ProverOut counts Q) :
    (∑ x : F, (V.adaptiveModelOn world (fun a : NARG.BoundedProver ambient
          (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F)) ProofType ProverOut
          counts Q => a.val)).outcome (adv x)
        {z | z.1 = (⟨w, ∑ j : Fin (l + 1), x ^ (j : ℕ) * cs j⟩,
            Composition.Ziren.Soundness.combineRows U x) ∧
          ((Dec z.1).judgement).valid outRel z.2}) / Fintype.card F ≤
      (N : ENNReal) / Fintype.card F + err Q :=
  BatchModes.batch_false_accept_count C A N V world counts outRel Dec err hks w cs U hcount Q adv

/-- **The interactive bound of the core schedule, with no grinding.** Along every path of the
    interleaved WHIR model on Ziren's domains, for any encoder, ArkLib's round-by-round errors
    sum to at most `0.828 · 2^-105`. That is 105.27 bits, below 128. The second part says that
    the evaluated expression `Bound.boundR` is above `0.827 · 2^-105`: this evaluation gives no
    better figure. It is a statement about the expression, with the list sizes and fold bounds
    of `Grind.Core`, and not a lower bound on the error of the protocol. -/
public theorem core_interactive_bound (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    let P := GenOrder.zirenP φ Grind.Core.S Grind.Core.hF
    let cs := toICert (GenOrder.zirenDomain φ) Grind.Core.cert Grind.Core.S Grind.Core.hF
    (∀ path : FreeM.Path (whirSpec (Interleaved.whirSpec' En P)),
      ∑ c ∈ challengeNodesOn oracleRoles (whirSpec (Interleaved.whirSpec' En P)) path,
        whirRbrError (Interleaved.whirSpec' En P) (Interleaved.whirBounds En P cs)
          (Interleaved.whirErrors P cs) c ≤
      ENNReal.ofReal (828 / 1000 * 2 ^ (-105 : ℤ))) ∧
    827 / 1000 * 2 ^ (-105 : ℤ) < Bound.boundR (Fintype.card KoalaBear.Ext5) Grind.Core.cert
      Grind.Core.fold Grind.Core.S := by
  intro P cs
  rw [Grind.Core.card_q]
  refine ⟨fun path => ?_, Evaluated.Core.interactive.1⟩
  refine (whir_interleaved_error_sum En P cs path).trans
    ((whir_interleaved_bound_real φ Grind.Core.cert Grind.Core.fold Grind.Core.fold_nonneg
      Grind.Core.S Grind.Core.hF (by decide) Grind.Core.hfold).trans
      (ENNReal.ofReal_le_ofReal ?_))
  rw [Grind.Core.card_q]
  exact Evaluated.Core.interactive.2

/-- **The interactive bound of the shrink schedule, with no grinding.** Along every path of the
    interleaved WHIR model on Ziren's domains, for any encoder, ArkLib's round-by-round errors
    sum to at most `0.643 · 2^-105`. That is 105.64 bits, below 128. The second part says that
    the evaluated expression `Bound.boundR` is above `0.642 · 2^-105`: this evaluation gives no
    better figure. It is a statement about the expression, with the list sizes and fold bounds
    of `Grind.Shrink`, and not a lower bound on the error of the protocol. -/
public theorem shrink_interactive_bound (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    let P := GenOrder.zirenP φ Grind.Shrink.S Grind.Shrink.hF
    let cs := toICert (GenOrder.zirenDomain φ) Grind.Shrink.cert Grind.Shrink.S Grind.Shrink.hF
    (∀ path : FreeM.Path (whirSpec (Interleaved.whirSpec' En P)),
      ∑ c ∈ challengeNodesOn oracleRoles (whirSpec (Interleaved.whirSpec' En P)) path,
        whirRbrError (Interleaved.whirSpec' En P) (Interleaved.whirBounds En P cs)
          (Interleaved.whirErrors P cs) c ≤
      ENNReal.ofReal (643 / 1000 * 2 ^ (-105 : ℤ))) ∧
    642 / 1000 * 2 ^ (-105 : ℤ) < Bound.boundR (Fintype.card KoalaBear.Ext5) Grind.Shrink.cert
      Grind.Shrink.fold Grind.Shrink.S := by
  intro P cs
  rw [Grind.Shrink.card_q]
  refine ⟨fun path => ?_, Evaluated.Shrink.interactive.1⟩
  refine (whir_interleaved_error_sum En P cs path).trans
    ((whir_interleaved_bound_real φ Grind.Shrink.cert Grind.Shrink.fold Grind.Shrink.fold_nonneg
      Grind.Shrink.S Grind.Shrink.hF (by decide) Grind.Shrink.hfold).trans
      (ENNReal.ofReal_le_ofReal ?_))
  rw [Grind.Shrink.card_q]
  exact Evaluated.Shrink.interactive.2

/-- **The interactive bound of the compress schedule, with no grinding.** Along every path of the
    interleaved WHIR model on Ziren's domains, for any encoder, ArkLib's round-by-round errors
    sum to at most `0.883 · 2^-102`. That is 102.18 bits, below 128. The second part says that
    the evaluated expression `Bound.boundR` is above `0.882 · 2^-102`: this evaluation gives no
    better figure. It is a statement about the expression, with the list sizes and fold bounds
    of `Grind.Compress`, and not a lower bound on the error of the protocol. -/
public theorem compress_interactive_bound (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    let P := GenOrder.zirenP φ Grind.Compress.S Grind.Compress.hF
    let cs := toICert (GenOrder.zirenDomain φ) Grind.Compress.cert Grind.Compress.S Grind.Compress.hF
    (∀ path : FreeM.Path (whirSpec (Interleaved.whirSpec' En P)),
      ∑ c ∈ challengeNodesOn oracleRoles (whirSpec (Interleaved.whirSpec' En P)) path,
        whirRbrError (Interleaved.whirSpec' En P) (Interleaved.whirBounds En P cs)
          (Interleaved.whirErrors P cs) c ≤
      ENNReal.ofReal (883 / 1000 * 2 ^ (-102 : ℤ))) ∧
    882 / 1000 * 2 ^ (-102 : ℤ) < Bound.boundR (Fintype.card KoalaBear.Ext5) Grind.Compress.cert
      Grind.Compress.fold Grind.Compress.S := by
  intro P cs
  rw [Grind.Compress.card_q]
  refine ⟨fun path => ?_, Evaluated.Compress.interactive.1⟩
  refine (whir_interleaved_error_sum En P cs path).trans
    ((whir_interleaved_bound_real φ Grind.Compress.cert Grind.Compress.fold Grind.Compress.fold_nonneg
      Grind.Compress.S Grind.Compress.hF (by decide) Grind.Compress.hfold).trans
      (ENNReal.ofReal_le_ofReal ?_))
  rw [Grind.Compress.card_q]
  exact Evaluated.Compress.interactive.2

/-- **The weakest node of each schedule after grinding.** `Evaluated.ShapeGoodBy r` is
    `IGood.ShapeGood`, the per-node condition behind the three Fiat–Shamir claims, with every
    stage term multiplied by `r`. It holds with `r = 1.188` (core), `1.372` (shrink) and `1.405`
    (compress) and fails with `r` one thousandth larger. So the largest node term times
    `2^-bits` is 128.25, 128.46 and 128.49 bits. In every schedule it is the query node of
    the first level. -/
public theorem grinding_node_margins :
    (Evaluated.ShapeGoodBy (1188 / 1000) (Fintype.card KoalaBear.Ext5) Grind.Core.cert
        Grind.Core.fold Grind.Core.S (ScheduleBits.schedBits Generated.core)
        (ScheduleBits.closeFoldBits Generated.core) Generated.core.finalPow ∧
      ¬ Evaluated.ShapeGoodBy (1189 / 1000) (Fintype.card KoalaBear.Ext5) Grind.Core.cert
        Grind.Core.fold Grind.Core.S (ScheduleBits.schedBits Generated.core)
        (ScheduleBits.closeFoldBits Generated.core) Generated.core.finalPow) ∧
    (Evaluated.ShapeGoodBy (1372 / 1000) (Fintype.card KoalaBear.Ext5) Grind.Shrink.cert
        Grind.Shrink.fold Grind.Shrink.S (ScheduleBits.schedBits Generated.shrink)
        (ScheduleBits.closeFoldBits Generated.shrink) Generated.shrink.finalPow ∧
      ¬ Evaluated.ShapeGoodBy (1373 / 1000) (Fintype.card KoalaBear.Ext5) Grind.Shrink.cert
        Grind.Shrink.fold Grind.Shrink.S (ScheduleBits.schedBits Generated.shrink)
        (ScheduleBits.closeFoldBits Generated.shrink) Generated.shrink.finalPow) ∧
    (Evaluated.ShapeGoodBy (1405 / 1000) (Fintype.card KoalaBear.Ext5) Grind.Compress.cert
        Grind.Compress.fold Grind.Compress.S (ScheduleBits.schedBits Generated.compress)
        (ScheduleBits.closeFoldBits Generated.compress) Generated.compress.finalPow ∧
      ¬ Evaluated.ShapeGoodBy (1406 / 1000) (Fintype.card KoalaBear.Ext5) Grind.Compress.cert
        Grind.Compress.fold Grind.Compress.S (ScheduleBits.schedBits Generated.compress)
        (ScheduleBits.closeFoldBits Generated.compress) Generated.compress.finalPow) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Grind.Core.card_q]; exact ⟨Evaluated.Core.margin, Evaluated.Core.margin_sharp⟩
  · rw [Grind.Shrink.card_q]; exact ⟨Evaluated.Shrink.margin, Evaluated.Shrink.margin_sharp⟩
  · rw [Grind.Compress.card_q]
    exact ⟨Evaluated.Compress.margin, Evaluated.Compress.margin_sharp⟩

/-! At `r = 1` the margin form is the condition of the Fiat–Shamir claims. -/
example : Evaluated.ShapeGoodBy 1 (Fintype.card KoalaBear.Ext5) Grind.Core.cert Grind.Core.fold
    Grind.Core.S (ScheduleBits.schedBits Generated.core)
    (ScheduleBits.closeFoldBits Generated.core) Generated.core.finalPow :=
  (Evaluated.shapeGoodBy_one _ _ _ _ _ _ _).mpr Grind.Core.good

/-- **Sequential out-of-domain samples on the compress schedule.** Write `t L κ` for ArkLib's
    collision bound of one multilinear out-of-domain sample in `κ` variables against a list of
    `L` words over `KoalaBear.Ext5`; it equals `C(L, 2) · κ / |F|`. This is the error that
    ArkLib's round-by-round analysis of `OodMode.seq` charges at the first sample of a level.
    At the three levels of compress:

    * level 1, `t 769 19 ≤ 2^-128`;
    * level 2, `t 6145 15` lies in `(2.194, 2.195] · 2^-128`, which is 126.87 bits;
    * level 3, `t 49493 11` lies in `(104.3, 104.4] · 2^-128`, which is 121.29 bits.

    So the single-sample condition `Seq.OodShape` of `seq_fiatShamir_of_conditions` fails for
    compress. This does not exhibit an attack. It says that the `2^-128` claim for the
    sequential order cannot be derived from ArkLib's state function for that order. -/
public theorem compress_seq_ood :
    (∀ L κ : ℕ, 0 < κ →
      (((OutOfDomainSample.eq KoalaBear.Ext5 κ).collisionProbBound L : ℚ) : ℝ) =
        Evaluated.Compress.seqTerm L κ) ∧
    Evaluated.Compress.seqTerm 769 19 ≤ 2 ^ (-128 : ℤ) ∧
    (2194 / 1000 * 2 ^ (-128 : ℤ) < Evaluated.Compress.seqTerm 6145 15 ∧
      Evaluated.Compress.seqTerm 6145 15 ≤ 2195 / 1000 * 2 ^ (-128 : ℤ)) ∧
    (1043 / 10 * 2 ^ (-128 : ℤ) < Evaluated.Compress.seqTerm 49493 11 ∧
      Evaluated.Compress.seqTerm 49493 11 ≤ 1044 / 10 * 2 ^ (-128 : ℤ)) ∧
    ¬ Seq.OodShape (Fintype.card KoalaBear.Ext5) Grind.Compress.cert Grind.Compress.S :=
  ⟨Evaluated.Compress.seqTerm_eq, Evaluated.Compress.seq0, Evaluated.Compress.seq1,
    Evaluated.Compress.seq2, Evaluated.Compress.not_oodShape⟩

/-- **The Ziren-side verifier accepts exactly Ziren's accepted openings.** `ZirenVerifier.zirenV`
    is ArkLib's plain WHIR verifier restricted to `ZirenVerifier.Accepts`. With the proof-of-work
    checks `g` it accepts a transcript iff every proof-of-work word passes and `Accepts` holds
    on the transcript without nonces and words: the transcript encodes a Ziren schedule and
    words to which its openings are bound, the statement is the claim of that schedule, and
    Ziren's opening equations `Batch` hold. ArkLib's verifier does not occur on the right-hand
    side; that it accepts whenever `Accepts` holds is the refinement `whir_multi_refinement`. -/
public theorem ziren_verifier_accepts_iff {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h : Hashing K) (gen : ℕ → Jagged.Base) {k c n : ℕ} (P : Interleaved.IParams K k c n)
    (g : ChallengeNode plainRoles
      (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain → GrindingCheck)
    (Nonce : ChallengeNode plainRoles
      (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain → Type)
    (stmt : LinearClaim K (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → K))
    (tr : Transcript ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder
      P)).toPlain.withGrinding g Nonce)) :
    (∃ out, (((ZirenVerifier.zirenV h gen P).withGrinding g Nonce).verify stmt tr).run =
        pure (some out)) ↔
      Transcript.GrindPasses tr ∧
        ZirenVerifier.Accepts h gen P stmt (Transcript.dropGrinding tr) :=
  ZirenVerifier.zirenV_accepts_iff h gen P g Nonce stmt tr

/-- **Fiat–Shamir knowledge soundness of the Ziren-side verifier.** Under the hypotheses of
    `whir_fiatShamir_grinding` for the WHIR specification `W = whirSpec' monomialEncoder P`
    (`WhirSecurity`, a counting predicate that counts every challenge query, and `e` bounding
    every node error times its pass probability), the Fiat–Shamir transform of the Ziren-side
    verifier with grinding is knowledge sound in ArkLib's cached random-oracle model with error
    `(Q + whirChallenges W) · e`, and for every prover within the budget `Q` the probability
    that its statement has no witness and this verifier accepts with a valid output is at most
    that error. -/
public theorem ziren_verifier_knowledge_sound {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [SampleableType K] (h : Hashing K) (gen : ℕ → Jagged.Base) {k c n A : ℕ}
    (P : Interleaved.IParams K k c n)
    [HasUniformChallenges (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P))]
    [∀ q, SampleableType (challengeSpec plainRoles
      (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain q)]
    (B : WhirBounds (Interleaved.whirSpec' Interleaved.monomialEncoder P) A) (es : WhirErrors)
    (hsec : WhirSecurity (Interleaved.whirSpec' Interleaved.monomialEncoder P) B es)
    (g : ChallengeNode plainRoles
      (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain → GrindingCheck)
    (Nonce : ChallengeNode plainRoles
      (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain → Type)
    [DecidableEq (ExtractInput K ⟨Fin (2 ^ n)⟩ k c)]
    [DecidableEq (ChallengeNode plainRoles
      ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
        Nonce))]
    [∀ q, SampleableType (challengeSpec plainRoles
      ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
        Nonce) q)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path
      ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
        Nonce))) → Type}
    (Dec : ExtractInput K ⟨Fin (2 ^ n)⟩ k c → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (FreeM.Path
        ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
          Nonce)))
      (roles := plainRoles) (ProverOut := ProverOut)
      (ExtractOutput (Interleaved.whirSpec' Interleaved.monomialEncoder P)) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput K ⟨Fin (2 ^ n)⟩ k c ×
      ChallengeNode plainRoles
        ((whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder P)).toPlain.withGrinding g
          Nonce))) → Prop)
    [DecidablePred counts] (hcounts : ∀ key, counts (.inr (.inr key))) (e : ENNReal)
    (hε : ∀ c', whirRbrError (Interleaved.whirSpec' Interleaved.monomialEncoder P) B es c'.erase *
      Pr{let w ← $ᵗ (g c').Word}[(g c').pass w = true] ≤ e) :
    NARG.Verifier.knowledgeSoundness
        ((ZirenVerifier.zirenV h gen P).withGrinding g Nonce).fiatShamir
        (world.prod (.cached _)) counts
        (whirInRel (Interleaved.icode Interleaved.monomialEncoder P.domain c) k A)
        (whirOutRel (Interleaved.whirSpec' Interleaved.monomialEncoder P).close.terminalMode) Dec
        (fun q => (q + whirChallenges (Interleaved.whirSpec' Interleaved.monomialEncoder P) : ℕ) *
          e) ∧
      ∀ (Q : ℕ) (adv : NARG.BoundedProver _ (ExtractInput K ⟨Fin (2 ^ n)⟩ k c) _ ProverOut
        counts Q),
        (((ZirenVerifier.zirenV h gen P).withGrinding g Nonce).fiatShamir.adaptiveModelOn
            (world.prod (.cached _))
            (fun a : NARG.BoundedProver _ (ExtractInput K ⟨Fin (2 ^ n)⟩ k c) _ ProverOut
              counts Q => a.val)).outcome adv
          {z | (¬ ∃ wit, (z.1, wit) ∈
              whirInRel (Interleaved.icode Interleaved.monomialEncoder P.domain c) k A) ∧
            ((Dec z.1).judgement).valid
              (whirOutRel (Interleaved.whirSpec' Interleaved.monomialEncoder
                P).close.terminalMode) z.2} ≤
          (Q + whirChallenges (Interleaved.whirSpec' Interleaved.monomialEncoder P) : ℕ) * e :=
  ⟨ZirenVerifier.restrict_fiatShamir_grinding _ B es hsec _ g Nonce world Dec counts hcounts e hε,
    fun Q adv => ZirenVerifier.restrict_false_accept _ B es hsec _ g Nonce world Dec counts
      hcounts e hε Q adv⟩

/-- **The probability statement for the three pinned schedules.** For any `Hashing` over
    `KoalaBear.Ext5`, with Ziren's generators, Ziren's domains and the grinding bits of the
    generated schedule: for every prover within the query budget `Q` in ArkLib's cached
    random-oracle model, the probability that its statement has no witness and the
    Fiat–Shamir transform of the Ziren-side verifier with grinding accepts with a valid output
    is at most `(Q + 37) · 2^-128` for core and shrink and `(Q + 38) · 2^-128` for compress.
    The out-of-domain samples are in block order. -/
public theorem ziren_verifier_sound (h : Hashing KoalaBear.Ext5) :
    ZirenVerifier.Sound h Generated.core Grind.Core.cert Grind.Core.S Grind.Core.hF 37 ∧
      ZirenVerifier.Sound h Generated.shrink Grind.Shrink.cert Grind.Shrink.S Grind.Shrink.hF
        37 ∧
      ZirenVerifier.Sound h Generated.compress Grind.Compress.cert Grind.Compress.S
        Grind.Compress.hF 38 :=
  ⟨ZirenVerifier.core h, ZirenVerifier.shrink h, ZirenVerifier.compress h⟩

/-- **The Ziren-side verifier bound as a bound on acceptance.** With ArkLib's unit decoder, and the
    terminal mode `.direct` of Ziren's schedules, where `whirOutRel` holds for every output, the
    event of `ziren_verifier_sound` is "the prover's statement has no witness and the
    Fiat–Shamir transform of the Ziren-side verifier with grinding accepts": at most
    `(Q + 37) · 2^-128` for core and shrink and `(Q + 38) · 2^-128` for compress. -/
public theorem ziren_verifier_accepts_sound (h : Hashing KoalaBear.Ext5) :
    ZirenAccept.AcceptSound h Generated.core Grind.Core.cert Grind.Core.S Grind.Core.hF 37 ∧
      ZirenAccept.AcceptSound h Generated.shrink Grind.Shrink.cert Grind.Shrink.S
        Grind.Shrink.hF 37 ∧
      ZirenAccept.AcceptSound h Generated.compress Grind.Compress.cert Grind.Compress.S
        Grind.Compress.hF 38 :=
  ⟨ZirenAccept.core h, ZirenAccept.shrink h, ZirenAccept.compress h⟩

/-! The restriction is not vacuous in either direction. On the instance `Single.Tiny`, a plain
    transcript that encodes the honest schedule is accepted by Ziren's decision. A verifier
    restricted to the empty predicate accepts nothing. -/
example {K : Type} [Field K] [Fintype K] [DecidableEq K] (h : Hashing K) (gen : ℕ → Jagged.Base)
    (lam v q : K) (root : Digest Jagged.Base) (o : Fin (2 ^ 0) → Fin (2 ^ 1) → K)
    (t : Transcript (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder
      Single.Tiny.P)).toPlain)
    (ht : (whirSpec (Interleaved.whirSpec' Interleaved.monomialEncoder
        Single.Tiny.P)).ofPlainTranscript t =
      Eval.toTr Interleaved.monomialEncoder Single.Tiny.P
        (Single.enc (Single.Tiny.tr lam q ⟨q, 0, v - 2 * q, 0⟩) Single.Tiny.P
          (Single.Tiny.tr lam q ⟨q, 0, v - 2 * q, 0⟩).layers PUnit.unit)) :
    ZirenVerifier.Accepts h gen Single.Tiny.P
      (Single.inputClaim (1 + 0) (Single.Tiny.tr lam q ⟨q, 0, v - 2 * q, 0⟩).lambda [0] [v], o)
      t :=
  ⟨_, PUnit.unit, [root], [0], [[v]], Single.Tiny.shaped h gen lam q _, rfl,
    Single.Tiny.binding h lam q _ root o, rfl, ht,
    (Single.Tiny.batch_iff' h gen lam v q 0 _ root).mpr ⟨by ring, by ring⟩⟩

example {ι StmtIn StmtOut : Type} {ambient : OracleSpec ι} {p : ProtocolSpec}
    (V : Verifier ambient p StmtIn StmtOut) (stmt : StmtIn) (tr : Transcript p) :
    ¬ ∃ out, ((ZirenVerifier.restrict V fun _ _ => False).verify stmt tr).run =
      pure (some out) := by
  rintro ⟨out, ho⟩
  rw [ZirenVerifier.restrict_verify_neg V _ not_false] at ho
  exact absurd ((OracleComp.pure_inj _ _).mp ho) (by simp)

/-- **Fiat–Shamir with per-node grinding, for any per-node target.** The statement of
    `NodeBound.whir_fiatShamir_nodeBits` with `tgt` in place of `2^-128`: if every stage term times
    `2^-bits` of its node is at most `tgt` (`NodeRel.WhirRel (GoodAt tgt)`), the Fiat–Shamir
    transform with a `whirBits c`-bit proof-of-work check before each challenge is knowledge
    sound with error `(Q + whirChallenges W) · tgt`. -/
public theorem whir_fiatShamir_nodeBits_at {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] {D : FinDomain} {k n A : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es)
    (bs : NodeBound.LevelBitsSeq) (cfb : ℕ → ℕ) (cqb : ℕ) (tgt : ENNReal)
    (hgood : NodeRel.WhirRel (NodeRel.GoodAt tgt) W P es bs cfb cqb)
    (Nonce : ChallengeNode plainRoles (whirSpec W).toPlain → Type)
    [DecidableEq (ExtractInput F D k n)]
    [DecidableEq (ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding
      (fun c => GrindingCheck.powWord (NodeBound.whirBits W bs cfb cqb c.erase)) Nonce))]
    [∀ c, SampleableType (challengeSpec plainRoles ((whirSpec W).toPlain.withGrinding
      (fun c => GrindingCheck.powWord (NodeBound.whirBits W bs cfb cqb c.erase)) Nonce) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path ((whirSpec W).toPlain.withGrinding
      (fun c => GrindingCheck.powWord (NodeBound.whirBits W bs cfb cqb c.erase)) Nonce))) → Type}
    (Dec : ExtractInput F D k n → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (FreeM.Path ((whirSpec W).toPlain.withGrinding
        (fun c => GrindingCheck.powWord (NodeBound.whirBits W bs cfb cqb c.erase)) Nonce)))
      (roles := plainRoles) (ProverOut := ProverOut) (ExtractOutput W) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n × ChallengeNode plainRoles
      ((whirSpec W).toPlain.withGrinding
        (fun c => GrindingCheck.powWord (NodeBound.whirBits W bs cfb cqb c.erase)) Nonce))) → Prop)
    [DecidablePred counts] (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness
      ((oracleVerifier (whir W)).toPlain.withGrinding
        (fun c => GrindingCheck.powWord (NodeBound.whirBits W bs cfb cqb c.erase)) Nonce).fiatShamir
      (world.prod (.cached _)) counts (whirInRel C k A)
      (whirOutRel W.close.terminalMode) Dec
      (fun q => (q + whirChallenges W : ℕ) * tgt) :=
  NodeRel.whir_fiatShamir_nodeBitsAt W P es hsec bs cfb cqb tgt hgood Nonce world Dec counts
    hcounts

/-- **Fiat–Shamir with Ziren's grinding for compress in the sequential out-of-domain order.**
    The model is that of `seq_fiatShamir_grinding` (ArkLib's `OodMode.seq` in every level, the
    order of Ziren before PR #670; the pinned Ziren has the block order), on the compress
    schedule. A path has 41 challenges and
    the error at query budget `Q` is `(Q + 41) · 105 · 2^-128`, which is below
    `(Q + 41) · 2^-121.28`. The factor 105 is the single-sample collision term of the third
    level (`compress_seq_ood`); every other stage term meets `2^-128` as in block order. -/
public theorem compress_seq_fiatShamir_grinding (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    Seq.At.FSGrindAt En φ Generated.compress Grind.Compress.cert Grind.Compress.S
        Grind.Compress.hF 41 (ENNReal.ofReal (105 * 2 ^ (-128 : ℤ))) ∧
      (105 * 2 ^ (-128 : ℤ) : ℝ) < 2 ^ (-121 : ℤ) :=
  ⟨Seq.At.Compress.fs En φ, by norm_num⟩

/-- **The stripe count of the shrink proof, from the pinned source.** With the frozen shape of
    `shrink_shape()` and the widths of the shrink machine (`Generated.shrinkChips`, extracted),
    the preprocessed round has 46 399 648 cells and the main round 71 565 328, which commit 24
    and 40 stripes of `2^21` cells under the model `committedBlocks` of `committed_dense_len`.
    A main round of fewer than `2^30` cells, the bound the pinned verifier admits, commits at
    most 512 stripes and covers its cells, and with the 24 preprocessed stripes the `λ` node
    of the opening meets the per-node target with the shrink `batchPow`. -/
public theorem shrink_stripe_count :
    (ShrinkStripes.prepCells Generated.shrinkChips = 46399648 ∧
      ShrinkStripes.mainCells Generated.shrinkChips = 71565328 ∧
      ShrinkStripes.committedBlocks (ShrinkStripes.prepCells Generated.shrinkChips)
        Generated.shrinkHeight = 24 ∧
      ShrinkStripes.committedBlocks (ShrinkStripes.mainCells Generated.shrinkChips)
        Generated.shrinkHeight = 40) ∧
    (∀ cells < 2 ^ 30, ShrinkStripes.committedBlocks cells 21 ≤ 512 ∧
      cells ≤ ShrinkStripes.committedBlocks cells 21 * 2 ^ 21 ∧
      NodeBound.Good (Layout.lambdaError 20
        (ShrinkStripes.committedBlocks (ShrinkStripes.prepCells Generated.shrinkChips)
          Generated.shrinkHeight + ShrinkStripes.committedBlocks cells 21 - 1))
        Generated.shrink.batchPow) :=
  ⟨ShrinkStripes.frozen, fun cells h => ⟨ShrinkStripes.admitted cells h,
    ShrinkStripes.cells_le cells, ShrinkStripes.shrink_node cells h⟩⟩

/-! `committedBlocks` on small inputs: no cell commits no block, up to four blocks are kept, five
    blocks are rounded to eight, and `2^30` cells are 512 blocks, so 513 needs more cells than
    the verifier admits. -/
example : ShrinkStripes.committedBlocks 0 21 = 0 ∧ ShrinkStripes.committedBlocks 1 21 = 1 ∧
    ShrinkStripes.committedBlocks (4 * 2 ^ 21) 21 = 4 ∧
    ShrinkStripes.committedBlocks (4 * 2 ^ 21 + 1) 21 = 8 ∧
    ShrinkStripes.committedBlocks (2 ^ 30 - 1) 21 = 512 ∧
    ShrinkStripes.committedBlocks (2 ^ 30 + 1) 21 = 520 := by decide

/-- **The moves of ArkLib's WHIR spec, read off its paths.** For a chained shape `s` on Ziren's
    domains and the grinding bits of a configuration: on every path of the protocol spec of the
    block-order claims (`ScheduleBits.W`), the positions of the nodes and the bits of
    `ScheduleBits.checks` at the challenges are `SpecLayout.shapeMoves false s` in typed form
    (`SpecLayout.Move.entry`), and on every path of the sequential spec (`Seq.W`) they are
    `shapeMoves true s`. The typed form of a move is an ArkLib position with its type written
    from the numbers of the shape: the folding rounds, the committed word, the out-of-domain
    points and answers, the positions, the batching seed and the final message. -/
public theorem whir_spec_moves (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) (cfg : Config) (s : Shape) (h : s.Folded 24)
    (hc : s.Chained) :
    (∀ path : FreeM.Path (whirSpec (ScheduleBits.W En φ s h)),
      SpecMoves.moves oracleRoles (whirSpec (ScheduleBits.W En φ s h))
          (NodeBound.whirBits (ScheduleBits.W En φ s h) (ScheduleBits.schedBits cfg)
            (ScheduleBits.closeFoldBits cfg) cfg.finalPow) path =
        (SpecLayout.shapeMoves false s (ScheduleBits.schedBits cfg)
          (ScheduleBits.closeFoldBits cfg) cfg.finalPow).map
            (SpecLayout.Move.entry KoalaBear.Ext5)) ∧
    (∀ path : FreeM.Path (whirSpec (Seq.W En φ s h)),
      SpecMoves.moves oracleRoles (whirSpec (Seq.W En φ s h))
          (NodeBound.whirBits (Seq.W En φ s h) (ScheduleBits.schedBits cfg)
            (ScheduleBits.closeFoldBits cfg) cfg.finalPow) path =
        (SpecLayout.shapeMoves true s (ScheduleBits.schedBits cfg)
          (ScheduleBits.closeFoldBits cfg) cfg.finalPow).map
            (SpecLayout.Move.entry KoalaBear.Ext5)) :=
  ⟨SpecLayout.block_spec En φ cfg s h hc, SpecLayout.seq_spec En φ cfg s h hc⟩

/-- **The layout of a loaded schedule is computed from its configuration.** For every schedule
    that the recursive verifier loads from `cfg` at height `n`, `Layout.nodes` is the claims,
    `λ` with `batchPow` bits and the moves `SpecLayout.cfgMoves cfg n` under
    `SpecLayout.Move.nodes`. `cfgMoves` depends only on the configuration: the shape
    `shapeOf cfg n` and the proof-of-work widths in the order the verifier reads them. -/
public theorem whir_layout_of_config {cfg : Config} {n : ℕ} {p : ProofData E}
    {tr : Schedule E} {w : Parameters} (h : Loaded cfg n p tr w) (bs : List (List E)) :
    Layout.nodes bs tr w = [.claims bs.flatten.length, .batch cfg.batchPow] ++
      (SpecLayout.cfgMoves cfg n).flatMap SpecLayout.Move.nodes :=
  SpecLayout.loaded_nodes h bs

/-- **The generated configurations agree with the parameters of the claims.** For the core,
    shrink and compress configurations of `Generated/Schedules.lean` at their height:
    the shape is the one the Fiat–Shamir claims are stated for (`Grind.*.S`); `cfgMoves` is the
    move list of the block-order spec with the bits of the claims, the order of the pinned Ziren
    (PR #670); and the move list of the sequential spec, the order before that change, has the
    same challenges with the same bits in the same order and the same prover messages in the
    same order. -/
public theorem pinned_layout_agrees :
    (Schedules.shapeOf Generated.core Generated.coreHeight = Grind.Core.S ∧
      SpecLayout.Agrees Generated.core Generated.coreHeight) ∧
    (Schedules.shapeOf Generated.shrink Generated.shrinkHeight = Grind.Shrink.S ∧
      SpecLayout.Agrees Generated.shrink Generated.shrinkHeight) ∧
    (Schedules.shapeOf Generated.compress Generated.compressHeight = Grind.Compress.S ∧
      SpecLayout.Agrees Generated.compress Generated.compressHeight) :=
  ⟨⟨Grind.Core.S_eq, SpecLayout.core_moves⟩, ⟨Grind.Shrink.S_eq, SpecLayout.shrink_moves⟩,
    ⟨Grind.Compress.S_eq, SpecLayout.compress_moves⟩⟩

/-- **The pinned challenger order is an instance of ArkLib's block-order spec.** For a
    configuration at a height whose shape is the chained shape `s` and which agrees with the
    model: on every path of the block-order protocol spec of `s`, the moves with the grinding
    bits of the Fiat–Shamir claim are `cfgMoves cfg n` in typed form; and for every schedule
    loaded from the configuration, the extracted events with values erased are the claimed
    values, the check, draw and discarded sample of `λ`, and the events `Move.toks` of the same
    list `cfgMoves cfg n`, in order. `pinned_layout_agrees` supplies the hypotheses for core,
    shrink and compress. -/
public theorem whir_transcript_instance (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) {cfg : Config} {n : ℕ} (s : Shape)
    (hs : s.Folded 24) (hc : s.Chained) (heq : Schedules.shapeOf cfg n = s)
    (ha : SpecLayout.Agrees cfg n) {p : ProofData E} {tr : Schedule E} {w : Parameters}
    (h : Loaded cfg n p tr w) (bs : List (List E))
    (path : FreeM.Path (whirSpec (ScheduleBits.W En φ s hs))) :
    SpecMoves.moves oracleRoles (whirSpec (ScheduleBits.W En φ s hs))
        (NodeBound.whirBits (ScheduleBits.W En φ s hs) (ScheduleBits.schedBits cfg)
          (ScheduleBits.closeFoldBits cfg) cfg.finalPow) path =
      (SpecLayout.cfgMoves cfg n).map (SpecLayout.Move.entry KoalaBear.Ext5) ∧
    (events bs tr w).map Layout.tok =
      List.replicate bs.flatten.length Layout.Tok.msg ++ [.pow cfg.batchPow, .chal, .skip] ++
        (SpecLayout.cfgMoves cfg n).flatMap SpecTranscript.Move.toks :=
  SpecTranscript.instance_of_spec En φ s hs hc heq ha h bs path

/-- **Messages are absorbed before the challenges after them, and the calls are those of the
    events.** For a loaded schedule, the events of a move of the configuration come after the
    claims, `λ` and the events of all earlier moves and before those of all later moves. With
    five limbs per field element, the absorb and squeeze calls of the replay are
    `SpecTranscript.tokOps` of the events: five absorbs per field element, eight per root, five
    squeezes per sampled field element and for the discarded sample, one absorb and one squeeze
    for a proof-of-work check of positive bits and none for 0 bits, one squeeze per index. -/
public theorem whir_events_bound {cfg : Config} {n : ℕ} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) (bs : List (List E))
    (limbs : E → List Jagged.Base) (h5 : ∀ x, (limbs x).length = 5) :
    (∀ (pre post : List SpecLayout.Move) (c : SpecLayout.Move),
      SpecLayout.cfgMoves cfg n = pre ++ c :: post →
      (events bs tr w).map Layout.tok =
        (List.replicate bs.flatten.length Layout.Tok.msg ++ [.pow cfg.batchPow, .chal, .skip] ++
          pre.flatMap SpecTranscript.Move.toks) ++
        (SpecTranscript.Move.toks c ++ post.flatMap SpecTranscript.Move.toks)) ∧
    (((events bs tr w).flatMap (scalarize limbs)).map Scalar.request).map SpecTranscript.op =
      ((events bs tr w).map Layout.tok).flatMap SpecTranscript.tokOps :=
  ⟨fun pre post c hs => SpecTranscript.events_before h bs pre post c hs,
    SpecTranscript.events_ops limbs h5 _⟩

/-- **A sample is bound by the observations before it.** In the duplex of the replay, the
    element sampled directly after an observation is an output of the permutation
    applied to the state that holds the pending values and the observed one, and the outputs of
    a prefix of the calls are a prefix of the outputs of the whole run. -/
public theorem duplex_sample_bound {F : Type} [Field F] (π : Permute F) (s : Duplex F) :
    (∀ x : F, (runDuplex (hostStep π) s [.observe x, .sample]).2 =
      (refresh π ⟨s.lanes, s.pending ++ [x], []⟩).ready.head?.toList) ∧
    ∀ xs ys : List (Request F),
      (runDuplex (hostStep π) s xs).2 <+: (runDuplex (hostStep π) s (xs ++ ys)).2 :=
  ⟨SpecTranscript.observe_sample π s, SpecTranscript.outputs_prefix (hostStep π) s⟩

/-- **The bound in a sponge world, under the named premise.** `SpecTranscript.SpongeAsOracle`
    is the premise that a non-interactive verifier `VS` in a sponge world is knowledge sound
    whenever the random-oracle verifier is, with an additive loss. For the pinned schedules in
    block order and every `VS` that satisfies the premise against the Fiat–Shamir transform of
    the Ziren-side verifier with grinding: a prover within the budget `Q` of the sponge world
    outputs a statement without witness and a proof that `VS` accepts with probability at most
    `(Q + 37) · 2^-128 + loss Q` for core and shrink and `(Q + 38) · 2^-128 + loss Q` for
    compress. The premise is not proved and `VS` is not constructed here. -/
public theorem ziren_sponge_sound (h : Hashing KoalaBear.Ext5) :
    SpecTranscript.SpongeSound h Generated.core Grind.Core.cert Grind.Core.S Grind.Core.hF 37 ∧
      SpecTranscript.SpongeSound h Generated.shrink Grind.Shrink.cert Grind.Shrink.S
        Grind.Shrink.hF 37 ∧
      SpecTranscript.SpongeSound h Generated.compress Grind.Compress.cert Grind.Compress.S
        Grind.Compress.hF 38 :=
  ⟨SpecTranscript.core h, SpecTranscript.shrink h, SpecTranscript.compress h⟩

/-! The premise is satisfiable: a verifier satisfies it against itself with loss 0. -/
example {ι StmtIn StmtOut ProofType WitIn DecodedWit : Type} {ambient : OracleSpec ι}
    (V : NARG.Verifier ambient StmtIn ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (inRel : Set (StmtIn × WitIn)) (outRel : Set (StmtOut × DecodedWit)) :
    SpecTranscript.SpongeAsOracle V world counts V world counts inRel outRel (fun _ => 0) :=
  SpecTranscript.SpongeAsOracle.refl V world counts inRel outRel

end Formal
