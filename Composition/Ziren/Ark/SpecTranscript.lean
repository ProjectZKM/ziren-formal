module

public import Composition.Ziren.Ark.SpecLayout
public import Composition.Ziren.Ark.ZirenVerifier

/-!
# The duplex transcript as an instance of ArkLib's protocol spec, and the sponge premise

The pinned verifier derives its challenges from a Poseidon2 duplex challenger. Its order of
calls is the extracted event list `Spec.Ziren.Whir.events` (`Formal.whir_event_order`), and the
verified replay `Formal.whir_transcript` runs that list through the duplex. ArkLib's
Fiat–Shamir theorem is stated for a random oracle keyed by the statement and the prover
messages before a challenge.

**The map.** A move of the spec (`SpecLayout.Move`, typed by `Move.entry`) is sent to layout
nodes by `Move.nodes`, a node to Ziren's events by `Layout.expand`, and an event to calls of
the challenger by `Tok.ops`:

| event | calls |
|---|---|
| a field element absorbed | 5 absorbs |
| a Merkle root absorbed | 8 absorbs |
| a field element sampled, or the discarded sample | 5 squeezes |
| a proof-of-work check of `b > 0` bits | 1 absorb (the witness), 1 squeeze |
| a proof-of-work check of 0 bits | none |
| one query index | 1 squeeze |

* `loaded_events`: for a schedule loaded from `cfg` at height `n`, the events are the claims,
  the `λ` node and then `Move.toks` of `SpecLayout.cfgMoves cfg n`, in order. With
  `SpecLayout.block_spec` and `SpecLayout.core_moves` (and the other two) this makes the pinned
  order an instance of the block-order spec: the same moves in the same order.
* `events_before`: the events of a move come after the events of every earlier move, so every
  prover message that the spec puts before a challenge is absorbed before that challenge is
  squeezed.
* `events_ops`: the calls of the challenger, with values erased, are `Tok.ops` of the events.
* `observe_sample`: in the duplex, the element sampled directly after an observation is read
  from a permutation output computed after the observed value entered the state. No output
  computed before an observation is returned after it. `outputs_prefix`: the outputs of a
  prefix of the calls do not depend on the calls after it.

**The premise.** `SpongeAsOracle` names the cryptographic assumption that is left: a
non-interactive verifier `VS` in a sponge model is knowledge sound whenever the random-oracle
verifier `VO` is, with an additive loss. `sponge_false_accept` and `SpongeSound` carry the
bound of `ZirenVerifier.Sound` to such a `VS`. Nothing here constructs `VS` from the extracted
circuit or proves the premise. See `docs/pcs-soundness.md`, section 16.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged
open Whir Whir.ACFY24 Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor
open FreeM MeasureTheory
open Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved Composition.Ziren.Ark.NodeBound
  Composition.Ziren.Ark.IGood Composition.Ziren.Ark.ScheduleBits Composition.Ziren.Ark.Layout
  Composition.Ziren.Ark.SpecLayout Composition.Ziren.Ark.ZirenVerifier
open scoped ENNReal

namespace Composition.Ziren.Ark.SpecTranscript

/-! ## Events and challenger calls -/

/-- A call of the duplex challenger with its value erased. -/
inductive Op where
  | absorb
  | squeeze
  deriving DecidableEq, Repr

/-- Erase the value of a request. -/
def op : Request Base → Op
  | .observe _ => .absorb
  | .sample => .squeeze

/-- **The calls of an event.** -/
def tokOps : Tok → List Op
  | .msg => List.replicate 5 .absorb
  | .commit => List.replicate 8 .absorb
  | .chal => List.replicate 5 .squeeze
  | .skip => List.replicate 5 .squeeze
  | .pow b => if b = 0 then [] else [.absorb, .squeeze]
  | .index => [.squeeze]

variable {E : Type}

theorem scalar_ops (limbs : E → List Base) (h5 : ∀ x, (limbs x).length = 5) (e : Event E) :
    ((scalarize limbs e).map Scalar.request).map op = tokOps (tok e) := by
  cases e with
  | absorb x =>
    simp only [scalarize, tok, tokOps, List.map_map, ← h5 x]
    exact List.eq_replicate_iff.2 ⟨by simp, by simp [Scalar.request, op]⟩
  | root d =>
    simp only [scalarize, tok, tokOps, List.map_map]
    exact List.eq_replicate_iff.2 ⟨by simp, by simp [Scalar.request, op]⟩
  | draw x =>
    simp only [scalarize, tok, tokOps, List.map_map, ← h5 x]
    exact List.eq_replicate_iff.2 ⟨by simp, by simp [Scalar.request, op]⟩
  | discard => simp [scalarize, tok, tokOps, Scalar.request, op]
  | work w =>
    simp only [scalarize, tok, tokOps]
    split <;> simp [Scalar.request, op]
  | bits bs => simp [scalarize, tok, tokOps, Scalar.request, op]

/-- **The calls of the challenger are those of the events.** For an encoding of five limbs per
    field element, the absorb and squeeze calls of the replay, with values erased, are
    `tokOps` of the events in order. -/
theorem events_ops (limbs : E → List Base) (h5 : ∀ x, (limbs x).length = 5)
    (es : List (Event E)) :
    ((es.flatMap (scalarize limbs)).map Scalar.request).map op = (es.map tok).flatMap tokOps := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, ih, scalar_ops limbs h5 e]

/-- The events of a move: its layout nodes under `Layout.expand`. -/
def Move.toks (m : Move) : List Tok := m.nodes.flatMap expand

/-- **The pinned order is computed from the configuration.** For a schedule loaded from `cfg`
    at height `n`, the events with values erased are the claimed values, the check, the draw
    and the discarded sample of `λ`, and then the events of the moves `cfgMoves cfg n`. -/
theorem loaded_events {cfg : Config} {n : ℕ} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) (bs : List (List E)) :
    (events bs tr w).map tok =
      List.replicate bs.flatten.length Tok.msg ++ [.pow cfg.batchPow, .chal, .skip] ++
        (cfgMoves cfg n).flatMap Move.toks := by
  rw [events_tok, loaded_nodes h]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, expand, List.append_nil,
    List.flatMap_assoc]
  rfl

/-- **Messages are absorbed before the challenges after them.** If `c` is a move of the
    configuration, with the moves `pre` before it and `post` after it, then the events of `c`
    come after the claims, `λ` and all events of `pre`, and before all events of `post`. -/
theorem events_before {cfg : Config} {n : ℕ} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) (bs : List (List E)) (pre post : List Move)
    (c : Move) (hs : cfgMoves cfg n = pre ++ c :: post) :
    (events bs tr w).map tok =
      (List.replicate bs.flatten.length Tok.msg ++ [.pow cfg.batchPow, .chal, .skip] ++
        pre.flatMap Move.toks) ++ (Move.toks c ++ post.flatMap Move.toks) := by
  rw [loaded_events h, hs]
  simp [List.append_assoc]

/-- **The pinned order is an instance of the block-order spec.** Let `cfg` at height `n` have
    the chained shape `s` and agree with the model (`SpecLayout.Agrees`, proved for the three
    generated configurations). Then on every path of the block-order protocol spec of `s`, the
    moves with the grinding bits of the Fiat–Shamir claim are `cfgMoves cfg n` in typed form,
    and the events of every schedule loaded from `cfg` are the claims, `λ` and the events of
    the same list `cfgMoves cfg n`. -/
theorem instance_of_spec (En : Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) {cfg : Config} {n : ℕ} (s : Shape)
    (hs : s.Folded 24) (hc : s.Chained) (heq : Schedules.shapeOf cfg n = s)
    (ha : Agrees cfg n) {p : ProofData E} {tr : Schedule E} {w : Parameters}
    (h : Loaded cfg n p tr w) (bs : List (List E))
    (path : Path (whirSpec (ScheduleBits.W En φ s hs))) :
    SpecMoves.moves oracleRoles (whirSpec (ScheduleBits.W En φ s hs))
        (whirBits (ScheduleBits.W En φ s hs) (schedBits cfg) (closeFoldBits cfg) cfg.finalPow)
        path =
      (cfgMoves cfg n).map (Move.entry KoalaBear.Ext5) ∧
    (events bs tr w).map tok =
      List.replicate bs.flatten.length Tok.msg ++ [.pow cfg.batchPow, .chal, .skip] ++
        (cfgMoves cfg n).flatMap Move.toks :=
  ⟨by rw [block_spec En φ cfg s hs hc path, ha.1, schedMoves, heq], loaded_events h bs⟩

/-! ## The duplex -/

section Duplex

variable {F : Type} [Field F]

omit [Field F] in
/-- Running the duplex on a concatenation is running it on the parts. -/
theorem run_append (step : Duplex F → Request F → Duplex F × Option F) (s : Duplex F)
    (xs ys : List (Request F)) :
    runDuplex step s (xs ++ ys) =
      ((runDuplex step (runDuplex step s xs).1 ys).1,
        (runDuplex step s xs).2 ++ (runDuplex step (runDuplex step s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, runDuplex, ih, List.append_assoc]

omit [Field F] in
/-- **The outputs of a prefix do not depend on later calls.** -/
theorem outputs_prefix (step : Duplex F → Request F → Duplex F × Option F) (s : Duplex F)
    (xs ys : List (Request F)) :
    (runDuplex step s xs).2 <+: (runDuplex step s (xs ++ ys)).2 := by
  rw [run_append]
  exact List.prefix_append _ _

theorem refresh_ready (π : Permute F) (s : Duplex F) : (refresh π s).ready.length = 8 := by
  simp [refresh]

/-- **A sample after an observation is bound by it.** The element sampled directly after
    `observe x` is an output of the permutation applied to the state that holds the
    pending values and `x`. -/
theorem observe_sample (π : Permute F) (s : Duplex F) (x : F) :
    (runDuplex (hostStep π) s [.observe x, .sample]).2 =
      (refresh π ⟨s.lanes, s.pending ++ [x], []⟩).ready.head?.toList := by
  have hne : (refresh π ⟨s.lanes, s.pending ++ [x], []⟩).ready.isEmpty = false := by
    have := refresh_ready π ⟨s.lanes, s.pending ++ [x], []⟩
    cases hr : (refresh π ⟨s.lanes, s.pending ++ [x], []⟩).ready with
    | nil => rw [hr] at this; simp at this
    | cons _ _ => rfl
  by_cases h8 : (s.pending ++ [x]).length = 8
  · have hp : (refresh π ⟨s.lanes, s.pending ++ [x], []⟩).pending.isEmpty = true := rfl
    simp [runDuplex, hostStep, h8, hne, hp]
  · have h7 : ¬ s.pending.length = 7 := by simpa using h8
    simp [runDuplex, hostStep, h7]

end Duplex

/-! ## The premise -/

section Premise

variable {ιO ιS StmtIn StmtOut ProofO ProofS WitIn DecodedWit : Type}
  {ambientO : OracleSpec ιO} {ambientS : OracleSpec ιS}

/-- **Premise: the duplex sponge behaves as the random oracle.** `VO` is a non-interactive
    verifier in a random-oracle world and `VS` one in a sponge world, for the same statements
    and relations. The premise says: whenever `VO` is knowledge sound with error `err` for
    every decoder, `VS` is knowledge sound with error `err Q + loss Q` for every decoder.

    It is an assumption. For a duplex sponge over an ideal permutation, a static protocol and a
    rate-aligned codec, ArkLib proves a statement of this form
    (`Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWithExtractor`, loss
    `(Q + L)² / |U|^C + Q · bias.max + bias.total`). For the Poseidon2 permutation it is the
    usual idealization. -/
def SpongeAsOracle (VO : NARG.Verifier ambientO StmtIn ProofO StmtOut)
    (worldO : StatefulOracle unifSpec ambientO) (countsO : ℕ ⊕ ιO → Prop)
    [DecidablePred countsO] (VS : NARG.Verifier ambientS StmtIn ProofS StmtOut)
    (worldS : StatefulOracle unifSpec ambientS) (countsS : ℕ ⊕ ιS → Prop)
    [DecidablePred countsS] (inRel : Set (StmtIn × WitIn)) (outRel : Set (StmtOut × DecodedWit))
    (loss : ℕ → ℝ≥0∞) : Prop :=
  ∀ err : ℕ → ℝ≥0∞,
    (∀ (ProverOut : Transcript (ProtocolSpec.narg ProofO) → Type)
      (Dec : StmtIn → Extractor.OutputDecoder (protocol := ProtocolSpec.narg ProofO)
        (roles := plainRoles) (ProverOut := ProverOut) StmtOut DecodedWit),
      NARG.Verifier.knowledgeSoundness VO worldO countsO inRel outRel Dec err) →
    ∀ (ProverOut : Transcript (ProtocolSpec.narg ProofS) → Type)
      (Dec : StmtIn → Extractor.OutputDecoder (protocol := ProtocolSpec.narg ProofS)
        (roles := plainRoles) (ProverOut := ProverOut) StmtOut DecodedWit),
      NARG.Verifier.knowledgeSoundness VS worldS countsS inRel outRel Dec
        (fun Q => err Q + loss Q)

/-- The premise is satisfiable: a verifier satisfies it against itself with no loss. -/
theorem SpongeAsOracle.refl (V : NARG.Verifier ambientO StmtIn ProofO StmtOut)
    (world : StatefulOracle unifSpec ambientO) (counts : ℕ ⊕ ιO → Prop) [DecidablePred counts]
    (inRel : Set (StmtIn × WitIn)) (outRel : Set (StmtOut × DecodedWit)) :
    SpongeAsOracle V world counts V world counts inRel outRel (fun _ => 0) := by
  intro err hO ProverOut Dec
  simpa using hO ProverOut Dec

/-- **False acceptance in the sponge world, under the premise.** If the random-oracle verifier
    is knowledge sound with error `err`, then for every prover within the budget `Q` in the
    sponge world, the probability that its statement has no witness and `VS` accepts with a
    valid output is at most `err Q + loss Q`. -/
theorem sponge_false_accept (VO : NARG.Verifier ambientO StmtIn ProofO StmtOut)
    (worldO : StatefulOracle unifSpec ambientO) (countsO : ℕ ⊕ ιO → Prop)
    [DecidablePred countsO] (VS : NARG.Verifier ambientS StmtIn ProofS StmtOut)
    (worldS : StatefulOracle unifSpec ambientS) (countsS : ℕ ⊕ ιS → Prop)
    [DecidablePred countsS] (inRel : Set (StmtIn × WitIn)) (outRel : Set (StmtOut × DecodedWit))
    (loss : ℕ → ℝ≥0∞)
    (premise : SpongeAsOracle VO worldO countsO VS worldS countsS inRel outRel loss)
    (err : ℕ → ℝ≥0∞)
    (hO : ∀ (ProverOut : Transcript (ProtocolSpec.narg ProofO) → Type)
      (Dec : StmtIn → Extractor.OutputDecoder (protocol := ProtocolSpec.narg ProofO)
        (roles := plainRoles) (ProverOut := ProverOut) StmtOut DecodedWit),
      NARG.Verifier.knowledgeSoundness VO worldO countsO inRel outRel Dec err)
    {ProverOut : Transcript (ProtocolSpec.narg ProofS) → Type}
    (Dec : StmtIn → Extractor.OutputDecoder (protocol := ProtocolSpec.narg ProofS)
      (roles := plainRoles) (ProverOut := ProverOut) StmtOut DecodedWit) (Q : ℕ)
    (adv : NARG.BoundedProver ambientS StmtIn ProofS ProverOut countsS Q) :
    (VS.adaptiveModelOn worldS (fun a : NARG.BoundedProver ambientS StmtIn ProofS ProverOut
        countsS Q => a.val)).outcome adv
      {z | (¬ ∃ wit, (z.1, wit) ∈ inRel) ∧ ((Dec z.1).judgement).valid outRel z.2} ≤
      err Q + loss Q :=
  BatchSound.narg_false_accept VS worldS countsS inRel outRel Dec _
    (premise err hO ProverOut Dec) Q adv

end Premise

section Schedule

variable (h : Hashing KoalaBear.Ext5)

/-- **The probability statement for a schedule in a sponge world, under the premise.** For
    every nonce type, oracle world and query count of ArkLib's theorem, and every
    non-interactive verifier `VS` in a sponge world that satisfies `SpongeAsOracle` against the
    Fiat–Shamir transform of `zirenV` with Ziren's grinding bits, with loss `loss`: for every
    budget `Q` and every prover within it in the sponge world, the probability that the
    prover's statement has no witness and `VS` accepts with a valid output is at most
    `(Q + kk) · 2^-128 + loss Q`. -/
def SpongeSound (cfg : Spec.Ziren.Whir.Config) (cert : Word → ℕ × ℕ) (s : Shape)
    (hs : s.Folded 24) (kk : ℕ) : Prop :=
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
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput KoalaBear.Ext5
      ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain h.cast) s hs).2.2.1)⟩
      (toIParams (GenOrder.zirenDomain h.cast) s hs).1
      (toIParams (GenOrder.zirenDomain h.cast) s hs).2.1 ×
      ChallengeNode plainRoles
        ((whirSpec (W monomialEncoder h.cast s hs)).toPlain.withGrinding
          (checks monomialEncoder h.cast cfg s hs) Nonce))) → Prop)
    [DecidablePred counts], (∀ key, counts (.inr (.inr key))) →
    ∀ {ιS ProofS : Type} {ambientS : OracleSpec ιS}
      (VS : NARG.Verifier ambientS (ExtractInput KoalaBear.Ext5
        ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain h.cast) s hs).2.2.1)⟩
        (toIParams (GenOrder.zirenDomain h.cast) s hs).1
        (toIParams (GenOrder.zirenDomain h.cast) s hs).2.1) ProofS
        (ExtractOutput (W monomialEncoder h.cast s hs)))
      (worldS : StatefulOracle unifSpec ambientS) (countsS : ℕ ⊕ ιS → Prop)
      [DecidablePred countsS] (loss : ℕ → ℝ≥0∞),
      SpongeAsOracle
        ((zirenV h GenOrder.gen (GenOrder.zirenP h.cast s hs)).withGrinding
          (checks monomialEncoder h.cast cfg s hs) Nonce).fiatShamir
        (world.prod (.cached _)) counts VS worldS countsS
        (whirInRel (icode monomialEncoder (GenOrder.zirenP h.cast s hs).domain _) _
          (toICert (GenOrder.zirenDomain h.cast) cert s hs).thr)
        (whirOutRel (W monomialEncoder h.cast s hs).close.terminalMode) loss →
      ∀ {ProverOut : Transcript (ProtocolSpec.narg ProofS) → Type}
        (Dec : ExtractInput KoalaBear.Ext5
          ⟨Fin (2 ^ (toIParams (GenOrder.zirenDomain h.cast) s hs).2.2.1)⟩
          (toIParams (GenOrder.zirenDomain h.cast) s hs).1
          (toIParams (GenOrder.zirenDomain h.cast) s hs).2.1 →
          Extractor.OutputDecoder (protocol := ProtocolSpec.narg ProofS) (roles := plainRoles)
            (ProverOut := ProverOut) (ExtractOutput (W monomialEncoder h.cast s hs)) Unit)
        (Q : ℕ) (adv : NARG.BoundedProver ambientS _ ProofS ProverOut countsS Q),
        (VS.adaptiveModelOn worldS (fun a : NARG.BoundedProver ambientS _ ProofS ProverOut
            countsS Q => a.val)).outcome adv
          {z | (¬ ∃ wit, (z.1, wit) ∈ whirInRel
              (icode monomialEncoder (GenOrder.zirenP h.cast s hs).domain _) _
              (toICert (GenOrder.zirenDomain h.cast) cert s hs).thr) ∧
            ((Dec z.1).judgement).valid
              (whirOutRel (W monomialEncoder h.cast s hs).close.terminalMode) z.2} ≤
          (Q + kk : ℕ) * ((2 : ℝ≥0∞) ^ 128)⁻¹ + loss Q

/-- **The sponge-world statement from the conditions of the Fiat–Shamir claim.** The hypotheses
    are those of `ZirenVerifier.sound`. -/
theorem sponge_sound (cfg : Spec.Ziren.Whir.Config) (cert : Word → ℕ × ℕ) (fold : Word → ℝ)
    (hf0 : ∀ w, 0 ≤ fold w) (s : Shape) (hs : s.Folded 24) (hc : s.Chained) (hfit : s.Fits)
    (hsam : s.Sampled) (ok : Certified cert s)
    (hfold : ∀ w ∈ s.words, acfy24FoldBound (Fintype.card KoalaBear.Ext5) (2 ^ w.folded)
      (2 ^ w.code - 1) (cert w).1 ≤ ENNReal.ofReal (fold w))
    (hgood : ShapeGood (Fintype.card KoalaBear.Ext5) cert fold s (schedBits cfg)
      (closeFoldBits cfg) cfg.finalPow) (kk : ℕ)
    (hk : whirChallenges (W monomialEncoder h.cast s hs) = kk) :
    SpongeSound h cfg cert s hs kk := by
  intro _ Nonce _ _ _ world _ counts _ hcounts ιS ProofS ambientS VS worldS countsS _ loss
    premise ProverOut Dec Q adv
  refine sponge_false_accept _ _ _ VS worldS countsS _ _ loss premise
    (fun q => (q + kk : ℕ) * ((2 : ℝ≥0∞) ^ 128)⁻¹) (fun ProverOut' Dec' => ?_) Dec Q adv
  have := restrict_fiatShamir_grinding (W monomialEncoder h.cast s hs) _ _
    (whirSecurity monomialEncoder _ _ (toICert_secure _ cert s hs hc hfit hsam ok))
    (Accepts h GenOrder.gen (GenOrder.zirenP h.cast s hs)) _ Nonce world Dec' counts hcounts
    ((2 : ℝ≥0∞) ^ 128)⁻¹
    (fun c => (mul_le_mul_right (Grinding.powWord_pass_le _) _).trans
      (whir_node_good _ _ _ (schedBits cfg) (closeFoldBits cfg) cfg.finalPow
        (iGood_whirGood monomialEncoder _ _ _ _ _
          (holds_of_shapeGood _ cert fold hf0 s hs _ _ _ hc hfold hgood)) c.erase))
  rwa [hk] at this

/-- **Core** under the premise: `(Q + 37) · 2^-128 + loss Q`. -/
theorem core : SpongeSound h Generated.core Grind.Core.cert Grind.Core.S Grind.Core.hF 37 :=
  sponge_sound h _ _ _ Grind.Core.fold_nonneg _ _ (by decide) (by decide) (by decide)
    Grind.Core.certified Grind.Core.hfold Grind.Core.good 37
    (Grind.Core.challenges monomialEncoder h.cast)

/-- **Shrink** under the premise: `(Q + 37) · 2^-128 + loss Q`. -/
theorem shrink :
    SpongeSound h Generated.shrink Grind.Shrink.cert Grind.Shrink.S Grind.Shrink.hF 37 :=
  sponge_sound h _ _ _ Grind.Shrink.fold_nonneg _ _ (by decide) (by decide) (by decide)
    Grind.Shrink.certified Grind.Shrink.hfold Grind.Shrink.good 37
    (Grind.Shrink.challenges monomialEncoder h.cast)

/-- **Compress** (block order) under the premise: `(Q + 38) · 2^-128 + loss Q`. -/
theorem compress :
    SpongeSound h Generated.compress Grind.Compress.cert Grind.Compress.S Grind.Compress.hF 38 :=
  sponge_sound h _ _ _ Grind.Compress.fold_nonneg _ _ (by decide) (by decide) (by decide)
    Grind.Compress.certified Grind.Compress.hfold Grind.Compress.good 38
    (Grind.Compress.challenges monomialEncoder h.cast)

end Schedule

end Composition.Ziren.Ark.SpecTranscript
