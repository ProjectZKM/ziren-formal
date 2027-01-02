module

public import ArkLib.ProofSystem.Whir.Instances.ACFY24
public import ArkLib.Interactive.FiatShamir.Grind

/-!
# Fiat–Shamir with grinding for the WHIR verifier

ArkLib proves the grinding reduction in `ArkLib/Interactive/FiatShamir/Grind.lean`. In
`p.withGrinding g Nonce` the prover sends a nonce before each challenge node `c`. The random
oracle answers with a proof-of-work word and the challenge, and the verifier rejects any word
that fails `(g c).pass`. The random oracle is ArkLib's cached oracle `world.prod (.cached _)`,
so lazy sampling is part of ArkLib's model and proof, not an extra hypothesis. Its theorem
`Verifier.fiatShamir_knowledgeSoundness_withGrinding` turns round-by-round knowledge soundness
with node errors `ε c` into knowledge soundness of the Fiat–Shamir transform. The error at budget
`Q` is `(Q + k) · e`, where `ε c · Pr[(g c).pass w] ≤ e` at every node and every path has at most
`k` challenges.

`whir_fiatShamir_grinding` composes this with ArkLib's generic WHIR theorem for any `WhirSpec`,
including the interleaved Ziren spec of `Interleaved.lean`. `powWord_pass_le` gives the pass
probability `2 ^ -b` of a `b`-bit check.
-/

@[expose] public section

open Whir Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor FreeM
open scoped ENNReal

namespace Composition.Ziren.Ark.Grinding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
  {D : FinDomain} {k n A : ℕ} {C : EvaluableCode F n D.carrier}

/-- **Fiat–Shamir knowledge soundness of WHIR with grinding.** Let `W` satisfy ArkLib's WHIR
    security hypotheses, `g` give the grinding check at each challenge node of the plain
    protocol, and `e` bound every node error `whirRbrError` times the pass probability. Then the
    Fiat–Shamir transform of the plain WHIR verifier with grinding is knowledge sound with error
    `(Q + whirChallenges W) · e` at every query budget `Q`. -/
theorem whir_fiatShamir_grinding (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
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
      (Path ((whirSpec W).toPlain.withGrinding g Nonce))) → Type}
    (Dec : ExtractInput F D k n → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (Path ((whirSpec W).toPlain.withGrinding g Nonce)))
      (roles := plainRoles) (ProverOut := ProverOut) (ExtractOutput W) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n ×
      ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding g Nonce))) → Prop)
    [DecidablePred counts] (hcounts : ∀ key, counts (.inr (.inr key))) (e : ℝ≥0∞)
    (hε : ∀ c, whirRbrError W P es c.erase * Pr{let w ← $ᵗ (g c).Word}[(g c).pass w = true] ≤ e) :
    NARG.Verifier.knowledgeSoundness
      ((oracleVerifier (whir W)).toPlain.withGrinding g Nonce).fiatShamir
      (world.prod (.cached _)) counts (whirInRel C k A)
      (whirOutRel W.close.terminalMode) Dec (fun q => (q + whirChallenges W : ℕ) * e) :=
  (oracleVerifier (whir W)).toPlain.fiatShamir_knowledgeSoundness_withGrinding world counts Dec
    (toPlain_rbrKnowledgeSoundness _ world (whir_rbrKnowledgeSoundness W P es hsec)) hcounts hε
    (fun path => (OracleProtocolSpec.card_challengeNodesOn_pathOfPlain _ path).trans_le
      (card_challengeNodesOn_le_whirChallenges W _))

/-- The `b`-bit check passes a uniform word with probability at most `2 ^ -b`. -/
theorem powWord_pass_le (b : ℕ) :
    Pr{let w ← $ᵗ (GrindingCheck.powWord b).Word}[(GrindingCheck.powWord b).pass w = true] ≤
      ((2 : ℝ≥0∞) ^ b)⁻¹ :=
  GrindingCheck.prEvent_powWord_pass_le le_rfl

end Composition.Ziren.Ark.Grinding
