module

public import Composition.Ziren.Ark.ZirenVerifier

/-!
# The Ziren-side verifier bound as a bound on acceptance

`ZirenVerifier.Sound` bounds the probability that the prover's statement has no witness and the
verifier "accepts with a valid output": the verifier returns an output statement, the decoder
`Dec` returns an output witness, and the pair is in `whirOutRel` of the terminal mode. For
Ziren's schedules the terminal mode is `.direct`, where `whirOutRel` is every pair. With ArkLib's
unit decoder, which returns the witness `()` on every accepted run, a valid output is then plain
acceptance (`Extractor.OutputDecoder.unit_judgement_valid_univ_iff`).

* `AcceptSound`: the statement of `ZirenVerifier.Sound` with the event "the statement has no
  witness and the verifier accepts".
* `acceptSound_of_sound`: `Sound` gives `AcceptSound` when the terminal mode is `.direct`.
* `core`, `shrink`, `compress`: the three pinned schedules.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Whir
open Whir Whir.ACFY24 Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor
open FreeM MeasureTheory
open Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved Composition.Ziren.Ark.Eval
  Composition.Ziren.Ark.Single Composition.Ziren.Ark.NodeBound Composition.Ziren.Ark.IGood
  Composition.Ziren.Ark.ScheduleBits Composition.Ziren.Ark.ZirenVerifier
open scoped ENNReal

namespace Composition.Ziren.Ark.ZirenAccept

variable (h : Hashing KoalaBear.Ext5)

/-- **Acceptance of a statement without witness.** For every nonce type, oracle world and query
    count of ArkLib's theorem, every query budget `Q` and every prover within it: the probability
    that the prover's statement has no witness for `whirInRel` and the Fiat–Shamir transform of
    the Ziren-side verifier with Ziren's grinding bits accepts is at most `(Q + kk) · 2^-128`. -/
def AcceptSound (cfg : Spec.Ziren.Whir.Config) (cert : Word → ℕ × ℕ) (s : Shape) (hs : s.Folded 24)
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
          z.2.2.2.isSome} ≤
        (Q + kk : ℕ) * ((2 : ℝ≥0∞) ^ 128)⁻¹

/-- `Sound` with the unit decoder gives `AcceptSound` when the terminal mode is `.direct`. -/
theorem acceptSound_of_sound (cfg : Spec.Ziren.Whir.Config) (cert : Word → ℕ × ℕ) (s : Shape)
    (hs : s.Folded 24) (kk : ℕ)
    (mode : (W monomialEncoder h.cast s hs).close.terminalMode = .direct)
    (hS : ZirenVerifier.Sound h cfg cert s hs kk) : AcceptSound h cfg cert s hs kk := by
  intro _ Nonce _ _ _ world _ ProverOut counts _ hcounts Q adv
  refine le_trans (measure_mono ?_) (hS Nonce world (fun _ => Extractor.OutputDecoder.unit)
    counts hcounts Q adv)
  rintro z ⟨hw, hacc⟩
  refine ⟨hw, ?_⟩
  rw [mode]
  exact (Extractor.OutputDecoder.unit_judgement_valid_univ_iff z.2).mpr hacc

/-- **Core**: `(Q + 37) · 2^-128`. -/
theorem core : AcceptSound h Generated.core Grind.Core.cert Grind.Core.S Grind.Core.hF 37 :=
  acceptSound_of_sound h _ _ _ _ _ rfl (ZirenVerifier.core h)

/-- **Shrink**: `(Q + 37) · 2^-128`. -/
theorem shrink :
    AcceptSound h Generated.shrink Grind.Shrink.cert Grind.Shrink.S Grind.Shrink.hF 37 :=
  acceptSound_of_sound h _ _ _ _ _ rfl (ZirenVerifier.shrink h)

/-- **Compress** (block order): `(Q + 38) · 2^-128`. -/
theorem compress :
    AcceptSound h Generated.compress Grind.Compress.cert Grind.Compress.S Grind.Compress.hF 38 :=
  acceptSound_of_sound h _ _ _ _ _ rfl (ZirenVerifier.compress h)

end Composition.Ziren.Ark.ZirenAccept
