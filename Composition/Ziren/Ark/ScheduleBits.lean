module

public import Composition.Ziren.Ark.IGood
public import Composition.Ziren.Ark.GenOrder

/-!
# Ziren's grinding bits on the WHIR challenge nodes

`schedBits cfg` gives level `i` the bits of Ziren's round `i`. A folding round gets
`foldPow`, the queries get `queryPow`, and the closing stage gets the last round's `foldPow`
with `finalPow` at the final queries. Ziren lists `foldPow` in execution order and ArkLib's loop
counts down, so ArkLib's round `j` of a `k`-round level gets `foldPow[k - 1 - j]`. OOD samples
and batching seeds get 0 bits. The initial batching grinding (`batchPow`) is outside this model.

`ziren_fiatShamir_grinding` is the Fiat–Shamir theorem with these bits on Ziren's domains, with
error `(Q + whirChallenges W) · 2^-128`, given the stage conditions `ShapeGood`.
-/

@[expose] public section

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp
  OracleSpec PFunctor CompPoly Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved
  Composition.Ziren.Ark.NodeBound Composition.Ziren.Ark.IGood Spec.Ziren.Whir
open scoped ENNReal

namespace Composition.Ziren.Ark.ScheduleBits

/-- The fold bits of a round, indexed by ArkLib's round. -/
def foldBits (r : RoundParams) (j : ℕ) : ℕ := r.foldPow.getD (r.fold - 1 - j) 0

/-- Level `i` gets Ziren's round `i`. -/
def schedBits (cfg : Config) : LevelBitsSeq := fun i =>
  let r := cfg.rounds.getD i ⟨0, [], 0, 0, 0, 0⟩
  (foldBits r, r.queryPow)

/-- The closing stage gets the last round's fold bits. -/
def closeFoldBits (cfg : Config) : ℕ → ℕ :=
  foldBits (cfg.rounds.getLast?.getD ⟨0, [], 0, 0, 0, 0⟩)

variable (En : Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5)

/-- The WHIR spec of a shape on Ziren's domains. -/
noncomputable abbrev W (s : Shape) (h : s.Folded 24) := whirSpec' En (GenOrder.zirenP φ s h)

/-- The grinding checks of a schedule. -/
noncomputable abbrev checks (cfg : Config) (s : Shape) (h : s.Folded 24) :
    ChallengeNode plainRoles (whirSpec (W En φ s h)).toPlain → GrindingCheck :=
  fun c => GrindingCheck.powWord
    (whirBits (W En φ s h) (schedBits cfg) (closeFoldBits cfg) cfg.finalPow c.erase)

/-- **Fiat–Shamir knowledge soundness with Ziren's grinding** on Ziren's domains. -/
theorem ziren_fiatShamir_grinding (cfg : Config) (cert : Word → ℕ × ℕ) (fold : Word → ℝ)
    (hf0 : ∀ w, 0 ≤ fold w) (s : Shape) (h : s.Folded 24) (hc : s.Chained) (hfit : s.Fits)
    (hs : s.Sampled) (ok : Certified cert s)
    (hfold : ∀ w ∈ s.words, acfy24FoldBound (Fintype.card KoalaBear.Ext5) (2 ^ w.folded)
      (2 ^ w.code - 1) (cert w).1 ≤ ENNReal.ofReal (fold w))
    (hgood : ShapeGood (Fintype.card KoalaBear.Ext5) cert fold s (schedBits cfg)
      (closeFoldBits cfg) cfg.finalPow)
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec (W En φ s h)).toPlain c)]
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
    [DecidablePred counts] (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness
      ((oracleVerifier (whir (W En φ s h))).toPlain.withGrinding
        (checks En φ cfg s h) Nonce).fiatShamir
      (world.prod (.cached _)) counts
      (whirInRel (icode En (GenOrder.zirenP φ s h).domain _)
        _ (toICert (GenOrder.zirenDomain φ) cert s h).thr)
      (whirOutRel (W En φ s h).close.terminalMode) Dec
      (fun q => (q + whirChallenges (W En φ s h) : ℕ) * ((2 : ℝ≥0∞) ^ 128)⁻¹) :=
  whir_fiatShamir_nodeBits _ _ _
    (whirSecurity En _ _ (toICert_secure _ cert s h hc hfit hs ok)) _ _ _
    (iGood_whirGood En _ _ _ _ _
      (holds_of_shapeGood _ cert fold hf0 s h _ _ _ hc hfold hgood))
    Nonce world Dec counts hcounts

/-- **The per-schedule Fiat–Shamir claim.** The WHIR spec of `s` on Ziren's domains has `k`
    challenges on every path, and its Fiat–Shamir transform with Ziren's grinding bits is knowledge
    sound with error `(Q + k) · 2^-128` at query budget `Q`, for every nonce type, oracle world,
    decoder and query count of ArkLib's theorem. -/
def FSGrind (cfg : Config) (cert : Word → ℕ × ℕ) (s : Shape) (h : s.Folded 24) (k : ℕ) : Prop :=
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
      (fun q => (q + k : ℕ) * ((2 : ℝ≥0∞) ^ 128)⁻¹)

theorem fsGrind (cfg : Config) (cert : Word → ℕ × ℕ) (fold : Word → ℝ)
    (hf0 : ∀ w, 0 ≤ fold w) (s : Shape) (h : s.Folded 24) (hc : s.Chained) (hfit : s.Fits)
    (hs : s.Sampled) (ok : Certified cert s)
    (hfold : ∀ w ∈ s.words, acfy24FoldBound (Fintype.card KoalaBear.Ext5) (2 ^ w.folded)
      (2 ^ w.code - 1) (cert w).1 ≤ ENNReal.ofReal (fold w))
    (hgood : ShapeGood (Fintype.card KoalaBear.Ext5) cert fold s (schedBits cfg)
      (closeFoldBits cfg) cfg.finalPow) (k : ℕ) (hk : whirChallenges (W En φ s h) = k) :
    FSGrind En φ cfg cert s h k := by
  refine ⟨hk, ?_⟩
  intro _ Nonce _ _ _ world _ _ Dec counts _ hcounts
  have := ziren_fiatShamir_grinding En φ cfg cert fold hf0 s h hc hfit hs ok hfold hgood Nonce
    world Dec counts hcounts
  rwa [hk] at this

end Composition.Ziren.Ark.ScheduleBits
