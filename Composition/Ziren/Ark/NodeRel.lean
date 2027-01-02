module

public import Composition.Ziren.Ark.NodeBound

/-!
# The per-node bound for any relation between errors and bits

`NodeBound.whir_node_good` proves `ε_c · 2^-b_c ≤ 2^-128` at every challenge node from the same
condition on every stage term. The proof uses only that the condition holds for a zero error.
This file repeats it for an arbitrary relation `Rel` between an error and a number of bits with
`Rel 0 b` (`whir_node_rel`), and instantiates it with `GoodAt tgt`, the condition
`ε · 2^-b ≤ tgt` for any target (`whir_fiatShamir_nodeBitsAt`). The bits per node are
`NodeBound.whirBits`, unchanged.

The definitions `LevelsRel` and `WhirRel` are `NodeBound.LevelsGood` and `NodeBound.WhirGood`
with `Rel` in place of `Good`.
-/

@[expose] public section

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp
  OracleSpec PFunctor CompPoly Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved FreeM
  Composition.Ziren.Ark.NodeBound
open scoped ENNReal

namespace Composition.Ziren.Ark.NodeRel

/-- The per-node condition with target `tgt`: `e · 2^-b ≤ tgt`. -/
def GoodAt (tgt : ℝ≥0∞) (e : ℝ≥0∞) (b : ℕ) : Prop := e * ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ tgt

theorem goodAt_zero (tgt : ℝ≥0∞) (b : ℕ) : GoodAt tgt 0 b := by simp [GoodAt]

/-- `NodeBound.Good` is `GoodAt` with target `2^-128`, and a larger target is weaker. -/
theorem goodAt_of_good {tgt : ℝ≥0∞} (ht : ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ tgt) {e : ℝ≥0∞} {b : ℕ}
    (h : Good e b) : GoodAt tgt e b := le_trans h ht

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Defs

variable (Rel : ℝ≥0∞ → ℕ → Prop)

/-- The per-stage conditions of every level. There is none for overflow levels, so a telescope
    with an overflow level never satisfies it. -/
def LevelsRel {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (A : ℕ) → Ls.Bounds A → (ℕ → StageErrors) → LevelBitsSeq →
      Prop
  | .nil _, _, _, _, _ => True
  | @Levels.cons _ _ _ _ _ k _ _ _ _ _ _ _ L rest, _, Ps, es, bs =>
    ((∀ j : Fin k, Rel ((es 0).pre j) 0) ∧
      (∀ j : Fin k, Rel (foldChalError L.R ((es 0).main j) (Ps.2.1.estimates.foldList j))
        ((bs 0).1 j)) ∧
      (∀ c, Rel (oodStageError L.ood L.oodIdx.length Ps.2.1.estimates.listSize L.oodMode c) 0) ∧
      Rel (es 0).missErr (bs 0).2 ∧ Rel (levelBatchError L Ps.2.1.estimates.listSize) 0) ∧
    LevelsRel rest Ps.1 Ps.2.2 (es ∘ Nat.succ) (bs ∘ Nat.succ)
  | .overflow _ _, _, _, _, _ => False

/-- The per-stage conditions of WHIR. -/
def WhirRel {D : FinDomain} {k n A : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors) (bs : LevelBitsSeq)
    (cfb : ℕ → ℕ) (cqb : ℕ) : Prop :=
  LevelsRel Rel W.levels A P.levels es.levels bs ∧
    (∀ j : Fin W.kf, Rel (es.close.pre j) 0) ∧
    (∀ j : Fin W.kf, Rel (foldChalError W.close.R (es.close.main j)
      (P.close.estimates.foldList j)) (cfb j)) ∧
    Rel es.close.missErr cqb ∧ (∀ c, Rel (closeCheckError W.close.checkMode c) 0) ∧
    (∀ c, Rel (tailError W.close.tailMode c) 0)

end Defs

section Proofs

variable (Rel : ℝ≥0∞ → ℕ → Prop) (hz : ∀ b, Rel 0 b)
include hz

omit [DecidableEq F] in
theorem loop_rel {ι : Type} {c : ℕ} (R : FoldingRound F ι c) (k : ℕ) (fb : ℕ → ℕ)
    (e : StageErrors) (Lf : ℕ → ℕ) (hpre : ∀ j : Fin k, Rel (e.pre j) 0)
    (hchal : ∀ j : Fin k, Rel (foldChalError R (e.main j) (Lf j)) (fb j)) :
    ∀ nd, Rel (splitLoopError R k e Lf nd) (loopBits R k fb nd) :=
  repeatDownNodes_rel oracleRoles Rel k _ _ _ _ _ (fun j nd => by
    unfold splitRoundError
    rcases nd with ⟨_ | _, _⟩
    · exact hpre j
    · exact hchal j) (fun _ => hz 0)

theorem levelBits_rel {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] {k k' c' : ℕ}
    {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'}
    (L : LevelSpec F k k' C₀ C')
    {Ain Aout : ℕ} (P : LevelBounds L Ain Aout)
    (e : StageErrors) (fb : ℕ → ℕ) (qb : ℕ) (hpre : ∀ j : Fin k, Rel (e.pre j) 0)
    (hchal : ∀ j : Fin k, Rel (foldChalError L.R (e.main j) (P.estimates.foldList j)) (fb j))
    (hood : ∀ c, Rel (oodStageError L.ood L.oodIdx.length P.estimates.listSize L.oodMode c) 0)
    (hmiss : Rel e.missErr qb) (hbatch : Rel (levelBatchError L P.estimates.listSize) 0) :
    ∀ nd, Rel (levelRbrError L P e nd) (levelBits L fb qb nd) := by
  intro nd
  unfold levelRbrError levelBits readPhaseError
  refine combineDraw_rel oracleRoles Rel _ _ _ _ _ _ (loop_rel Rel hz L.R k fb e _ hpre hchal) ?_ nd
  intro _ c1
  refine combineDraw_rel oracleRoles Rel _ _ _ _ _ _ (fun _ => hz 0) ?_ c1
  intro _ c2
  refine combineDraw_rel oracleRoles Rel _ _ _ _ _ _ hood ?_ c2
  intro _ c3
  refine combineDraw_rel oracleRoles Rel _ _ _ _ _ _ (fun _ => hmiss) ?_ c3
  intro _ c
  exact combineDraw_pred oracleRoles (fun x => Rel x 0) _ _ _ _ (fun _ => hz 0)
    (fun _ => combineDraw_pred oracleRoles (fun x => Rel x 0) _ _ _ _ (fun _ => hz 0)
      (fun _ => combineDraw_pred oracleRoles (fun x => Rel x 0) _ _ _ _ (fun _ => hbatch)
        (fun _ _ => hz 0))) c

theorem closeBits_rel {ι : Type} [Fintype ι] {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) {A : ℕ} (P : CloseBounds S A) (e : StageErrors) (fb : ℕ → ℕ) (qb : ℕ)
    (hpre : ∀ j : Fin k, Rel (e.pre j) 0)
    (hchal : ∀ j : Fin k, Rel (foldChalError S.R (e.main j) (P.estimates.foldList j)) (fb j))
    (hmiss : Rel e.missErr qb) (hcheck : ∀ c, Rel (closeCheckError S.checkMode c) 0)
    (htail : ∀ c, Rel (tailError S.tailMode c) 0) :
    ∀ nd, Rel (closeRbrError S P e nd) (closeBits S fb qb nd) := by
  intro nd
  unfold closeRbrError closeBits
  refine combineDraw_rel oracleRoles Rel _ _ _ _ _ _ (fun _ => hz 0) ?_ nd
  intro _ c1
  refine combineDraw_rel oracleRoles Rel _ _ _ _ _ _ (loop_rel Rel hz S.R k fb e _ hpre hchal) ?_ c1
  intro _ c2
  refine combineDraw_rel oracleRoles Rel _ _ _ _ _ _ (fun _ => hz 0) ?_ c2
  intro _ c3
  refine combineDraw_rel oracleRoles Rel _ _ _ _ _ _ (fun _ => hmiss) ?_ c3
  intro _ c
  exact combineDraw_pred oracleRoles (fun x => Rel x 0) _ _ _ _ (fun _ => hz 0)
    (fun _ => combineDraw_pred oracleRoles (fun x => Rel x 0) _ _ _ _ hcheck
      (fun _ => combineDraw_pred oracleRoles (fun x => Rel x 0) _ _ _ _ (fun _ => hz 0)
        (fun _ => htail))) c

theorem levelsBits_rel {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (A : ℕ) → (Ps : Ls.Bounds A) → (es : ℕ → StageErrors) →
      (bs : LevelBitsSeq) → LevelsRel Rel Ls A Ps es bs →
      ∀ nd, Rel (whirLevelsRbrError Ls A Ps es nd) (levelsBits Ls bs nd)
  | .nil _, _, _, _, _, _, _ => hz 0
  | .cons L rest, _, Ps, es, bs, h, nd => by
    unfold whirLevelsRbrError levelsBits
    exact combineDraw_rel oracleRoles Rel _ _ _ _ _ _
      (levelBits_rel Rel hz L Ps.2.1 (es 0) _ _ h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2)
      (fun _ => levelsBits_rel rest _ Ps.2.2 _ _ h.2) nd
  | .overflow _ _, _, _, _, _, h, _ => h.elim

/-- **The per-node relation.** If every stage term is related to its bits, so is
    `whirRbrError` to `whirBits` at every challenge node. -/
theorem whir_node_rel {D : FinDomain} {k n A : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors) (bs : LevelBitsSeq)
    (cfb : ℕ → ℕ) (cqb : ℕ) (h : WhirRel Rel W P es bs cfb cqb) :
    ∀ nd, Rel (whirRbrError W P es nd) (whirBits W bs cfb cqb nd) := by
  intro nd
  unfold whirRbrError whirBits
  exact combineDraw_rel oracleRoles Rel _ _ _ _ _ _
    (levelsBits_rel Rel hz W.levels A P.levels es.levels bs h.1)
    (fun _ => closeBits_rel Rel hz W.close P.close es.close cfb cqb h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2) nd

end Proofs

/-- **Fiat–Shamir with per-node grinding, for any target.** If every stage term, times
    `2^-bits` of its node, is at most `tgt`, the Fiat–Shamir transform of the plain WHIR
    verifier with a `whirBits c`-bit proof-of-work check before each challenge `c` is knowledge
    sound with error `(Q + whirChallenges W) · tgt` at query budget `Q`. -/
theorem whir_fiatShamir_nodeBitsAt [SampleableType F] {D : FinDomain} {k n A : ℕ}
    {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es)
    (bs : LevelBitsSeq) (cfb : ℕ → ℕ) (cqb : ℕ) (tgt : ℝ≥0∞)
    (hgood : WhirRel (GoodAt tgt) W P es bs cfb cqb)
    (Nonce : ChallengeNode plainRoles (whirSpec W).toPlain → Type)
    [DecidableEq (ExtractInput F D k n)]
    [DecidableEq (ChallengeNode plainRoles ((whirSpec W).toPlain.withGrinding
      (fun c => GrindingCheck.powWord (whirBits W bs cfb cqb c.erase)) Nonce))]
    [∀ c, SampleableType (challengeSpec plainRoles ((whirSpec W).toPlain.withGrinding
      (fun c => GrindingCheck.powWord (whirBits W bs cfb cqb c.erase)) Nonce) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path ((whirSpec W).toPlain.withGrinding
      (fun c => GrindingCheck.powWord (whirBits W bs cfb cqb c.erase)) Nonce))) → Type}
    (Dec : ExtractInput F D k n → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (FreeM.Path ((whirSpec W).toPlain.withGrinding
        (fun c => GrindingCheck.powWord (whirBits W bs cfb cqb c.erase)) Nonce)))
      (roles := plainRoles) (ProverOut := ProverOut) (ExtractOutput W) Unit)
    (counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F D k n × ChallengeNode plainRoles
      ((whirSpec W).toPlain.withGrinding
        (fun c => GrindingCheck.powWord (whirBits W bs cfb cqb c.erase)) Nonce))) → Prop)
    [DecidablePred counts] (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness
      ((oracleVerifier (whir W)).toPlain.withGrinding
        (fun c => GrindingCheck.powWord (whirBits W bs cfb cqb c.erase)) Nonce).fiatShamir
      (world.prod (.cached _)) counts (whirInRel C k A)
      (whirOutRel W.close.terminalMode) Dec
      (fun q => (q + whirChallenges W : ℕ) * tgt) :=
  Grinding.whir_fiatShamir_grinding W P es hsec _ Nonce world Dec counts hcounts _ fun c =>
    (mul_le_mul_right (Grinding.powWord_pass_le _) _).trans
      (whir_node_rel (GoodAt tgt) (goodAt_zero tgt) W P es bs cfb cqb hgood c.erase)

end Composition.Ziren.Ark.NodeRel
