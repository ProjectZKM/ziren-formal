module

public import Composition.Ziren.Ark.IBound
public import ArkLib.Interactive.FiatShamir.Grind
public import Composition.Ziren.Ark.Grinding

/-!
# Grinding bits per challenge node, and the per-node bound

`whirBits` gives each challenge node of a WHIR protocol a number of proof-of-work bits. It follows
the protocol's structure, the same structure that ArkLib's `whirRbrError` uses for the node
errors: per level, the folding rounds (pre-challenge 0 bits, challenge `fb j`), the commitment,
the OOD sample (0 bits), the positions (`qb`) and the batching seed (0 bits). The closing stage has
the same layout without OOD or seed. ArkLib's loop counts down, so its round `j` is executed as
round `k - 1 - j`.

`whir_node_bound` derives `ε_c · 2^-b_c ≤ 2^-128` at every node of the interleaved model from
per-stage hypotheses on the error terms.
-/

@[expose] public section

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp
  OracleSpec PFunctor CompPoly Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved FreeM
open scoped ENNReal

namespace Composition.Ziren.Ark.NodeBound

/-- The per-node target: `e · 2^-b ≤ 2^-128`. -/
def Good (e : ℝ≥0∞) (b : ℕ) : Prop := e * ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹

theorem good_zero (b : ℕ) : Good 0 b := by simp [Good]

theorem combineDraw_rel {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    (R : ℝ≥0∞ → ℕ → Prop) : ∀ (p1 : FreeM P Unit) (p2 : Path p1 → FreeM P Unit)
    (d1 : ChallengeNode roles p1 → ℝ≥0∞) (d1' : ChallengeNode roles p1 → ℕ)
    (d2 : (path : Path p1) → ChallengeNode roles (p2 path) → ℝ≥0∞)
    (d2' : (path : Path p1) → ChallengeNode roles (p2 path) → ℕ),
    (∀ c, R (d1 c) (d1' c)) → (∀ path c, R (d2 path c) (d2' path c)) →
    ∀ c, R (combineDraw (m := fun _ => ℝ≥0∞) roles p1 p2 d1 d2 c)
      (combineDraw (m := fun _ => ℕ) roles p1 p2 d1' d2' c)
  | .pure _, _, _, _, _, _, _, h2, c => h2 _ c
  | .liftBind _ _, _, _, _, _, _, h1, _, ⟨.inl x, h⟩ => h1 ⟨.inl x, h⟩
  | .liftBind _ next, p2, d1, d1', d2, d2', h1, h2, ⟨.inr ⟨b, c⟩, h⟩ =>
    combineDraw_rel roles R (next b) (fun path => p2 ⟨b, path⟩)
      (fun c => d1 ⟨.inr ⟨b, c.val⟩, c.property⟩) (fun c => d1' ⟨.inr ⟨b, c.val⟩, c.property⟩)
      (fun path => d2 ⟨b, path⟩) (fun path => d2' ⟨b, path⟩)
      (fun _ => h1 _) (fun _ _ => h2 _ _) ⟨c, h⟩

/-- The unary form: a predicate of all components holds at every node. -/
theorem combineDraw_pred {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    (Q : ℝ≥0∞ → Prop) : ∀ (p1 : FreeM P Unit) (p2 : Path p1 → FreeM P Unit)
    (d1 : ChallengeNode roles p1 → ℝ≥0∞)
    (d2 : (path : Path p1) → ChallengeNode roles (p2 path) → ℝ≥0∞),
    (∀ c, Q (d1 c)) → (∀ path c, Q (d2 path c)) →
    ∀ c, Q (combineDraw (m := fun _ => ℝ≥0∞) roles p1 p2 d1 d2 c)
  | .pure _, _, _, _, _, h2, c => h2 _ c
  | .liftBind _ _, _, _, _, h1, _, ⟨.inl x, h⟩ => h1 ⟨.inl x, h⟩
  | .liftBind _ next, p2, d1, d2, h1, h2, ⟨.inr ⟨b, c⟩, h⟩ =>
    combineDraw_pred roles Q (next b) (fun path => p2 ⟨b, path⟩)
      (fun c => d1 ⟨.inr ⟨b, c.val⟩, c.property⟩) (fun path => d2 ⟨b, path⟩)
      (fun _ => h1 _) (fun _ _ => h2 _ _) ⟨c, h⟩

theorem repeatDownNodes_rel {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    (R : ℝ≥0∞ → ℕ → Prop) {p : ℕ → FreeM P Unit} : ∀ (n : ℕ) (q : FreeM P Unit)
    (f : (k : Fin n) → ChallengeNode roles (p k) → ℝ≥0∞)
    (f' : (k : Fin n) → ChallengeNode roles (p k) → ℕ)
    (g : ChallengeNode roles q → ℝ≥0∞) (g' : ChallengeNode roles q → ℕ),
    (∀ k c, R (f k c) (f' k c)) → (∀ c, R (g c) (g' c)) →
    ∀ c, R (repeatDownNodes (M := fun _ => ℝ≥0∞) n q f g c)
      (repeatDownNodes (M := fun _ => ℕ) n q f' g' c)
  | 0, _, _, _, _, _, _, hg, c => hg c
  | n + 1, q, f, f', g, g', hf, hg, c => by
    unfold repeatDownNodes
    exact combineDraw_rel roles R (p n) (fun _ => repeatDownProtocolSpec p n q) (f (Fin.last n))
      (f' (Fin.last n)) (fun _ => repeatDownNodes (M := fun _ => ℝ≥0∞) n q (fun k => f k.castSucc) g)
      (fun _ => repeatDownNodes (M := fun _ => ℕ) n q (fun k => f' k.castSucc) g') (hf (Fin.last n))
      (fun _ => repeatDownNodes_rel roles R (p := p) n q (fun k => f k.castSucc)
        (fun k => f' k.castSucc) g g' (fun k => hf k.castSucc) hg) c

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The bits of a fold loop of `k` rounds: `fb j` at the challenge of ArkLib's round `j`. -/
noncomputable def loopBits {ι : Type} {c : ℕ} (R : FoldingRound F ι c) (k : ℕ) (fb : ℕ → ℕ) :
    ChallengeNode oracleRoles (foldLoopSpec R k) → ℕ :=
  repeatDownNodes (M := fun _ => ℕ) k OracleProtocolSpec.done
    (fun j nd => if nd.val matches .inl _ then 0 else fb j) fun _ => 0

/-- The bits of a level: `fb j` at the challenge of ArkLib's fold round `j`, `qb` at the positions,
    and 0 elsewhere. -/
noncomputable def levelBits {ι ι' : Type} [Fintype ι] [DecidableEq ι] {k k' c' : ℕ}
    {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'}
    (L : LevelSpec F k k' C₀ C') (fb : ℕ → ℕ) (qb : ℕ) :
    ChallengeNode oracleRoles (Whir.levelSpec L) → ℕ :=
  combineDraw (m := fun _ => ℕ) oracleRoles (foldLoopSpec L.R k) _
    (loopBits L.R k fb) fun _ =>
  combineDraw (m := fun _ => ℕ) oracleRoles (commitSpec F ι' k') _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℕ) oracleRoles (oodStageSpec F L.OodChal L.oodIdx.length L.oodMode)
    _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℕ) oracleRoles (positionsSpec L.PosChal) _ (fun _ => qb)
    fun _ _ => 0

theorem loop_good {ι : Type} {c : ℕ} (R : FoldingRound F ι c) (k : ℕ) (fb : ℕ → ℕ)
    (e : StageErrors) (Lf : ℕ → ℕ) (hpre : ∀ j : Fin k, Good (e.pre j) 0)
    (hchal : ∀ j : Fin k, Good (foldChalError R (e.main j) (Lf j)) (fb j)) :
    ∀ nd, Good (splitLoopError R k e Lf nd) (loopBits R k fb nd) :=
  repeatDownNodes_rel oracleRoles Good k _ _ _ _ _ (fun j nd => by
    unfold splitRoundError
    rcases nd with ⟨_ | _, _⟩
    · exact hpre j
    · exact hchal j) (fun _ => good_zero 0)

theorem levelBits_good {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] {k k' c' : ℕ}
    {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'}
    (L : LevelSpec F k k' C₀ C')
    {Ain Aout : ℕ} (P : LevelBounds L Ain Aout)
    (e : StageErrors) (fb : ℕ → ℕ) (qb : ℕ) (hpre : ∀ j : Fin k, Good (e.pre j) 0)
    (hchal : ∀ j : Fin k, Good (foldChalError L.R (e.main j) (P.estimates.foldList j)) (fb j))
    (hood : ∀ c, Good (oodStageError L.ood L.oodIdx.length P.estimates.listSize L.oodMode c) 0)
    (hmiss : Good e.missErr qb) (hbatch : Good (levelBatchError L P.estimates.listSize) 0) :
    ∀ nd, Good (levelRbrError L P e nd) (levelBits L fb qb nd) := by
  intro nd
  unfold levelRbrError levelBits readPhaseError
  refine combineDraw_rel oracleRoles Good _ _ _ _ _ _ (loop_good L.R k fb e _ hpre hchal) ?_ nd
  intro _ c1
  refine combineDraw_rel oracleRoles Good _ _ _ _ _ _ (fun _ => good_zero 0) ?_ c1
  intro _ c2
  refine combineDraw_rel oracleRoles Good _ _ _ _ _ _ hood ?_ c2
  intro _ c3
  refine combineDraw_rel oracleRoles Good _ _ _ _ _ _ (fun _ => hmiss) ?_ c3
  intro _ c
  exact combineDraw_pred oracleRoles (fun x => Good x 0) _ _ _ _ (fun _ => good_zero 0)
    (fun _ => combineDraw_pred oracleRoles (fun x => Good x 0) _ _ _ _ (fun _ => good_zero 0)
      (fun _ => combineDraw_pred oracleRoles (fun x => Good x 0) _ _ _ _ (fun _ => hbatch)
        (fun _ _ => good_zero 0))) c

/-- The bits of the closing stage: `fb j` at the challenge of ArkLib's fold round `j`, `qb` at the
    positions, and 0 elsewhere. -/
noncomputable def closeBits {ι : Type} [Fintype ι] {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) (fb : ℕ → ℕ) (qb : ℕ) : ChallengeNode oracleRoles (closeSpec S) → ℕ :=
  combineDraw (m := fun _ => ℕ) oracleRoles OracleProtocolSpec.done _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℕ) oracleRoles (foldLoopSpec S.R k) _ (loopBits S.R k fb) fun _ =>
  combineDraw (m := fun _ => ℕ) oracleRoles (closeMessageSpec S) _ (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℕ) oracleRoles (positionsSpec S.PosChal) _ (fun _ => qb)
    fun _ _ => 0

theorem closeBits_good {ι : Type} [Fintype ι] {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) {A : ℕ} (P : CloseBounds S A) (e : StageErrors) (fb : ℕ → ℕ) (qb : ℕ)
    (hpre : ∀ j : Fin k, Good (e.pre j) 0)
    (hchal : ∀ j : Fin k, Good (foldChalError S.R (e.main j) (P.estimates.foldList j)) (fb j))
    (hmiss : Good e.missErr qb) (hcheck : ∀ c, Good (closeCheckError S.checkMode c) 0)
    (htail : ∀ c, Good (tailError S.tailMode c) 0) :
    ∀ nd, Good (closeRbrError S P e nd) (closeBits S fb qb nd) := by
  intro nd
  unfold closeRbrError closeBits
  refine combineDraw_rel oracleRoles Good _ _ _ _ _ _ (fun _ => good_zero 0) ?_ nd
  intro _ c1
  refine combineDraw_rel oracleRoles Good _ _ _ _ _ _ (loop_good S.R k fb e _ hpre hchal) ?_ c1
  intro _ c2
  refine combineDraw_rel oracleRoles Good _ _ _ _ _ _ (fun _ => good_zero 0) ?_ c2
  intro _ c3
  refine combineDraw_rel oracleRoles Good _ _ _ _ _ _ (fun _ => hmiss) ?_ c3
  intro _ c
  exact combineDraw_pred oracleRoles (fun x => Good x 0) _ _ _ _ (fun _ => good_zero 0)
    (fun _ => combineDraw_pred oracleRoles (fun x => Good x 0) _ _ _ _ hcheck
      (fun _ => combineDraw_pred oracleRoles (fun x => Good x 0) _ _ _ _ (fun _ => good_zero 0)
        (fun _ => htail))) c

/-- Per-level bits: `(fb, qb)` of level `i`. -/
abbrev LevelBitsSeq := ℕ → (ℕ → ℕ) × ℕ

/-- The bits of a telescope of ordinary levels. An overflow level gets 0 bits. -/
noncomputable def levelsBits {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → LevelBitsSeq → ChallengeNode oracleRoles (whirLevelsSpec Ls) → ℕ
  | .nil _, _ => fun _ => 0
  | .cons L rest, bs =>
    combineDraw (m := fun _ => ℕ) oracleRoles (Whir.levelSpec L) (fun _ => whirLevelsSpec rest)
      (levelBits L (bs 0).1 (bs 0).2) fun _ => levelsBits rest (bs ∘ Nat.succ)
  | .overflow L rest, bs =>
    combineDraw (m := fun _ => ℕ) oracleRoles (overflowSpec L) (fun _ => whirLevelsSpec rest)
      (fun _ => 0) fun _ => levelsBits rest (bs ∘ Nat.succ)

/-- The per-stage conditions of every level. There is none for overflow levels, so a telescope
    with an overflow level never satisfies it. -/
def LevelsGood {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (A : ℕ) → Ls.Bounds A → (ℕ → StageErrors) → LevelBitsSeq →
      Prop
  | .nil _, _, _, _, _ => True
  | @Levels.cons _ _ _ _ _ k _ _ _ _ _ _ _ L rest, _, Ps, es, bs =>
    ((∀ j : Fin k, Good ((es 0).pre j) 0) ∧
      (∀ j : Fin k, Good (foldChalError L.R ((es 0).main j) (Ps.2.1.estimates.foldList j))
        ((bs 0).1 j)) ∧
      (∀ c, Good (oodStageError L.ood L.oodIdx.length Ps.2.1.estimates.listSize L.oodMode c) 0) ∧
      Good (es 0).missErr (bs 0).2 ∧ Good (levelBatchError L Ps.2.1.estimates.listSize) 0) ∧
    LevelsGood rest Ps.1 Ps.2.2 (es ∘ Nat.succ) (bs ∘ Nat.succ)
  | .overflow _ _, _, _, _, _ => False

theorem levelsBits_good {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → (A : ℕ) → (Ps : Ls.Bounds A) → (es : ℕ → StageErrors) →
      (bs : LevelBitsSeq) → LevelsGood Ls A Ps es bs →
      ∀ nd, Good (whirLevelsRbrError Ls A Ps es nd) (levelsBits Ls bs nd)
  | .nil _, _, _, _, _, _, _ => good_zero 0
  | .cons L rest, _, Ps, es, bs, h, nd => by
    unfold whirLevelsRbrError levelsBits
    exact combineDraw_rel oracleRoles Good _ _ _ _ _ _
      (levelBits_good L Ps.2.1 (es 0) _ _ h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2)
      (fun _ => levelsBits_good rest _ Ps.2.2 _ _ h.2) nd
  | .overflow _ _, _, _, _, _, h, _ => h.elim

/-- **The bits of WHIR**: the level bits `bs`, then the closing bits `(cfb, cqb)`. -/
noncomputable def whirBits {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) (bs : LevelBitsSeq) (cfb : ℕ → ℕ) (cqb : ℕ) :
    ChallengeNode oracleRoles (whirSpec W) → ℕ :=
  combineDraw (m := fun _ => ℕ) oracleRoles (whirLevelsSpec W.levels) (fun _ => closeSpec W.close)
    (levelsBits W.levels bs) fun _ => closeBits W.close cfb cqb

/-- The per-stage conditions of WHIR. -/
def WhirGood {D : FinDomain} {k n A : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors) (bs : LevelBitsSeq)
    (cfb : ℕ → ℕ) (cqb : ℕ) : Prop :=
  LevelsGood W.levels A P.levels es.levels bs ∧
    (∀ j : Fin W.kf, Good (es.close.pre j) 0) ∧
    (∀ j : Fin W.kf, Good (foldChalError W.close.R (es.close.main j)
      (P.close.estimates.foldList j)) (cfb j)) ∧
    Good es.close.missErr cqb ∧ (∀ c, Good (closeCheckError W.close.checkMode c) 0) ∧
    (∀ c, Good (tailError W.close.tailMode c) 0)

/-- **The per-node bound.** If every stage term meets `2^-128` after its grinding bits, then
    `whirRbrError c · 2^-(whirBits c) ≤ 2^-128` at every challenge node. -/
theorem whir_node_good {D : FinDomain} {k n A : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) (P : WhirBounds W A) (es : WhirErrors) (bs : LevelBitsSeq)
    (cfb : ℕ → ℕ) (cqb : ℕ) (h : WhirGood W P es bs cfb cqb) :
    ∀ nd, Good (whirRbrError W P es nd) (whirBits W bs cfb cqb nd) := by
  intro nd
  unfold whirRbrError whirBits
  exact combineDraw_rel oracleRoles Good _ _ _ _ _ _
    (levelsBits_good W.levels A P.levels es.levels bs h.1)
    (fun _ => closeBits_good W.close P.close es.close cfb cqb h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2) nd

/-- **Fiat–Shamir with per-node grinding.** If the stage terms meet `2^-128` after the bits
    `whirBits`, the Fiat–Shamir transform of the plain WHIR verifier with a `whirBits c`-bit
    proof-of-work check before each challenge `c` is knowledge sound with error
    `(Q + whirChallenges W) · 2^-128` at query budget `Q`. -/
theorem whir_fiatShamir_nodeBits [SampleableType F] {D : FinDomain} {k n A : ℕ}
    {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) [HasUniformChallenges (whirSpec W)]
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec W).toPlain c)]
    (P : WhirBounds W A) (es : WhirErrors) (hsec : WhirSecurity W P es)
    (bs : LevelBitsSeq) (cfb : ℕ → ℕ) (cqb : ℕ) (hgood : WhirGood W P es bs cfb cqb)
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
      (fun q => (q + whirChallenges W : ℕ) * ((2 : ℝ≥0∞) ^ 128)⁻¹) :=
  Grinding.whir_fiatShamir_grinding W P es hsec _ Nonce world Dec counts hcounts _ fun c =>
    (mul_le_mul_right (Grinding.powWord_pass_le _) _).trans
      (whir_node_good W P es bs cfb cqb hgood c.erase)

end Composition.Ziren.Ark.NodeBound
