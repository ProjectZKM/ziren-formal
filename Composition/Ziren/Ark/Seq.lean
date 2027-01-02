module

public import Composition.Ziren.Ark.ScheduleBits

/-!
# The interleaved model with sequential out-of-domain samples

Before Ziren PR #670, Ziren drew each out-of-domain point and absorbed its answer before it drew
the next point. This is ArkLib's `OodMode.seq`. The model of `Interleaved.lean` uses
`OodMode.block`, which draws all points of a level first, and is the order of the pinned Ziren.
The statements here are the analysis of the order before that change.

This file repeats that model with `oodMode := .seq s` and nothing else changed, and proves the
same statements for it: `whirSecurity`, the per-node conditions `whirGood` and the Fiat–Shamir
claim `fsGrind`.

ArkLib's round-by-round error of a sequence charges the collision error of one sample,
`C(L, 2) · κ · |F|^(κ-1) / |F|^κ`, at the challenge of the first step and 0 at the later steps
(`Whir.oodStageError`). It does not use the product over the samples. `OodShape` states that
this single-sample term is at most `2^-128` at every level, in the form
`C(L, 2) · κ / |F| ≤ 2^-128`.
-/

@[expose] public section

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp
  OracleSpec PFunctor CompPoly Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved
  Composition.Ziren.Ark.NodeBound Composition.Ziren.Ark.IGood Spec.Ziren.Whir
  Composition.Ziren.Ark.ScheduleBits
open scoped ENNReal

namespace Composition.Ziren.Ark.Seq

theorem repeatNodes_pred {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    (Q : ℝ≥0∞ → Prop) {p : ℕ → FreeM P Unit} : ∀ (n : ℕ) (q : FreeM P Unit)
    (f : (k : Fin n) → ChallengeNode roles (p k) → ℝ≥0∞) (g : ChallengeNode roles q → ℝ≥0∞),
    (∀ k c, Q (f k c)) → (∀ c, Q (g c)) →
    ∀ c, Q (repeatNodes (roles := roles) (M := fun _ => ℝ≥0∞) n q f g c)
  | 0, _, _, _, _, hg, c => hg c
  | n + 1, q, f, g, hf, hg, c => by
    unfold repeatNodes
    exact repeatNodes_pred roles Q (p := p) n (FreeM.append (p n) fun _ => q)
      (fun i => f i.castSucc) _ (fun k => hf k.castSucc)
      (combineDraw_pred roles Q (p n) (fun _ => q) (f (Fin.last n)) (fun _ => g)
        (hf (Fin.last n)) (fun _ => hg)) c

variable {F : Type} [Field F] (En : Encoder F)
variable [Fintype F] [DecidableEq F]

/-- The level of `Interleaved.levelSpec` with sequential out-of-domain samples. -/
abbrev levelSpec {k k' c' n n' : ℕ} (D : Fin (2 ^ n) ↪ F) (D' : Fin (2 ^ n') ↪ F) (s t : ℕ) :
    LevelSpec F k k' (icode En D (k' + c')) (icode En D' c') where
  R := FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')
  dom := ⇑(En.enc D (k' + c')).dom
  OodChal := Fin (k' + c') → F
  OodIdx := Unit
  ood := OutOfDomainSample.eq F (k' + c')
  oodIdx := [()]
  oodMode := .seq s
  PosChal := Fin t → Fin (2 ^ n)
  sampler := PositionSampler.iid (Fin (2 ^ n)) t
  order := iidOrder (Fin (2 ^ n)) t
  replyMode := .none
  BatchChal := F
  batchMode := .exact (BatchSchedule.power F (1 + s + t))

def whirSpec' : {k c n : ℕ} → (P : IParams F k c n) → WhirSpec F ⟨Fin (2 ^ n)⟩ k (icode En P.domain c)
  | k, c, n, .close D t =>
    { Df := ⟨Fin (2 ^ n)⟩, kf := k, nf := c, Cf := icode En D c, levels := .nil _,
      close := closeSpec' En D t }
  | _, _, _, @IParams.level _ _ _ _ c' _ n' D p rest =>
    { Df := (whirSpec' rest).Df
      kf := (whirSpec' rest).kf
      nf := (whirSpec' rest).nf
      Cf := (whirSpec' rest).Cf
      levels := .cons (D' := ⟨Fin (2 ^ n')⟩) (levelSpec En (c' := c') D rest.domain p.ood p.queries)
        (whirSpec' rest).levels
      close := (whirSpec' rest).close }

instance levelSamplers [SampleableType F] :
    {k c n : ℕ} → (P : IParams F k c n) → Levels.Sampleable (whirSpec' En P).levels.Samplers
  | _, _, _, .close .. => ⟨PUnit.unit⟩
  | _, _, _, .level D p rest =>
    ⟨Whir.levelSpec.hasUniformChallenges (levelSpec En D rest.domain p.ood p.queries),
      (levelSamplers rest).draws⟩

instance closeSampler [SampleableType F] :
    {k c n : ℕ} → (P : IParams F k c n) → HasUniformChallenges (closeSpec (whirSpec' En P).close)
  | _, c, _, .close D t => closeSpec.hasUniformChallenges (closeSpec' En (c := c) D t)
  | _, _, _, .level _ _ rest => closeSampler rest

def levelBounds {k k' c' n n' : ℕ} (D : Fin (2 ^ n) ↪ F) (D' : Fin (2 ^ n') ↪ F)
    (s t A L A' L' : ℕ) : LevelBounds (levelSpec En (k := k) (k' := k') (c' := c') D D' s t) A A' where
  E := En.enc D (k' + c')
  estimates := ⟨fun _ => L, L'⟩

def whirBounds : {k c n : ℕ} → (P : IParams F k c n) → (cs : ICert P) →
    WhirBounds (whirSpec' En P) cs.thr
  | _, _, _, _, @ICert.close _ _ _ c _ D t A L =>
    { levels := (), close := closeBounds En (c := c) D t A L }
  | _, _, _, _, @ICert.level _ _ _ _ c' _ _ D p rest A L tail =>
    { levels := ⟨tail.thr, levelBounds En (c' := c') D rest.domain p.ood p.queries A
        L tail.thr tail.list, (whirBounds rest tail).levels⟩
      close := (whirBounds rest tail).close }

theorem levelSecurity {k k' c' n n' : ℕ} (D : Fin (2 ^ n) ↪ F) (D' : Fin (2 ^ n') ↪ F)
    (s t A L A' L' : ℕ) (hc : k' + c' ≤ n)
    (hc' : c' ≤ n') (hcert : ListBoundCert (2 ^ n) (2 ^ (k' + c') - 1) A L)
    (hcert' : ListBoundCert (2 ^ n') (2 ^ c' - 1) A' L') (hs : s = 0 → L' ≤ 1) :
    LevelSecurity (levelSpec En (k := k) (k' := k') (c' := c') D D' s t)
      (levelBounds En (k := k) (k' := k') (c' := c') D D' s t A L A' L')
      (stageErrors D k (k' + c') t A) := by
  have h := closeSecurity En (k := k) D t A L hc hcert
  have hR := FoldingRound.scalar_securityProperties (En.enc D (k' + c'))
  exact {
    threshold := h.threshold
    encoding := h.encoding
    dom := h.dom
    card := by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) hc
    claimSoundness := h.claimSoundness
    mca := h.mca
    witnessLift := fun j _ => hR.nonExceptionalWitnessLift j _ _
    rowLift := fun j _ => FoldingRound.RowLiftCompat.of_growth_zero (hR.complete j) rfl
    foldList := h.foldList
    newList := ListBoundCert.card_candidates_le (En.enc D' c')
      (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) hc')
      (by rwa [Fintype.card_fin]) k'
    unique := hs
    coversIdx := fun _ _ => List.mem_singleton.mpr rfl
    collision := fun _ => OutOfDomainSample.eq_collisionBound (k' + c')
    miss := h.miss
    zeroEvading := BatchSchedule.power_isZeroEvading _
    reachable := fun _ _ _ => trivial }

theorem whirSecurity {k c n : ℕ} (P : IParams F k c n) (cs : ICert P) (h : cs.Secure) :
    WhirSecurity (whirSpec' En P) (whirBounds En P cs) (whirErrors P cs) := by
  induction cs with
  | @close _ _ _ D t A L => exact ⟨trivial, closeSecurity En D t A L h.1 h.2⟩
  | @level _ _ c' _ n' D p rest A L tail ih =>
    have hr := h.2.2.2
    have hcert : ListBoundCert (2 ^ n') (2 ^ c' - 1) tail.thr tail.list := by
      cases tail with
      | close => exact hr.2
      | level => exact hr.2.1
    exact ⟨⟨levelSecurity En D rest.domain p.ood p.queries A L tail.thr tail.list
      h.1 hr.le h.2.1 hcert h.2.2.1, (ih hr).levels⟩, (ih hr).close⟩

/-- The single-sample collision term of every level meets the target with no grinding. -/
def OodHolds : {k c n : ℕ} → (P : IParams F k c n) → ICert P → Prop
  | _, _, _, _, .close _ _ => True
  | _, _, _, _, @ICert.level _ _ _ k' c' _ _ _ _ _ _ _ tail =>
    Good (ENNReal.ofReal ((OutOfDomainSample.eq F (k' + c')).collisionProbBound tail.list)) 0 ∧
      OodHolds _ tail

variable [SampleableType F]

/-- **`Holds` and `OodHolds` give ArkLib's per-stage conditions** on the sequential model. -/
theorem whirGood {k c n : ℕ} (P : IParams F k c n) (cs : ICert P) (bs : LevelBitsSeq)
    (cfb : ℕ → ℕ) (cqb : ℕ) (h : Holds P cs bs cfb cqb) (ho : OodHolds P cs) :
    WhirGood (whirSpec' En P) (whirBounds En P cs) (whirErrors P cs) bs cfb cqb := by
  induction cs generalizing bs with
  | @close k c n D t A L =>
    refine ⟨trivial, fun j => good_zero _, fun j => good_mono (fold_le D k c t A L j) (h.1 j),
      h.2, fun _ => good_zero 0, fun _ => good_zero 0⟩
  | @level k k' c' n n' D p rest A L tail ih =>
    obtain ⟨hf, -, hm, hb, hr⟩ := h
    obtain ⟨hl, hc⟩ := ih (bs ∘ Nat.succ) hr ho.2
    refine ⟨⟨⟨fun j => good_zero _, fun j => good_mono (fold_le D k (k' + c') p.queries A L j) (hf j),
      ?_, hm, ?_⟩, hl⟩, hc⟩
    · intro c
      refine combineDraw_pred oracleRoles (fun x => Good x 0) _ _ _ _ ?_
        (fun _ _ => good_zero 0) c
      refine repeatNodes_pred oracleRoles (fun x => Good x 0) _ _ _ _ (fun i _ => ?_)
        (fun _ => good_zero 0)
      split_ifs
      · exact ho.1
      · exact good_zero 0
    · refine good_mono (le_of_eq ?_) hb
      simp only [levelBatchError, Seq.levelSpec, batchError, evasionError,
        BatchSchedule.power_evasionProbBound, Rat.cast_div, Rat.cast_natCast]
      rw [show 1 + p.ood + p.queries - 1 = p.ood + p.queries by omega]
      rfl

omit [DecidableEq F] [SampleableType F] in
/-- The collision term of one multilinear sample is at most `C(L, 2) · κ / |F|`. -/
theorem ood_seq_le (κ L : ℕ) :
    (((OutOfDomainSample.eq F κ).collisionProbBound L : ℚ) : ℝ) ≤
      ((L.choose 2 * κ : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  simp only [OutOfDomainSample.collisionProbBound, OutOfDomainSample.eq, Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · simp
  · have h1 : (Fintype.card F : ℝ) ^ κ = (Fintype.card F : ℝ) ^ (κ - 1) * Fintype.card F := by
      rw [← pow_succ, Nat.sub_add_cancel hκ]
    rw [h1]
    apply le_of_eq
    field_simp

/-- The single-sample collision term of a shape: `C(L', 2) · κ / q ≤ 2^-128` at every level,
    with `L'` the list size of the next word and `κ` its number of variables. -/
def OodShape (q : ℝ) (cert : Word → ℕ × ℕ) : Shape → Prop
  | .close _ _ => True
  | .level w _ _ rest =>
    RGood ((((cert rest.word).2.choose 2 * w.code : ℕ) : ℝ) / q) 0 ∧ OodShape q cert rest

omit [DecidableEq F] [SampleableType F] in
theorem oodHolds_of_shape {m : ℕ} (D : ∀ j, j ≤ m → (Fin (2 ^ j) ↪ F)) (cert : Word → ℕ × ℕ) :
    ∀ (s : Shape) (h : s.Folded m), s.Chained → OodShape (Fintype.card F) cert s →
      OodHolds (toIParams D s h).2.2.2 (toICert D cert s h)
  | .close _ _, _, _, _ => trivial
  | .level w s t rest, h, chain, hg => by
    obtain ⟨h1, -, h3⟩ := toIParams_fst D rest (Shape.folded_level h).2
    have e : (toIParams D rest (Shape.folded_level h).2).1 +
        (toIParams D rest (Shape.folded_level h).2).2.1 = w.code := by
      have := h3 chain.2; have := chain.1; omega
    have hl := toICert_list D cert rest (Shape.folded_level h).2
    refine ⟨?_, oodHolds_of_shape D cert rest _ chain.2 hg.2⟩
    refine good_of_rgood (by positivity) (ENNReal.ofReal_le_ofReal ?_) hg.1
    show (((OutOfDomainSample.eq F (_ + _)).collisionProbBound
      (toICert D cert rest _).list : ℚ) : ℝ) ≤ _
    rw [e, hl]
    exact ood_seq_le _ _

section Ziren

variable (En : Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5)

/-- The sequential WHIR spec of a shape on Ziren's domains. -/
noncomputable abbrev W (s : Shape) (h : s.Folded 24) := whirSpec' En (GenOrder.zirenP φ s h)

/-- The grinding checks of a schedule. -/
noncomputable abbrev checks (cfg : Config) (s : Shape) (h : s.Folded 24) :
    ChallengeNode plainRoles (whirSpec (W En φ s h)).toPlain → GrindingCheck :=
  fun c => GrindingCheck.powWord
    (whirBits (W En φ s h) (schedBits cfg) (closeFoldBits cfg) cfg.finalPow c.erase)

/-- **The per-schedule Fiat–Shamir claim for the sequential order.** The statement of
    `ScheduleBits.FSGrind` with the sequential WHIR spec. -/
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

/-- **Fiat–Shamir knowledge soundness with Ziren's grinding, sequential order.** The hypotheses
    of `ScheduleBits.fsGrind` and the single-sample condition `OodShape`. -/
theorem fsGrind (cfg : Config) (cert : Word → ℕ × ℕ) (fold : Word → ℝ)
    (hf0 : ∀ w, 0 ≤ fold w) (s : Shape) (h : s.Folded 24) (hc : s.Chained) (hfit : s.Fits)
    (hs : s.Sampled) (ok : Certified cert s)
    (hfold : ∀ w ∈ s.words, acfy24FoldBound (Fintype.card KoalaBear.Ext5) (2 ^ w.folded)
      (2 ^ w.code - 1) (cert w).1 ≤ ENNReal.ofReal (fold w))
    (hgood : ShapeGood (Fintype.card KoalaBear.Ext5) cert fold s (schedBits cfg)
      (closeFoldBits cfg) cfg.finalPow)
    (hood : OodShape (Fintype.card KoalaBear.Ext5) cert s)
    (k : ℕ) (hk : whirChallenges (W En φ s h) = k) :
    FSGrind En φ cfg cert s h k := by
  refine ⟨hk, ?_⟩
  intro _ Nonce _ _ _ world _ _ Dec counts _ hcounts
  have := whir_fiatShamir_nodeBits _ _ _
    (whirSecurity En _ _ (toICert_secure _ cert s h hc hfit hs ok)) _ _ _
    (whirGood En _ _ _ _ _
      (holds_of_shapeGood _ cert fold hf0 s h _ _ _ hc hfold hgood)
      (oodHolds_of_shape _ cert s h hc hood))
    Nonce world Dec counts hcounts
  rwa [hk] at this

end Ziren

end Composition.Ziren.Ark.Seq
