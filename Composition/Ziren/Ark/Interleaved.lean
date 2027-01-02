module

public import ArkLib.ProofSystem.Whir.Instances.ACFY24

/-!
# ACFY24 over the interleaved domain only

The encoding is a parameter (`Encoder`). Ziren, like Plonky3, uses the monomial encoding
(`monomialEncoder`); ACFY24 uses the multilinear-table encoding (`powMultilinearEncoder`). Both
have the same Reed–Solomon code as range. An earlier version of this file fixed the multilinear
table encoding, which does not match Ziren's final check (`FinalCheck.lean`); it was replaced.

ArkLib's ACFY24 parameters give each word a smooth domain `D` of `2 ^ (k + n)` points. The code is
the `powMultilinear` code on the folded domain `foldedDomain D` of `2 ^ n` points, with `2 ^ k`
rows (`foldedCode`). The security proof uses only that folded domain. The large domain `D` serves
the smooth chart and completeness from a univariate codeword.

Ziren's interleaved commitment (`crates/pcs/src/whir/interleaved.rs`) never forms the large
domain. It reshapes the message into `2 ^ k` columns and Reed–Solomon encodes each column on a
two-adic subgroup of `2 ^ n` points. This file restates ArkLib's ACFY24 levels with an arbitrary
embedding `Fin (2 ^ n) ↪ F` in place of `foldedDomain D`, and with the multilinear OOD sample
Ziren uses. It then proves round-by-round knowledge soundness through ArkLib's generic theorem.
`foldedCode_eq` relates the two: for a smooth `D`, ArkLib's code is the code here on
`foldedDomain D`.

The definitions follow `ArkLib/ProofSystem/Whir/Instances/ACFY24.lean` (Apache-2.0).
-/

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp
  PFunctor CompPoly ReedSolomon.HiddenDerivative

@[expose] public section

namespace Composition.Ziren.Ark.Interleaved

variable {F : Type} [Field F]

/-- An encoder: a product encoding with `c` message bits on every domain `D` of `2 ^ n` points.
    Every product encoding has the Reed–Solomon code of degree `2 ^ c` on its domain as range
    (`ProductEncoding.range_enc`), so the security argument is the same for all of them. -/
structure Encoder (F : Type) [Field F] where
  enc : ∀ {n : ℕ}, (Fin (2 ^ n) ↪ F) → (c : ℕ) → ProductEncoding F c (Fin (2 ^ n))
  /-- The encoding on `D` evaluates on `D`. -/
  dom_eq : ∀ {n : ℕ} (D : Fin (2 ^ n) ↪ F) (c : ℕ), (enc D c).dom = D

/-- The monomial encoding `m ↦ (x ↦ Σ_w m_w x^w)`, Ziren's and Plonky3's. -/
abbrev monomialEncoder : Encoder F := ⟨fun D c => ProductEncoding.monomial D c, fun _ _ => rfl⟩

/-- The multilinear-table encoding of ACFY24 (`ProductEncoding.powMultilinear`). -/
abbrev powMultilinearEncoder : Encoder F :=
  ⟨fun D c => ProductEncoding.powMultilinear D c, fun _ _ => rfl⟩

variable (En : Encoder F)

/-- The code with `c` message bits on the domain `D` of `2 ^ n` points. -/
abbrev icode {n : ℕ} (D : Fin (2 ^ n) ↪ F) (c : ℕ) : EvaluableCode F c (Fin (2 ^ n)) :=
  (En.enc D c).toEvaluableCode

/-- ArkLib's ACFY24 code on a smooth domain is the multilinear-table code on its folded domain. -/
theorem foldedCode_eq {k n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (c : ℕ) :
    foldedCode D c = icode powMultilinearEncoder (foldedDomain D : Fin (2 ^ n) ↪ F) c := rfl

/-- The parameters: per word an interleaved domain of `2 ^ n` points. -/
inductive IParams (F : Type) [Field F] : (k c n : ℕ) → Type
  | close {k c n : ℕ} (D : Fin (2 ^ n) ↪ F) (queries : ℕ) : IParams F k c n
  | level {k k' c' n n' : ℕ} (D : Fin (2 ^ n) ↪ F) (p : ACFY24LevelParams)
      (rest : IParams F k' c' n') : IParams F k (k' + c') n

def IParams.domain : {k c n : ℕ} → IParams F k c n → Fin (2 ^ n) ↪ F
  | _, _, _, .close D _ => D
  | _, _, _, .level D _ _ => D

inductive ICert : {k c n : ℕ} → IParams F k c n → Type
  | close {k c n : ℕ} {D : Fin (2 ^ n) ↪ F} {t : ℕ} (A L : ℕ) :
      ICert (.close (k := k) (c := c) (n := n) D t)
  | level {k k' c' n n' : ℕ} {D : Fin (2 ^ n) ↪ F} {p : ACFY24LevelParams}
      {rest : IParams F k' c' n'} (A L : ℕ) (cs : ICert rest) :
      ICert (.level (k := k) (n := n) D p rest)

namespace ICert
variable {k c n : ℕ} {P : IParams F k c n}
def thr : ICert P → ℕ
  | .close A _ | .level A _ _ => A
def list : ICert P → ℕ
  | .close _ L | .level _ L _ => L
/-- The conditions of `ACFY24Cert.Secure`, word for word. -/
def Secure : {k c n : ℕ} → {P : IParams F k c n} → ICert P → Prop
  | _, c, n, _, .close A L => c ≤ n ∧ ListBoundCert (2 ^ n) (2 ^ c - 1) A L
  | _, _, _, _, @ICert.level _ _ _ k' c' n _ _ p _ A L cs =>
    k' + c' ≤ n ∧ ListBoundCert (2 ^ n) (2 ^ (k' + c') - 1) A L ∧
      (p.ood = 0 → cs.list ≤ 1) ∧ cs.Secure
theorem Secure.le {cs : ICert P} (h : cs.Secure) : c ≤ n := by
  cases cs with
  | close => exact h.1
  | level => exact h.1
end ICert

variable [Fintype F] [DecidableEq F]

abbrev levelSpec {k k' c' n n' : ℕ} (D : Fin (2 ^ n) ↪ F) (D' : Fin (2 ^ n') ↪ F) (s t : ℕ) :
    LevelSpec F k k' (icode En D (k' + c')) (icode En D' c') where
  R := FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')
  dom := ⇑(En.enc D (k' + c')).dom
  OodChal := Fin (k' + c') → F
  OodIdx := Unit
  ood := OutOfDomainSample.eq F (k' + c')
  oodIdx := [()]
  oodMode := .block s
  PosChal := Fin t → Fin (2 ^ n)
  sampler := PositionSampler.iid (Fin (2 ^ n)) t
  order := iidOrder (Fin (2 ^ n)) t
  replyMode := .none
  BatchChal := F
  batchMode := .exact (BatchSchedule.power F (1 + s + t))

abbrev closeSpec' {k c n : ℕ} (D : Fin (2 ^ n) ↪ F) (t : ℕ) : CloseSpec F k (icode En D c) where
  p := c
  R := FoldingRound.scalar F (Fin (2 ^ n)) c
  work := icode En D c
  dom := ⇑(En.enc D c).dom
  PosChal := Fin t → Fin (2 ^ n)
  sampler := PositionSampler.iid (Fin (2 ^ n)) t
  order := iidOrder (Fin (2 ^ n)) t
  checkMode := .direct
  tailMode := .none
  terminalMode := .direct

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

def closeBounds {k c n : ℕ} (D : Fin (2 ^ n) ↪ F) (t A L : ℕ) :
    CloseBounds (closeSpec' En (k := k) (c := c) D t) A where
  E := En.enc D c
  estimates := ⟨2 ^ c - 1, fun _ => L⟩

def whirBounds : {k c n : ℕ} → (P : IParams F k c n) → (cs : ICert P) →
    WhirBounds (whirSpec' En P) cs.thr
  | _, _, _, _, @ICert.close _ _ _ c _ D t A L =>
    { levels := (), close := closeBounds En (c := c) D t A L }
  | _, _, _, _, @ICert.level _ _ _ _ c' _ _ D p rest A L tail =>
    { levels := ⟨tail.thr, levelBounds En (c' := c') D rest.domain p.ood p.queries A
        L tail.thr tail.list, (whirBounds rest tail).levels⟩
      close := (whirBounds rest tail).close }

/-- The stage errors: ArkLib's scalar MCA error on the interleaved domain, and the miss error. -/
noncomputable def stageErrors {n : ℕ} (D : Fin (2 ^ n) ↪ F) (k c t A : ℕ) : StageErrors where
  foldErr j := ReedSolomon.scalarMcaError D (2 ^ c - 1) (foldThr A k 0 j) 0
  missErr := acfy24MissErr n t A

noncomputable def whirErrors : {k c n : ℕ} → (P : IParams F k c n) → ICert P → WhirErrors
  | _, _, _, _, @ICert.close _ _ k c _ D t A _ =>
    { close := stageErrors D k c t A, levels := fun _ => { foldErr := fun _ => 0, missErr := 0 } }
  | _, _, _, _, @ICert.level _ _ k k' c' _ _ D p rest A _ tail =>
    { close := (whirErrors rest tail).close
      levels := fun
        | 0 => stageErrors D k (k' + c') p.queries A
        | i + 1 => (whirErrors rest tail).levels i }

theorem closeSecurity {k c n : ℕ} (D : Fin (2 ^ n) ↪ F) (t A L : ℕ)
    (hc : c ≤ n) (hcert : ListBoundCert (2 ^ n) (2 ^ c - 1) A L) :
    CloseSecurity (closeSpec' En (k := k) (c := c) D t) (closeBounds En (c := c) D t A L)
      (stageErrors D k c t A) := by
  have hR := FoldingRound.scalar_securityProperties (En.enc D c)
  let : Subsingleton (FoldingRound.scalar F (Fin (2 ^ n)) c).PreChal :=
    inferInstanceAs (Subsingleton PUnit.{1})
  have hcard : 2 ^ c ≤ Fintype.card (Fin (2 ^ n)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hc
  have hthr : 2 ^ c ≤ A := by
    have := hcert.lt (Nat.two_pow_pos n)
    have := Nat.two_pow_pos c
    omega
  refine {
    threshold := fun _ _ => hthr
    encoding := rfl
    dom := rfl
    claimSoundness := fun j _ => hR.claimSoundness j
    mca := fun j _ => by
      have := FoldingRound.McaBoundAt.of_subsingleton (FoldingRound.scalar F (Fin (2 ^ n)) c)
        (FoldingRound.scalar_mcaBound_scalarMcaError D j
          (closeBounds En (k := k) (c := c) D t A L).estimates.d
          ((closeBounds En (k := k) (c := c) D t A L).thr j))
      rw [show (closeBounds En (k := k) (c := c) D t A L).E.dom = D from En.dom_eq D c]
      exact this
    lift := fun j _ => FoldingRound.SupportedLift.full _ (En.enc D c) j _ _
      (Nat.sub_add_cancel (Nat.two_pow_pos c)) hcard
      (FoldingRound.RowLiftCompat.of_growth_zero (hR.complete j) rfl)
      (hR.nonExceptionalWitnessLift j _ _)
    foldList := fun j _ _ => ListBoundCert.card_candidates_le (En.enc D c)
      hcard (by rwa [Fintype.card_fin]) (j + 1) _
    miss := ?_
    zeroEvading := trivial
    reachable := fun _ _ _ _ _ => trivial }
  · have h := PositionSampler.MissBound.miss_div_le_ofReal
      (PositionSampler.iid (Fin (2 ^ n)) t) (PositionSampler.iid_missBound t) A
      (q := PositionSampler.densityPow (Fin (2 ^ n)) t A) (by
        intro g hg
        change ((g : ℚ) / _) ^ t ≤ ((A : ℚ) / _) ^ t
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hg.le) (by positivity)) _)
    simp only [PositionSampler.densityPow, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h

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

/-- **Round-by-round knowledge soundness on interleaved domains.** -/
theorem interleaved_rbrKnowledgeSoundness [SampleableType F] {k c n : ℕ} (P : IParams F k c n)
    (cs : ICert P) (h : cs.Secure) :
    (oracleVerifier (whir (whirSpec' En P))).rbrKnowledgeSoundness
      (whirInRel (icode En P.domain c) k cs.thr)
      (whirOutRel (whirSpec' En P).close.terminalMode)
      (whirRbrError (whirSpec' En P) (whirBounds En P cs) (whirErrors P cs)) :=
  whir_rbrKnowledgeSoundness _ _ _ (whirSecurity En P cs h)

end Composition.Ziren.Ark.Interleaved
