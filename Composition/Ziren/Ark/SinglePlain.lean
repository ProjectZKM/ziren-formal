module

public import Composition.Ziren.Ark.SingleLoaded
public import Composition.Ziren.Ark.Grinding

/-!
# The refinement for the plain verifier with grinding, and Fiat–Shamir completion

The per-schedule Fiat–Shamir claims are about
`((oracleVerifier (whir W)).toPlain.withGrinding g Nonce).fiatShamir`. This file moves the
refinement from the oracle verifier to that verifier's decision on a transcript, using ArkLib's
own lemmas.

* `plain_grind_accepts_iff`: the plain verifier with grinding accepts a transcript exactly when
  every proof-of-work word passes its test (`Verifier.withGrinding_verify`) and the oracle
  verifier accepts the transcript without nonces and words, with its oracle queries answered
  from the words in the transcript (`OracleVerifier.toPlain_verify`).
* `batch_plain_grind`: if Ziren's equations hold, every proof-of-work word passes, and the
  transcript without grinding is the encoding of Ziren's schedule and words, then the plain
  verifier with grinding accepts.
* `batch_fiatShamir`: under the same hypotheses, if the cache of ArkLib's random oracle holds
  every challenge of the transcript at the key of its node, the Fiat–Shamir verifier accepts the
  proof made of the transcript's prover messages (`fiatShamir_accepts`).
* `exists_grinded`: a transcript with grinding exists above every oracle transcript, for any
  nonces and passing words.
* `fs_complete`: ArkLib's `complete_cached` for this protocol. If the random-oracle cache holds
  each challenge of the transcript at the key of its node, the Fiat–Shamir verifier's completion
  of the transcript's path returns the transcript. `Verifier.fiatShamir` is, by definition, this
  completion followed by the decision above.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Whir
open Whir Whir.ACFY24 Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor
open FreeM
open Composition.Ziren.Ark.Interleaved Composition.Ziren.Ark.Eval

namespace Composition.Ziren.Ark.Single

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The plain verifier with grinding.** It accepts a transcript exactly when every
    proof-of-work word passes and the oracle verifier accepts the transcript without grinding,
    reading the words from the transcript. -/
theorem plain_grind_accepts_iff {k c n : ℕ} (En : Encoder F) (P : IParams F k c n)
    (g : ChallengeNode plainRoles (whirSpec (whirSpec' En P)).toPlain → GrindingCheck)
    (Nonce : ChallengeNode plainRoles (whirSpec (whirSpec' En P)).toPlain → Type)
    (tr : Transcript ((whirSpec (whirSpec' En P)).toPlain.withGrinding g Nonce))
    (cl : LinearClaim F (k + c)) (o : Fin (2 ^ n) → Fin (2 ^ k) → F) :
    (∃ out, (((oracleVerifier (whir (whirSpec' En P))).toPlain.withGrinding g Nonce).verify
        (cl, o) tr).run = pure (some out)) ↔
      Transcript.GrindPasses tr ∧
      ((oracleVerifier (whir (whirSpec' En P))).verifyWith cl
        (toView _ ((whirSpec (whirSpec' En P)).ofPlainTranscript (Transcript.dropGrinding tr)))
        (o, viewMessages _ ((whirSpec (whirSpec' En P)).ofPlainTranscript
          (Transcript.dropGrinding tr)))).isSome := by
  rw [Verifier.withGrinding_verify]
  split
  · rename_i hg
    rw [OracleVerifier.toPlain_verify]
    simp only [OracleVerifier.decisionOn, (Transcript.checkGates_iff _ tr).mp hg, true_and]
    constructor
    · rintro ⟨out, ho⟩
      have := (OracleComp.pure_inj _ _).mp ho
      rw [Option.isSome_iff_exists]
      cases hv : (oracleVerifier (whir (whirSpec' En P))).verifyWith cl _ _ with
      | none => simp [hv] at this
      | some t => exact ⟨t, rfl⟩
    · intro h
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
      exact ⟨_, by rw [ht]; rfl⟩
  · rename_i hg
    constructor
    · rintro ⟨out, ho⟩
      exact absurd ((OracleComp.pure_inj _ _).mp ho) (by simp)
    · rintro ⟨hp, -⟩
      exact absurd ((Transcript.checkGates_iff _ tr).mpr hp) hg

/-- **A Ziren-accepted opening is accepted by the plain verifier with grinding.** The transcript
    `tr` of the plain protocol with grinding carries Ziren's opening: without its nonces and
    words it is the encoding of the schedule and the words, and each of its proof-of-work words
    passes. -/
theorem batch_plain_grind (h : Hashing F) (gen : ℕ → Jagged.Base) (sch : Schedule F)
    {k c n : ℕ} (P : IParams F k c n) (w : Words P) (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (root : Digest Jagged.Base) (point b : List F)
    (hs : Shaped h gen sch P sch.layers sch.firstRate) (hp : point.length = k + c)
    (hb : Binding h sch P sch.layers w (.initial [root] [b.length]) o)
    (g : ChallengeNode plainRoles (whirSpec (whirSpec' monomialEncoder P)).toPlain →
      GrindingCheck)
    (Nonce : ChallengeNode plainRoles (whirSpec (whirSpec' monomialEncoder P)).toPlain → Type)
    (tr : Transcript ((whirSpec (whirSpec' monomialEncoder P)).toPlain.withGrinding g Nonce))
    (henc : (whirSpec (whirSpec' monomialEncoder P)).ofPlainTranscript
      (Transcript.dropGrinding tr) = toTr monomialEncoder P (enc sch P sch.layers w))
    (hpow : Transcript.GrindPasses tr)
    (hB : Batch h gen sch [root] point [b]) :
    ∃ out, (((oracleVerifier (whir (whirSpec' monomialEncoder P))).toPlain.withGrinding g
      Nonce).verify (inputClaim (k + c) sch.lambda point b, o) tr).run = pure (some out) := by
  refine (plain_grind_accepts_iff monomialEncoder P g Nonce tr _ o).mpr ⟨hpow, ?_⟩
  rw [henc]
  exact ((batch_iff h gen sch P w o root point b hs hp hb).mp hB).2

/-- **Fiat–Shamir completion** (ArkLib's `complete_cached`). If the cache of the random oracle
    holds every challenge of `tr` at the key of its node for the statement `stmt`, completing
    the path of `tr` returns `tr` and leaves the cache unchanged. -/
theorem fs_complete {StmtIn : Type} {protocol : ProtocolSpec} [DecidableEq StmtIn]
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)] (stmt : StmtIn)
    (tr : Transcript protocol) (cache : (keyedChallengeSpec StmtIn protocol).QueryCache)
    (hit : ∀ e ∈ tr.challengeEntries, cache (stmt, e.1) = some e.2) :
    (simulateQ (keyedChallengeSpec StmtIn protocol).randomOracle (complete stmt tr.path)).run
      cache = pure ((⟨tr, rfl⟩ : TranscriptAt plainRoles protocol tr.path), cache) :=
  complete_cached stmt tr cache hit

/-- **The Fiat–Shamir verifier on a transcript whose challenges are in the cache.** Let `V`
    accept the transcript `tr` for `stmt`, and let the cache of the random oracle hold every
    challenge of `tr` at the key of its node. Then the Fiat–Shamir verifier, run on the proof
    whose path is the path of `tr` in the cached random-oracle world, accepts with the same
    output and leaves the state unchanged. -/
theorem fiatShamir_accepts {ι StmtIn StmtOut : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} [DecidableEq StmtIn]
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    (world : StatefulOracle unifSpec ambient)
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (tr : Transcript protocol)
    (out : StmtOut) (hacc : (V.verify stmt tr).run = pure (some out))
    (s : world.State) (cache : (keyedChallengeSpec StmtIn protocol).QueryCache)
    (hit : ∀ e ∈ tr.challengeEntries, cache (stmt, e.1) = some e.2)
    (proof : Transcript (ProtocolSpec.narg (FreeM.Path protocol)))
    (hproof : ProtocolSpec.narg.pathEquiv proof.path = tr.path) :
    (simulateQ (world.prod (.cached _)).withImports.impl
      (liftComp (V.fiatShamir.verify stmt proof).run
        (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)))).run (s, cache) =
      pure (some out, (s, cache)) := by
  rw [liftComp_fiatShamir_verify, hproof, simulateQ_bind, StateT.run_bind,
    StatefulOracle.runStage_complete]
  have hc : (simulateQ (StatefulOracle.cached (keyedChallengeSpec StmtIn protocol)).impl
      (complete stmt tr.path)).run cache =
      pure ((⟨tr, rfl⟩ : TranscriptAt plainRoles protocol tr.path), cache) :=
    complete_cached stmt tr cache hit
  rw [hc, LawfulApplicative.map_pure, LawfulMonad.pure_bind]
  show StateT.run (simulateQ _ (simulateQ _ (V.verify stmt tr).run)) (s, cache) = _
  rw [hacc, simulateQ_pure, simulateQ_pure]
  rfl

/-- **A Ziren-accepted opening is accepted by ArkLib's Fiat–Shamir verifier with grinding.**
    Let `tr` carry Ziren's opening as in `batch_plain_grind`, and let every challenge of `tr`
    (a proof-of-work word and a challenge of the plain protocol) be the answer in the cache at
    the key of its node for the statement (input claim, first word). Then the Fiat–Shamir
    transform of the plain verifier with grinding accepts the proof made of the prover messages
    of `tr`. -/
theorem batch_fiatShamir (h : Hashing F) (gen : ℕ → Jagged.Base) (sch : Schedule F)
    {k c n : ℕ} (P : IParams F k c n) (w : Words P) (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (root : Digest Jagged.Base) (point b : List F)
    (hs : Shaped h gen sch P sch.layers sch.firstRate) (hp : point.length = k + c)
    (hb : Binding h sch P sch.layers w (.initial [root] [b.length]) o)
    (g : ChallengeNode plainRoles (whirSpec (whirSpec' monomialEncoder P)).toPlain →
      GrindingCheck)
    (Nonce : ChallengeNode plainRoles (whirSpec (whirSpec' monomialEncoder P)).toPlain → Type)
    [DecidableEq (LinearClaim F (k + c) × (Fin (2 ^ n) → Fin (2 ^ k) → F))]
    [DecidableEq (ChallengeNode plainRoles
      ((whirSpec (whirSpec' monomialEncoder P)).toPlain.withGrinding g Nonce))]
    [∀ q, SampleableType (challengeSpec plainRoles
      ((whirSpec (whirSpec' monomialEncoder P)).toPlain.withGrinding g Nonce) q)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1}))
    (tr : Transcript ((whirSpec (whirSpec' monomialEncoder P)).toPlain.withGrinding g Nonce))
    (henc : (whirSpec (whirSpec' monomialEncoder P)).ofPlainTranscript
      (Transcript.dropGrinding tr) = toTr monomialEncoder P (enc sch P sch.layers w))
    (hpow : Transcript.GrindPasses tr)
    (hB : Batch h gen sch [root] point [b])
    (s : world.State) (cache : (keyedChallengeSpec _ _).QueryCache)
    (hit : ∀ e ∈ tr.challengeEntries,
      cache ((inputClaim (k + c) sch.lambda point b, o), e.1) = some e.2)
    (proof : Transcript (ProtocolSpec.narg (FreeM.Path
      ((whirSpec (whirSpec' monomialEncoder P)).toPlain.withGrinding g Nonce))))
    (hproof : ProtocolSpec.narg.pathEquiv proof.path = tr.path) :
    ∃ out, (simulateQ (world.prod (.cached _)).withImports.impl
      (liftComp ((((oracleVerifier (whir (whirSpec' monomialEncoder P))).toPlain.withGrinding g
        Nonce).fiatShamir.verify (inputClaim (k + c) sch.lambda point b, o) proof).run)
        (unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) + keyedChallengeSpec _ _)))).run (s, cache) =
      pure (some out, (s, cache)) := by
  obtain ⟨out, hacc⟩ := batch_plain_grind h gen sch P w o root point b hs hp hb g Nonce tr henc
    hpow hB
  exact ⟨out, fiatShamir_accepts world _ _ tr out hacc s cache hit proof hproof⟩

/-- Insert a message `s c` before each challenge node `c` and replace its challenge `x` by
    `lift c x`. -/
def insertTr : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (s : ∀ c, S c) → (lift : ∀ c, challengeSpec plainRoles p c → Ch c) → Transcript p →
      Transcript (p.insertMessages S Ch)
  | .pure _, _, _, _, _, _ => ⟨⟩
  | .liftBind (.message _) next, S, Ch, s, lift, ⟨x, tr⟩ =>
    ⟨x, insertTr (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x)
      (fun c => s (ChallengeNode.child (next := next) x c))
      (fun c => lift (ChallengeNode.child (next := next) x c)) tr⟩
  | .liftBind (.challenge _) next, S, Ch, s, lift, ⟨ch, tr⟩ =>
    ⟨s ⟨.inl ⟨⟩, rfl⟩, ⟨lift ⟨.inl ⟨⟩, rfl⟩ ch,
      insertTr (p := next ()) (S := ChallengeNode.restrictChild S ())
        (Ch := ChallengeNode.restrictChild Ch ())
        (fun c => s (ChallengeNode.child (next := next) () c))
        (fun c => lift (ChallengeNode.child (next := next) () c)) tr⟩⟩

theorem original_insertTr : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (s : ∀ c, S c) → (lift : ∀ c, challengeSpec plainRoles p c → Ch c) →
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) → (∀ c x, π c (lift c x) = x) →
    (tr : Transcript p) → Transcript.original π (insertTr s lift tr) = tr
  | .pure _, _, _, _, _, _, _, _ => rfl
  | .liftBind (.message _) next, _, _, _, _, _, hπ, ⟨x, tr⟩ =>
    congrArg (Sigma.mk x) (original_insertTr (p := next x) _ _ _
      (fun c y => hπ (ChallengeNode.child (next := next) x c) y) tr)
  | .liftBind (.challenge _) next, S, Ch, s, lift, π, hπ, ⟨ch, tr⟩ => by
    have e1 := hπ ⟨.inl ⟨⟩, rfl⟩ ch
    have e2 := original_insertTr (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ())
      (fun c => s (ChallengeNode.child (next := next) () c))
      (fun c => lift (ChallengeNode.child (next := next) () c))
      (fun c => π (ChallengeNode.child (next := next) () c))
      (fun c y => hπ (ChallengeNode.child (next := next) () c) y) tr
    simp only [insertTr, Transcript.original]
    rw [e2]
    exact congrArg (fun z => (⟨z, tr⟩ : Transcript (.liftBind (.challenge _) next))) e1

theorem gates_insertTr : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (s : ∀ c, S c) → (lift : ∀ c, challengeSpec plainRoles p c → Ch c) →
    (gate : ∀ c, Ch c → Prop) → (∀ c x, gate c (lift c x)) →
    (tr : Transcript p) → Transcript.Gates gate (insertTr s lift tr)
  | .pure _, _, _, _, _, _, _, _ => trivial
  | .liftBind (.message _) next, _, _, _, _, _, hg, ⟨x, tr⟩ =>
    gates_insertTr (p := next x) _ _ _
      (fun c y => hg (ChallengeNode.child (next := next) x c) y) tr
  | .liftBind (.challenge _) next, _, _, _, _, _, hg, ⟨ch, tr⟩ =>
    ⟨hg ⟨.inl ⟨⟩, rfl⟩ ch, gates_insertTr (p := next ()) _ _ _
      (fun c y => hg (ChallengeNode.child (next := next) () c) y) tr⟩

/-- **Every oracle transcript has a transcript with grinding above it.** Given nonces and, at
    each challenge node, a proof-of-work word that passes, there is a transcript of the plain
    protocol with grinding whose words pass and which gives back the oracle transcript. -/
theorem exists_grinded (p : OracleProtocolSpec)
    (g : ChallengeNode plainRoles p.toPlain → GrindingCheck)
    (Nonce : ChallengeNode plainRoles p.toPlain → Type) (nonce : ∀ c, Nonce c)
    (word : ∀ c, (g c).Word) (hword : ∀ c, (g c).pass (word c) = true)
    (T : OracleTranscript p) :
    ∃ tr : Transcript (p.toPlain.withGrinding g Nonce),
      p.ofPlainTranscript (Transcript.dropGrinding tr) = T ∧ Transcript.GrindPasses tr := by
  refine ⟨insertTr nonce (fun c x => (word c, x)) (p.toPlainTranscript T), ?_, ?_⟩
  · rw [Transcript.dropGrinding, original_insertTr _ _ _ (fun _ _ => rfl)]
    exact OracleProtocolSpec.ofPlainTranscript_toPlainTranscript p T
  · exact gates_insertTr nonce (fun c x => (word c, x)) (fun c x => (g c).pass x.1 = true)
      (fun c _ => hword c) _

end Composition.Ziren.Ark.Single
