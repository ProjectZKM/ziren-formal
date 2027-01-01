import Claims.Settlement
import Claims.Circuits
import Composition.BitVM.Operator

/-! The link between the operator proof and the transaction graph. The
settlement claims say which Bitcoin transactions exclude which. The circuit
claims say what an accepted operator proof attests. Here an assertion that is
not contested on connector D within the timelocks is shown to carry the
public values of an accepted operator proof for its own graph, and a
successful unhappy-path settlement inherits what that proof attests.

The assumptions are named: the proof system for the operator program
(`Operator.Sound`), the garbled-circuit verifier (`Garbled`), the honest
challengers (`Challengers`), the relative locks of `bitvm_take2` and the
premises of the settlement claims. The script models and their limits are in
`Projects/BitVMNode/Assert/README.md`. -/
open BitVM.Graph BitVM.Timelocks Composition.BitVM
open BitVM.Circuits
open BitVM.Circuits.Sha256 (Bytes sha256)
open BitVM.Circuits.Merkle (Collision)
open BitVM.Assert

namespace Formal

variable {w v : Nat} {α : Type} {id : Tx w v → α} {history : List (Tx w v)}
variable {K S PV Seq L : Type} {P : Prims K S} {s : Setup K} {a p : Bytes} {pre : List Bytes}
variable {opened : Fin v → Prop} {accepts : Bytes → Prop}

/-- The script decisions that the link reads. The pubin-disprove leaf of
Connector D accepts exactly a signed guest public input and a signed assertion
that disagree on the constant, on the commitment `x_d`, or on a watchtower
whose acknowledgement hashlock a supplied preimage opens while its bit is
clear. -/
theorem assert_pubin_leaf (P : Prims K S) (pubinKey assertKey : K) (constant : Bytes)
    (hashlocks : List Bytes) (pubin : Bytes) (pubinSig : S) (assertion : Bytes) (assertSig : S)
    (pre : List Bytes) :
    pubinLeaf P pubinKey assertKey constant hashlocks pubin pubinSig assertion assertSig pre = true ↔
      P.wots pubinKey pubin pubinSig = true ∧ P.wots assertKey assertion assertSig = true ∧
      pre.length = hashlocks.length ∧
      (segment 1 pubin ≠ constant ∨ segment 2 assertion ≠ P.commit pubin ∨
        ∃ i < hashlocks.length, P.hash160 (pre.getD i []) = hashlocks.getD i [] ∧
          mapBit (segment 2 pubin) i = false) :=
  pubinLeaf_iff P pubinKey assertKey constant hashlocks pubin pubinSig assertion assertSig pre

/-- The labels a verifier connector accepts are the labels of the asserted
bits: on every wire the label opens the true hash when the bit of the signed
assertion is one, and the false hash when it is zero. -/
theorem assert_labels (P : Prims K S) (wires : List (Bytes × Bytes)) (labels : List Bytes)
    (assertion : Bytes) (h : labelsOk P wires labels assertion = true) :
    labels.length = wires.length ∧ ∀ k < wires.length,
      P.hash160 (labels.getD k []) =
        if wireBit assertion k = true then (wires.getD k ([], [])).1
        else (wires.getD k ([], [])).2 :=
  labels_sound P wires labels assertion h

/-- A confirmed spend of connector D within one of the two response budgets
of `bitvm_take2`. The spend is arbitrary. -/
def Contested (n : Network) (c : TimelockConfig) (history : List (Tx w v))
    (height : Tx w v → Nat) : Prop :=
  ∃ spend ∈ history, ((.operator_assert : Tx w v), v) ∈ inputs spend ∧ ∃ verified,
    (verified ≤ height .operator_assert + 1 + action n ∧
      height spend ≤ verified + disprove_timelock_blocks n c + action n) ∨
    (∃ committed,
      committed < height .watchtower_challenge_init + operator_commit_timelock_blocks n c ∧
      verified ≤ committed + reaction n + inclusion n ∧
      height spend ≤ verified + disprove_timelock_blocks n c + inclusion n + safety n)

/-- Honest challengers. `a` is the assertion in the witness of the confirmed
Assert, `p` the guest public input in the witness of the confirmed operator
commitment, and `pre` holds the acknowledgement preimages that are on
Bitcoin, one slot per watchtower. `opened i` says that the prover connector
of verifier `i` was spent through a hashlock of its final messages.

`pubin`: when the pubin-disprove leaf is satisfiable with these values,
connector D is spent within a response budget. `verifier`: some verifier
publishes its labels, and unless the operator opens a hashlock of that
verifier's prover connector, connector D is spent within a response budget,
which is what the pre-signed Disprove does after the prover-connector lock. -/
structure Challengers (n : Network) (c : TimelockConfig) (history : List (Tx w v))
    (height : Tx w v → Nat) (P : Prims K S) (s : Setup K) (a p : Bytes) (pre : List Bytes)
    (opened : Fin v → Prop) : Prop where
  pubin : disputable P s.constant s.hashlocks p a pre = true → Contested n c history height
  verifier : ∃ i : Fin v, .verifier_asserts i ∈ history ∧ (opened i ∨ Contested n c history height)

/-- Soundness of the garbled-circuit verifier. After a verifier published the
labels of the asserted bits, a preimage of a hashlock of its final messages
appears on Bitcoin only if the assertion extends to an accepted proof. -/
def Garbled (history : List (Tx w v)) (opened : Fin v → Prop) (accepts : Bytes → Prop)
    (a : Bytes) : Prop :=
  ∀ i : Fin v, .verifier_asserts i ∈ history → opened i → accepts a

/-- An assertion whose Take2 confirms was not contestable. With honest
challengers, a sound garbled-circuit verifier and the relative locks of
`bitvm_take2`, the assertion extends to an accepted proof and the
pubin-disprove leaf is not satisfiable with the values on Bitcoin. -/
theorem operator_undisputed (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
    (valid : SingleSpend id history) (height : Tx w v → Nat)
    (csv : .take2 ∈ history →
      take2Height n c (height .operator_assert) (height .watchtower_challenge_init) ≤ height .take2)
    (honest : Challengers n c history height P s a p pre opened)
    (garbled : Garbled history opened accepts a) (taken : .take2 ∈ history) :
    accepts a ∧ disputable P s.constant s.hashlocks p a pre = false := by
  have none : ¬ Contested n c history height := fun ⟨spend, hs, hD, verified, hr⟩ =>
    bitvm_take2 n c ok valid height csv spend hs hD verified hr taken
  obtain ⟨i, hi, ho | hc⟩ := honest.verifier
  · refine ⟨garbled i hi ho, ?_⟩
    by_contra hd
    exact none (honest.pubin (by simpa using hd))
  · exact absurd hc none

/-- The other direction. An assertion that does not extend to an accepted
proof, or whose public values the pubin-disprove leaf can contest, is
answered on connector D within a response budget. Take2 does not confirm, and
no unhappy-path settlement of the graph succeeds under the chain premises. -/
theorem operator_disputed (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
    (valid : SingleSpend id history) (height : Tx w v → Nat)
    (csv : .take2 ∈ history →
      take2Height n c (height .operator_assert) (height .watchtower_challenge_init) ≤ height .take2)
    (honest : Challengers n c history height P s a p pre opened)
    (garbled : Garbled history opened accepts a)
    (bad : ¬ accepts a ∨ disputable P s.constant s.hashlocks p a pre = true) :
    Contested n c history height ∧ .take2 ∉ history ∧
      ∀ (digest : List UInt8 → α) (call : Invocation α) (out : Writes),
        Chain id call history → Posted id call → ¬ Success digest call out := by
  have contested : Contested n c history height := by
    rcases bad with hn | hd
    · obtain ⟨i, hi, ho | hc⟩ := honest.verifier
      · exact absurd (garbled i hi ho) hn
      · exact hc
    · exact honest.pubin hd
  have free : .take2 ∉ history := by
    obtain ⟨spend, hs, hD, verified, hr⟩ := contested
    exact bitvm_take2 n c ok valid height csv spend hs hD verified hr
  exact ⟨contested, free, fun digest call out chain posted paid =>
    free (settlement_excludes chain valid posted paid).1⟩

/-- The run behind an uncontested assertion. Add the proof-system assumption
for the operator program and the setup of the graph. Then the guest public
input on Bitcoin is the committed output of a run of the operator model whose
graph id, genesis, Gateway, challenge-init transaction and watchtower keys are
those of the graph, and the bitmap of that run has the bit of every
watchtower whose acknowledgement preimage is on Bitcoin. The alternatives are
a collision of SHA-256 or of the commitment of the scripts. -/
theorem operator_assertion {env : LightModel.Env PV Seq L} (n : Network) (c : TimelockConfig)
    (ok : validate_timelock_config n c) (valid : SingleSpend id history) (height : Tx w v → Nat)
    (csv : .take2 ∈ history →
      take2Height n c (height .operator_assert) (height .watchtower_challenge_init) ≤ height .take2)
    (honest : Challengers n c history height P s a p pre opened)
    (garbled : Garbled history opened accepts a) (sized : s.Sized)
    (sound : Operator.Sound env P.commit accepts) (taken : .take2 ∈ history) :
    Collision sha256 ∨ Collision P.commit ∨
      ∃ req hp cp sp spv out, LightModel.propose env req hp cp sp spv = some out ∧
        Operator.Typed req ∧ p = publicValues out ∧
        req.graphId = s.graphId ∧ req.genesis = s.genesis ∧ req.gateway = s.gateway ∧
        req.initTxid = s.initTxid ∧ req.keys = s.keys ∧
        ∀ i < s.hashlocks.length, i < 256 →
          P.hash160 (pre.getD i []) = s.hashlocks.getD i [] → out.included.testBit i = true := by
  obtain ⟨hacc, clean⟩ := operator_undisputed n c ok valid height csv honest garbled taken
  exact Operator.undisputed sized sound hacc clean

/-- What a successful unhappy-path settlement inherits from the operator
proof. Under the premises of `settlement_excludes`, of `operator_assertion`
and of `circuit_operator`: the chain claim for the genesis of the graph is
attested, the best block hash signed on Bitcoin is the tip of that header
chain, the withdrawal leaf of the graph's Gateway and graph id verified
against the accumulator of the attested state, and for every watchtower whose
acknowledgement preimage is on Bitcoin the run answered a challenge of that
watchtower. -/
theorem operator_settlement {env : LightModel.Env PV Seq L} [DecidableEq Seq]
    {digest : List UInt8 → α} {call : Invocation α} {out : Writes}
    (chain : Chain id call history) (posted : Posted id call) (paid : Success digest call out)
    (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
    (valid : SingleSpend id history) (height : Tx w v → Nat)
    (csv : .take2 ∈ history →
      take2Height n c (height .operator_assert) (height .watchtower_challenge_init) ≤ height .take2)
    (honest : Challengers n c history height P s a p pre opened)
    (garbled : Garbled history opened accepts a) (sized : s.Sized)
    (sound : Operator.Sound env P.commit accepts)
    {encode : CommitModel.Output Seq → PV}
    (zk : CommitChain.ZkSound env.crypto ⟨env.verify, env.decodeCommit, encode⟩
      LightModel.rootCommitProgramId)
    (strip : ∀ t, env.crypto.txid t.strip = env.crypto.txid t) :
    Collision sha256 ∨ Collision P.commit ∨
      ∃ req spv b r light, Watchtower.Attested env s.genesis spv b r light ∧
        req.graphId = s.graphId ∧ req.genesis = s.genesis ∧ req.gateway = s.gateway ∧
        req.initTxid = s.initTxid ∧ req.keys = s.keys ∧
        p = publicValues ⟨b.header.state.best, s.constant, req.included⟩ ∧
        b.state.state.withdrawals.verifyProof (StateModel.withdrawalLeaf s.gateway s.graphId)
          req.withdrawalIndex req.withdrawalPath = true ∧
        ∀ i < s.hashlocks.length, i < 256 →
          P.hash160 (pre.getD i []) = s.hashlocks.getD i [] →
          ∃ ch ∈ req.challenges, ch.nodeIndex = i ∧ Operator.Answered env b req ch := by
  have taken := (settlement_excludes chain valid posted paid).1
  rcases operator_assertion n c ok valid height csv honest garbled sized sound taken with
    h | h | ⟨req, hp, cp, sp, spv, o, hrun, _, hpub, e1, e2, e3, e4, e5, hbits⟩
  · exact .inl h
  · exact .inr (.inl h)
  obtain ⟨b, r, light, att, ho, hw, hmap, hall⟩ := circuit_operator zk strip hrun
  refine .inr (.inr ⟨req, spv, b, r, light, e2 ▸ att, e1, e2, e3, e4, e5, ?_, ?_, ?_⟩)
  · rw [hpub, ho, Setup.constant, e1, e2, e3, e4, e5]
  · rw [← e1, ← e3]; exact hw
  · intro i hi h256 hopen
    have hbit := hbits i hi h256 hopen
    rw [ho] at hbit
    obtain ⟨ch, hch, hidx⟩ := (hmap i h256).mp hbit
    exact ⟨ch, hch, hidx, hall ch hch⟩

/-- The withdrawal behind a successful unhappy-path settlement. Add the
executor assumption and the proof-system assumption for the state program
that the latest commitment authorizes, run from the initial program history.
Then the Gateway and the graph id of the settled graph have the status
`Processing` in the post-state of a block of the EVM history that the
attested state output summarizes. The alternatives are a collision of SHA-256
or of the commitment of the scripts, and two headers with one hash. -/
theorem operator_settlement_withdrawal {env : LightModel.Env PV Seq L} [DecidableEq Seq]
    {B L' : Type} {digest : List UInt8 → α} {call : Invocation α} {out : Writes}
    (chain : Chain id call history) (posted : Posted id call) (paid : Success digest call out)
    (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
    (valid : SingleSpend id history) (height : Tx w v → Nat)
    (csv : .take2 ∈ history →
      take2Height n c (height .operator_assert) (height .watchtower_challenge_init) ≤ height .take2)
    (honest : Challengers n c history height P s a p pre opened)
    (garbled : Garbled history opened accepts a) (sized : s.Sized)
    (sound : Operator.Sound env P.commit accepts)
    {encode : CommitModel.Output Seq → PV}
    (zk : CommitChain.ZkSound env.crypto ⟨env.verify, env.decodeCommit, encode⟩
      LightModel.rootCommitProgramId)
    (strip : ∀ t, env.crypto.txid t.strip = env.crypto.txid t)
    {sEnv : StateModel.Env B L'} {sem : StateChain.Semantics B} (f : StateChain.Faithful sEnv sem)
    {pr : StateModel.Proofs PV} (hv : pr.verify = env.verify) (hd : pr.decode = env.decodeState) :
    Collision sha256 ∨ Collision P.commit ∨
      ∃ spv b r light, Watchtower.Attested env s.genesis spv b r light ∧
        segment 0 p = b.header.state.best ∧
        ∀ _ : StateChain.ZkSound sEnv pr r.ids.state,
          b.state.history = StateModel.initialHistory →
          Collision sha256 ∨ StateChain.Clash sEnv.hash ∨ ∃ G n0 steps,
            StateChain.History sEnv sem G n0 steps ∧
            StateChain.Summarizes sEnv b.state.state G n0 steps ∧
            ((∀ st ∈ steps, ∀ w ∈ st.withdrawals, w.gateway.length = 20 ∧ w.graph.length = 16) →
              ∃ st ∈ steps, sem.Valid st.block st.header ∧
                StateChain.Processing sEnv sem st.block ⟨s.gateway, s.graphId⟩) := by
  have taken := (settlement_excludes chain valid posted paid).1
  rcases operator_assertion n c ok valid height csv honest garbled sized sound taken with
    h | h | ⟨req, hp, cp, sp, spv, o, hrun, typed, hpub, e1, e2, e3, _, _, _⟩
  · exact .inl h
  · exact .inr (.inl h)
  obtain ⟨b, r, light, att, hbest, hproc⟩ := circuit_operator_withdrawal zk strip hrun f hv hd
    typed.2.2.1 typed.1 typed.2.2.2.2.2.2
  have hlen : o.best.length = 32 := by
    rw [Operator.propose_out hrun]; exact typed.2.2.2.2.2.1
  have hcon : o.constant.length = 32 := by
    rw [Operator.propose_out hrun]; exact Sha256.sha256_length _
  refine .inr (.inr ⟨spv, b, r, light, e2 ▸ att, ?_, ?_⟩)
  · rw [hpub, (publicValues_parts o hlen hcon).1, hbest]
  · rw [e1, e3] at hproc
    exact hproc

/-- The premises of `operator_assertion` hold together, in the toy environment
of the circuit examples: default regtest timelocks, a history with one
verifier assertion and Take2, a verifier whose hashlock the operator opened,
and a proof system that accepts the one assertion that commits to the output
of the accepted run. -/
theorem operator_premises : ∃ (height : Tx 1 1 → Nat) (history : List (Tx 1 1)),
    validate_timelock_config .Regtest (default_timelock_config .Regtest) ∧
    SingleSpend (fun t => t) history ∧
    (.take2 ∈ history →
      take2Height .Regtest (default_timelock_config .Regtest) (height .operator_assert)
        (height .watchtower_challenge_init) ≤ height .take2) ∧
    Challengers .Regtest (default_timelock_config .Regtest) history height Operator.Toy.prims
      Operator.Toy.setup Operator.Toy.assertion (publicValues Operator.Toy.out) [[7]]
      (fun _ => True) ∧
    Garbled history (fun _ => True) (· = Operator.Toy.assertion) Operator.Toy.assertion ∧
    Operator.Toy.setup.Sized ∧
    Operator.Sound (Watchtower.Toy.env 7) Operator.Toy.prims.commit (· = Operator.Toy.assertion) ∧
    .take2 ∈ history := by
  refine ⟨fun t => match t with | .take2 => 200000 | _ => 0, [.verifier_asserts 0, .take2],
    defaults _, by simp [SingleSpend, spent, inputs], fun _ => by decide +kernel,
    ⟨fun h => ?_, ⟨0, by simp, .inl trivial⟩⟩, fun _ _ _ => rfl, Operator.Toy.example_clean.1,
    Operator.Toy.example_sound, by simp⟩
  rw [Operator.Toy.example_clean.2.1] at h
  exact absurd h (by simp)

end Formal
