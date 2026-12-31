import Projects.BitVMNode.Circuits.OperatorModel
import Projects.BitVMNode.Circuits.Watchtower

/-! The operator proof. The specification says what the three public values
mean: the best block hash is the tip of the header chain behind an attested
claim for the operator's genesis, the constant commits to the graph, the
genesis, the Gateway, the challenge-init transaction and the watchtower keys,
and the bitmap is the set of watchtowers whose challenge the proof answered.
An answered challenge is a transaction in the operator's chain that spends the
watchtower's connector with the watchtower's signature. If it carries an
accepted proof of the authorized watchtower program for this graph and this
genesis, the operator's chain has at least its work and commitment height. -/

set_option linter.deprecated false

namespace BitVM.Circuits.Operator
open Sha256 (Bytes sha256 sha256_length)
open Merkle (Collision)
open CommitModel (Crypto Tx)
open CommitChain (Record)
open LightModel Watchtower

/-! ### Specification -/

/-- A challenge of watchtower `ch.nodeIndex` that the proof answered. -/
structure Answered {PV Seq L : Type} (env : Env PV Seq L) (b : Base Seq) (req : Request)
    (ch : Challenge) : Prop where
  /-- The transaction passed the inclusion check at a height of the chain. -/
  included : ∃ h, spvHeight env.crypto ch.spv b.header.state.mmr = some h ∧
    h ≤ b.header.state.height
  /-- One input spends the watchtower's connector of the challenge-init
  transaction, the supplied previous outputs are those of transactions with
  the ids the inputs name, and the Taproot script-path check for the
  watchtower's key passed on that input. -/
  signed : ∃ key init prevOuts idx input out, req.keys[ch.nodeIndex]? = some key ∧
    req.initTx = some init ∧ env.crypto.txid init = req.initTxid ∧
    ch.spv.tx.inputs[idx]? = some input ∧ input.prevTxid = req.initTxid ∧
    input.vout = 2 * ch.nodeIndex ∧ init.outputs[2 * ch.nodeIndex]? = some out ∧
    checkedPrevouts env.crypto ch.spv.tx ch.prevTxs = some prevOuts ∧ prevOuts[idx]? = some out ∧
    env.taprootOk ([32] ++ key ++ [172]) ch.spv.tx idx prevOuts key = true
  /-- A carried proof of the authorized watchtower program for this graph and
  genesis claims at most the operator's work and commitment height. -/
  claim : ∀ graph pf, env.carried ch.spv.tx = some (graph, pf) →
    env.verify pf.proof pf.publicValues pf.vkHash pf.version =
      some b.commit.state.ids.watchtower → graph = req.graphId →
    (env.decodeWatch pf.publicValues).genesis = req.genesis →
    (env.decodeWatch pf.publicValues).work ≤ b.header.state.totalWork ∧
      (env.decodeWatch pf.publicValues).height ≤ b.height

/-! ### The model meets the specification -/

theorem challenge_sound {PV Seq L : Type} {env : Env PV Seq L} {b : Base Seq} {req : Request}
    {ch : Challenge} (txid : (req.initTx.map env.crypto.txid).getD req.initTxid = req.initTxid)
    (h : (challenge env b req.graphId req.genesis req.initTxid req.initTx req.keys ch).isSome =
      true) : Answered env b req ch := by
  simp only [Option.isSome_iff_exists, challenge, Option.bind_eq_bind, Option.bind_eq_some_iff,
    check_some, exists_const] at h
  obtain ⟨height, hspv, hle, idx, hidx, prevOuts, hprev, init, hinit, out, hout, key, hkey, _,
    hsame, htap, hclaim⟩ := h
  obtain ⟨hlt, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
  simp only [decide_eq_true_eq] at hp
  rw [hinit] at txid
  refine ⟨⟨height, hspv, hle⟩, ⟨key, init, prevOuts, idx, ch.spv.tx.inputs[idx], out, hkey, hinit,
    txid, by simp, hp.1, hp.2, hout, hprev, hsame, htap⟩, ?_⟩
  intro graph pf hc hv hg hgen
  unfold claimPasses at hclaim
  simp only [hc, hv, hg, ne_eq, not_true_eq_false, or_self, if_false] at hclaim
  exact (Thresholds.claim_check _ _ _ _).mp hclaim hgen

/-- An accepted operator run. Its claim is attested as a watchtower's is, its
outputs are the tip of that header chain, the constant and the bitmap, the
withdrawal leaf of its Gateway and graph verified against the accumulator of
the state output, the bitmap is the set of challenge indices, and every
challenge was answered. -/
theorem propose_sound {PV Seq L : Type} [DecidableEq Seq] {env : Env PV Seq L}
    {encode : CommitModel.Output Seq → PV}
    (zk : CommitChain.ZkSound env.crypto ⟨env.verify, env.decodeCommit, encode⟩ rootCommitProgramId)
    (strip : ∀ t, env.crypto.txid t.strip = env.crypto.txid t) {req : Request}
    {hp cp sp : Proof PV} {spv : Spv} {out : OperatorOutput}
    (h : propose env req hp cp sp spv = some out) :
    ∃ b r light, Attested env req.genesis spv b r light ∧
      out = ⟨b.header.state.best,
        operatorConstant req.graphId req.genesis req.gateway req.initTxid req.keys, req.included⟩ ∧
      b.state.state.withdrawals.verifyProof (StateModel.withdrawalLeaf req.gateway req.graphId)
        req.withdrawalIndex req.withdrawalPath = true ∧
      IndicesOk req.included req.keys.length (req.challenges.map (·.nodeIndex)) ∧
      ∀ ch ∈ req.challenges, Answered env b req ch := by
  simp only [propose, Option.bind_eq_bind, Option.bind_eq_some_iff, check_some, Option.pure_def,
    Option.some.injEq, exists_const] at h
  obtain ⟨b, hb, hidx, htx, _, hall, hw, hbest, rfl⟩ := h
  obtain ⟨r, light, att⟩ := base_sound zk strip hb
  exact ⟨b, r, light, att, by rw [hbest], hw, hidx, fun ch hch => challenge_sound htx (hall ch hch)⟩

/-- The bitmap names exactly the watchtowers whose challenge was supplied. -/
theorem bitmap_iff {included count : Nat} {challenges : List Challenge}
    (h : IndicesOk included count (challenges.map (·.nodeIndex))) (i : Nat) (hi : i < 256) :
    included.testBit i = true ↔ ∃ ch ∈ challenges, ch.nodeIndex = i := by
  rw [h.2.2.2.2 i hi]
  simp

/-- The assumption about the proof system for the watchtower program `W`: an
accepted proof attests a run of the watchtower model, and the 68 carried
bytes decode to what was committed. -/
structure WatchSound {PV Seq L : Type} (env : Env PV Seq L) (W : Bytes) where
  encode : WatchOutput → PV
  exec : ∀ p pv vk ver, env.verify p pv vk ver = some W →
    ∃ genesis hp cp sp spv out, watch env genesis hp cp sp spv = some out ∧ pv = encode out
  roundtrip : ∀ o, env.decodeWatch (encode o) = o

/-- An answered challenge that carries an accepted proof of the authorized
watchtower program for the operator's graph: the proof's claim is attested,
and when it is for the operator's genesis the operator's chain has at least
its work and its commitment height. -/
theorem answered_claim {PV Seq L : Type} [DecidableEq Seq] {env : Env PV Seq L}
    {encode : CommitModel.Output Seq → PV}
    (zk : CommitChain.ZkSound env.crypto ⟨env.verify, env.decodeCommit, encode⟩ rootCommitProgramId)
    (strip : ∀ t, env.crypto.txid t.strip = env.crypto.txid t) {b : Base Seq} {req : Request}
    {ch : Challenge} (ans : Answered env b req ch)
    (ws : WatchSound env b.commit.state.ids.watchtower) {pf : Proof PV}
    (hc : env.carried ch.spv.tx = some (req.graphId, pf))
    (hv : env.verify pf.proof pf.publicValues pf.vkHash pf.version =
      some b.commit.state.ids.watchtower) :
    ∃ spv' b' r' light', Attested env (env.decodeWatch pf.publicValues).genesis spv' b' r' light' ∧
      (env.decodeWatch pf.publicValues).work = b'.header.state.totalWork ∧
      (env.decodeWatch pf.publicValues).height = b'.height ∧
      ((env.decodeWatch pf.publicValues).genesis = req.genesis →
        b'.header.state.totalWork ≤ b.header.state.totalWork ∧ b'.height ≤ b.height) := by
  obtain ⟨genesis, hp', cp', sp', spv', out, hw, hpv⟩ := ws.exec _ _ _ _ hv
  obtain ⟨b', r', light', att, rfl⟩ := watch_sound zk strip hw
  have hd : env.decodeWatch pf.publicValues = ⟨b'.header.state.totalWork, b'.height, genesis⟩ := by
    rw [hpv, ws.roundtrip]
  refine ⟨spv', b', r', light', by rw [hd]; exact att, by rw [hd], by rw [hd], fun hg => ?_⟩
  have := ans.claim _ pf hc hv rfl hg
  rwa [hd] at this

/-! ### The constant determines what it commits to -/

theorem flatten_inj : ∀ a b : List Bytes, (∀ x ∈ a, x.length = 32) → (∀ x ∈ b, x.length = 32) →
    a.flatten = b.flatten → a = b
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hb, h => by
    have := congrArg List.length h
    simp [hb y (by simp)] at this
    omega
  | x :: xs, [], ha, _, h => by
    have := congrArg List.length h
    simp [ha x (by simp)] at this
  | x :: xs, y :: ys, ha, hb, h => by
    simp only [List.flatten_cons] at h
    obtain ⟨e1, e2⟩ := List.append_inj h (by rw [ha x (by simp), hb y (by simp)])
    rw [e1, flatten_inj xs ys (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) e2]

/-- Equal constants commit to the same graph id, genesis, Gateway,
challenge-init transaction id and watchtower keys, unless SHA-256 collides.
The lengths are those of the arrays in the program. -/
theorem constant_inj {g g' ge ge' gw gw' it it' : Bytes} {keys keys' : List Bytes}
    (l : g.length = 16 ∧ ge.length = 32 ∧ gw.length = 20 ∧ it.length = 32 ∧
      ∀ x ∈ keys, x.length = 32)
    (l' : g'.length = 16 ∧ ge'.length = 32 ∧ gw'.length = 20 ∧ it'.length = 32 ∧
      ∀ x ∈ keys', x.length = 32)
    (h : operatorConstant g ge gw it keys = operatorConstant g' ge' gw' it' keys') :
    Collision sha256 ∨ (g = g' ∧ ge = ge' ∧ gw = gw' ∧ it = it' ∧ keys = keys') := by
  unfold operatorConstant at h
  by_cases e : Guest.tag "bitvm/operator-constant/v4" ++ g ++ ge ++ gw ++ it ++
      [keys.length / 256 % 256, keys.length % 256] ++ keys.flatten =
      Guest.tag "bitvm/operator-constant/v4" ++ g' ++ ge' ++ gw' ++ it' ++
      [keys'.length / 256 % 256, keys'.length % 256] ++ keys'.flatten
  · right
    obtain ⟨e, hk⟩ := List.append_inj e (by simp [l.1, l.2.1, l.2.2.1, l.2.2.2.1, l'.1, l'.2.1,
      l'.2.2.1, l'.2.2.2.1])
    obtain ⟨e, _⟩ := List.append_inj' e rfl
    obtain ⟨e, h4⟩ := List.append_inj' e (by rw [l.2.2.2.1, l'.2.2.2.1])
    obtain ⟨e, h3⟩ := List.append_inj' e (by rw [l.2.2.1, l'.2.2.1])
    obtain ⟨e, h2⟩ := List.append_inj' e (by rw [l.2.1, l'.2.1])
    obtain ⟨_, h1⟩ := List.append_inj' e (by rw [l.1, l'.1])
    exact ⟨h1, h2, h3, h4, flatten_inj _ _ l.2.2.2.2 l'.2.2.2.2 hk⟩
  · exact .inl ⟨_, _, e, h⟩

/-! ### A satisfiable instance and rejected inputs -/

open Watchtower.Toy in
/-- A request that answers the challenge of watchtower 0. -/
def request (included : Nat) (challenges : List Challenge) : Request :=
  { included := included, graphId := graph, genesis := CommitChain.toyTxid commitTx,
    gateway := gateway, withdrawalIndex := 0, withdrawalPath := [],
    initTxid := CommitChain.toyTxid initTx, initTx := some initTx,
    keys := [List.replicate 32 1], challenges := challenges,
    committed := Model.computeBlockHash block }

open Watchtower.Toy in
def answer : Challenge :=
  ⟨0, ⟨challengeTx, 1, [CommitChain.toyTxid commitTx], block, 0, []⟩, [initTx]⟩

open Watchtower.Toy in
/-- Accepted: the challenge carries a claim with the operator's work. -/
theorem example_accepted :
    (propose (env 7) (request 1 [answer]) (proof 0) (proof 1) (proof 2) commitSpv).isSome =
      true := by
  decide +kernel

open Watchtower.Toy in
/-- Rejected: a claim with more work, a bitmap that omits the supplied
challenge, a bitmap that names a watchtower without a challenge, and a
withdrawal of another graph. -/
theorem example_rejected :
    (propose (env 8) (request 1 [answer]) (proof 0) (proof 1) (proof 2) commitSpv).isNone = true ∧
    (propose (env 7) (request 0 [answer]) (proof 0) (proof 1) (proof 2) commitSpv).isNone = true ∧
    (propose (env 7) (request 1 []) (proof 0) (proof 1) (proof 2) commitSpv).isNone = true ∧
    (propose (env 7) { request 1 [answer] with graphId := List.replicate 16 5 } (proof 0)
      (proof 1) (proof 2) commitSpv).isNone = true := by
  decide +kernel

end BitVM.Circuits.Operator
