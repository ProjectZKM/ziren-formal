import Projects.BitVMNode.Circuits.Guest
import Projects.BitVMNode.Circuits.Thresholds
import Projects.BitVMNode.Circuits.Extracted
import Projects.BitVMNode.Circuits.CommitChain
import Projects.BitVMNode.Circuits.StateChain
import Projects.BitVMNode.Circuits.Watchtower
import Projects.BitVMNode.Circuits.Operator
import Composition.BitVM.Circuits

/-! The bitvm-node guest programs: header-chain, commit-chain, state-chain, watchtower and operator.
Bitcoin header rules, inclusion proofs, recursion, thresholds, and what an
accepted proof of each program attests. The models and their limits are in
`Projects/BitVMNode/Circuits/README.md`. -/
open BitVM.Circuits BitVM.Circuits.Sha256 BitVM.Circuits.Consensus BitVM.Circuits.Model
open BitVM.Circuits.Target BitVM.Circuits.HeaderChain BitVM.Circuits.Merkle

namespace Formal

/-- `check_hash_valid` accepts exactly the hashes at most the target, and
`bits_to_target` decodes canonical bits as Bitcoin Core does. -/
theorem circuit_pow (hash : Bytes) (bits : Nat) (hl : hash.length = 32)
    (hb : ∀ x ∈ hash, x < 256) (sign : bits / 2 ^ 23 % 2 = 0) :
    bitsToTarget bits = target bits ∧
      (checkHashValid hash (beBytes 32 (target bits)) = true ↔ leNat hash ≤ target bits) := by
  refine ⟨bitsToTarget_eq bits sign, checkHashValid_iff hash _ hl hb ?_⟩
  unfold target
  split
  · exact lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))
  · exact Nat.mod_lt _ (by norm_num)

/-- The retarget of `calculate_new_difficulty` is `CalculateNextWorkRequired`
on mainnet and signet for canonical bits within the limit, and its result is
again canonical and within the limit. -/
theorem circuit_retarget {n : Network} (pl : Plain n) (first last bits : Nat)
    (c : Canonical (maxAttainable n) bits) :
    calculateNewDifficulty n first last bits = nextWork (params n) bits first last ∧
      Canonical (maxAttainable n) (calculateNewDifficulty n first last bits) :=
  ⟨calculateNewDifficulty_eq n (params n) first last bits (params_timespan n) (params_limit n)
      (attainable_le pl) (flat pl) (c.mono (attainable_le pl)),
    calculateNewDifficulty_canonical n first last bits⟩

/-- `calculate_work` is `GetBlockProof` for even positive targets. -/
theorem circuit_work (t : Nat) (h : t + 1 < 2 ^ 256) (h0 : 0 < t) (he : t % 2 = 0) :
    calculateWork t = blockProof t :=
  calculateWork_even t h h0 he

/-- After any sequence of successful `apply_blocks` calls from the genesis
state on mainnet or signet, every consumed header links to its parent, has the
bits Bitcoin Core requires, meets its target and passed the padded median rule.
The state holds the tip, the height, the next bits, the wrapping work sum and
the MMR of the block hashes. -/
theorem circuit_header_chain {n : Network} (pl : Plain n) {s : ChainState} {chain : List Header}
    (r : Reach n s chain) : Sound n s chain :=
  sound pl r

/-- An accepted chain whose first eleven blocks are valid and whose targets are
non-zero is valid for the specified Bitcoin Core header rules. -/
theorem circuit_header_valid {n : Network} (pl : Plain n) (chain : List Header)
    (a : Accepted n chain) (h0 : ∀ h ∈ chain, target h.bits ≠ 0)
    (first : Valid (params n) (maxBits n) (chain.take 11)) :
    Valid (params n) (maxBits n) chain :=
  accepted_valid pl chain a h0 first

/-- A verified Merkle path ends at a node of the block's tree `path.length`
levels below the root, unless the double hash collides or a transaction id of
the block is the hash of a 64-byte string. -/
theorem circuit_merkle (txids : List Bytes) (hne : txids ≠ []) (hl : ∀ x ∈ txids, x.length = 32)
    (txid : Bytes) (idx : Nat) (path : List Bytes) (hx : txid.length = 32)
    (hp : ∀ s ∈ path, s.length = 32)
    (hv : verifyMerkleProof txid idx path (merkleRoot doubleSha txids) = true) :
    ∃ depth, level doubleSha depth txids = [merkleRoot doubleSha txids] ∧
      (Collision doubleSha ∨
        (path.length ≤ depth ∧ txid ∈ level doubleSha (depth - path.length) txids) ∨
        (depth < path.length ∧ ∃ leaf ∈ txids, ∃ a b, a.length = 32 ∧ b.length = 32 ∧
          leaf = doubleSha (a ++ b))) :=
  verify_sound txids hne hl txid idx path hx hp hv

/-- A leaf verified against an MMR built by appends is the leaf at the proof's
index, unless SHA-256 collides. -/
theorem circuit_mmr (leaves : List Bytes) (m : MMR) (hb : buildMmr leaves = some m)
    (hl : ∀ x ∈ leaves, x.length = 32) (leaf : Bytes) (idx : Nat) (path : List Bytes)
    (hleaf : leaf.length = 32) (hp : ∀ t ∈ path, t.length = 32)
    (hv : m.verifyProof leaf idx path = true) : Collision sha256 ∨ leaves[idx]? = some leaf :=
  Mmr.verifyProof_sound leaves m hb hl leaf idx path hleaf hp hv

/-- `SPV::verify` against a reached state returns the height of a block of the
consumed chain whose Merkle root the transaction path verified against. -/
theorem circuit_spv {n : Network} (pl : Plain n) {s : ChainState} {chain : List Header}
    (r : Reach n s chain) (hroots : ∀ b ∈ chain, b.root.length = 32)
    (txid : Bytes) (idx : Nat) (path : List Bytes) (header : Header) (leafIndex : Nat)
    (mmrPath : List Bytes) (height : Nat) (hroot : header.root.length = 32)
    (hmp : ∀ t ∈ mmrPath, t.length = 32)
    (h : spvVerify txid idx path header leafIndex mmrPath s.mmr = some height) :
    Collision sha256 ∨ Collision doubleSha ∨
      ∃ b, chain[height]? = some b ∧ b.root = header.root ∧
        verifyMerkleProof txid idx path b.root = true :=
  Spv.spv_sound pl r hroots txid idx path header leafIndex mmrPath height hroot hmp h

/-- Under the stated proof-system assumption, an accepted header-chain proof
with the initial program history holds a state reached from the genesis
header, unless SHA-256 collides. -/
theorem circuit_recursion {PV : Type} {env : Guest.Env PV} {n : Network} {P : Guest.ProgramId}
    (zk : Guest.ZkSound env n P) (p : Bytes) (pv : PV) (vk ver : Bytes) (out : Guest.Output)
    (hv : env.verify p pv vk ver = some P) (hd : env.decode pv = some out)
    (hself : out.selfId = P) (hhist : out.history = Guest.initialHistory) :
    Collision sha256 ∨ ∃ chain, Reach n out.state chain ∧ chain.head? = some env.genesis := by
  rcases Guest.proof_sound zk _ p pv vk ver out rfl hv hd hself hhist with hc | hc
  · exact .inl hc
  · exact .inr (Guest.certified_reach hc)

/-- An accepted sequencer commit counts distinct votes of validators that hold
more than two thirds of the power, and two such sets overlap in more than a
third. -/
theorem circuit_quorum {V : Type} (power : V → Nat) (vote : V → Option Nat) (vals : List V)
    (h : Thresholds.Accepts power vote vals) :
    (∃ counted : List V, counted.Sublist vals ∧ (∀ v ∈ counted, (vote v).isSome) ∧
      (counted.map vote).Nodup ∧
      Thresholds.Enough (counted.map power).sum (vals.map power).sum) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Nat) (A B : Finset ι),
      Thresholds.Enough (∑ i ∈ A, w i) (∑ i, w i) → Thresholds.Enough (∑ i ∈ B, w i) (∑ i, w i) →
      (∑ i, w i) < (∑ i ∈ A ∩ B, w i) * 3 :=
  ⟨Thresholds.tally_sound power vote vals h, fun w A B => Thresholds.quorum_intersection w A B⟩

/-- The publisher check passes only if `threshold` distinct keys of the set
each verified a supplied signature. -/
theorem circuit_multisig {K S : Type} (valid : S → K → Bool) (threshold : Nat) (keys : List K)
    (sigs : List S) (hk : keys.Nodup)
    (h : threshold ≤ Thresholds.matched valid threshold keys sigs 0) :
    ∃ signers : List K, signers.Sublist keys ∧ signers.Nodup ∧ threshold ≤ signers.length ∧
      ∀ k ∈ signers, ∃ s ∈ sigs, valid s k = true :=
  Thresholds.multisig_sound valid threshold keys sigs hk h

/-- The Hax extraction of `check_hash_valid` returns exactly when the model
accepts and panics otherwise. -/
theorem circuit_extracted (hash target : Extracted.Hash) :
    header_chain.check_hash_valid hash target =
      if checkHashValid (Extracted.bytes hash) (Extracted.bytes target) then .ok ()
      else .fail .panic :=
  Extracted.check_hash_valid_eq hash target

/-- Under the stated proof-system assumption for program `P`, an accepted
commit-chain proof whose output names `P` holds the summary of the latest
record of a lineage: commitments from the genesis transaction its state names,
each well formed, each spending the update connector of its predecessor with
signatures that verified for a threshold of the predecessor's publisher keys. -/
theorem circuit_commit_chain {PV Seq : Type} [DecidableEq Seq] {c : CommitModel.Crypto Seq}
    {env : CommitModel.Env PV Seq} {P : Guest.ProgramId} (zk : CommitChain.ZkSound c env P)
    (strip : ∀ t, c.txid t.strip = c.txid t) (p : Bytes) (pv : PV) (vk ver : Bytes)
    (out : CommitModel.Output Seq) (hv : env.verify p pv vk ver = some P)
    (hd : env.decode pv = some out) (hself : out.selfId = P) :
    ∃ r rs, CommitChain.Lineage c out.state.genesis (r :: rs) ∧
      CommitChain.Summarizes out.state out.state.genesis r :=
  CommitChain.certified_lineage strip (CommitChain.proof_sound zk _ p pv vk ver out rfl hv hd hself)

/-- Two well-formed commitment records with the same transaction agree on the
validator-set hash, the EVM genesis, both roots, the program ids and the
publisher script, unless SHA-256 collides. -/
theorem circuit_commit_binding {Seq : Type} {c : CommitModel.Crypto Seq}
    {a b : CommitChain.Record Seq} (wa : CommitChain.WellFormed c a)
    (wb : CommitChain.WellFormed c b) (same : a.tx = b.tx)
    (lens : ∀ r : CommitChain.Record Seq, r = a ∨ r = b →
      (∀ sh, c.seqHash r.sequencers = some sh → sh.length = 32) ∧ r.evmGenesis.length = 32 ∧
      r.historyRoot.length = 32 ∧ r.checkpointRoot.length = 32 ∧ r.ids.header.length = 32 ∧
      r.ids.state.length = 32 ∧ r.ids.commit.length = 32 ∧ r.ids.watchtower.length = 32) :
    Collision sha256 ∨ (c.seqHash a.sequencers = c.seqHash b.sequencers ∧
      a.evmGenesis = b.evmGenesis ∧ a.historyRoot = b.historyRoot ∧
      a.checkpointRoot = b.checkpointRoot ∧ a.ids = b.ids ∧
      CommitChain.multisig a.keys a.threshold = CommitChain.multisig b.keys b.threshold) :=
  CommitChain.record_determined wa wb same lens

/-- Under the stated assumptions on the proof system and the executor, an
accepted state-chain proof for `P` with the initial program history holds the
summary of a history of EVM blocks from a genesis block: valid executions
linked by parent hash, each announced by its consensus block, unless SHA-256
collides or two headers share a hash. -/
theorem circuit_state_chain {PV B L : Type} {env : StateModel.Env B L}
    {sem : StateChain.Semantics B} (f : StateChain.Faithful env sem) {pr : StateModel.Proofs PV}
    {P : Guest.ProgramId} (zk : StateChain.ZkSound env pr P) (p : Bytes) (pv : PV) (vk ver : Bytes)
    (out : StateModel.Output) (hv : pr.verify p pv vk ver = some P) (hd : pr.decode pv = some out)
    (hself : out.selfId = P) (hhist : out.history = StateModel.initialHistory) :
    Collision sha256 ∨ StateChain.Clash env.hash ∨ ∃ G n0 steps,
      StateChain.History env sem G n0 steps ∧ StateChain.Summarizes env out.state G n0 steps := by
  rcases StateChain.proof_sound zk _ p pv vk ver out rfl hv hd hself hhist with hc | cert
  · exact .inl hc
  · exact .inr (StateChain.certified_history f cert)

/-- A leaf for a Gateway and a graph id that verifies against the accumulator
of a summarized history belongs to a block of the history that is a valid
execution and in whose post-state the Gateway's status slot for the graph
holds `Processing`, unless SHA-256 collides. -/
theorem circuit_withdrawal {B L : Type} {env : StateModel.Env B L} {sem : StateChain.Semantics B}
    {s : StateModel.State} {G : Bytes} {n0 : Nat} {steps : List (StateChain.Step B)}
    (hist : StateChain.History env sem G n0 steps) (sum : StateChain.Summarizes env s G n0 steps)
    (sizes : ∀ st ∈ steps, ∀ w ∈ st.withdrawals, w.gateway.length = 20 ∧ w.graph.length = 16)
    (gateway graph : Bytes) (hg : gateway.length = 20) (hgr : graph.length = 16) (idx : Nat)
    (path : List Bytes) (hp : ∀ t ∈ path, t.length = 32)
    (hv : s.withdrawals.verifyProof (StateModel.withdrawalLeaf gateway graph) idx path = true) :
    Collision sha256 ∨ ∃ st ∈ steps, sem.Valid st.block st.header ∧
      StateChain.Processing env sem st.block ⟨gateway, graph⟩ := by
  rcases StateChain.withdrawal_sound sum sizes gateway graph hg hgr idx path hp hv
    with hc | ⟨st, hst, hw⟩
  · exact .inl hc
  · obtain ⟨hvalid, hproc⟩ := StateChain.history_steps hist st hst
    exact .inr ⟨st, hst, hvalid, hproc _ hw⟩

/-- Under the proof-system assumption for the pinned commit-chain program, an
accepted watchtower run commits the work of the header-chain output it read,
the inclusion height of the latest commitment and the genesis it was given,
and that claim is attested: the commitment is the latest record of a lineage
from the genesis, passed the inclusion check, authorizes the programs of the
header and state proofs, and its sequencer-set hash is that of the consensus
block of the state tip, which passed the commit check. -/
theorem circuit_watchtower {PV Seq L : Type} [DecidableEq Seq] {env : LightModel.Env PV Seq L}
    {encode : CommitModel.Output Seq → PV}
    (zk : CommitChain.ZkSound env.crypto ⟨env.verify, env.decodeCommit, encode⟩
      LightModel.rootCommitProgramId)
    (strip : ∀ t, env.crypto.txid t.strip = env.crypto.txid t) {genesis : Bytes}
    {hp cp sp : LightModel.Proof PV} {spv : LightModel.Spv} {out : LightModel.WatchOutput}
    (h : LightModel.watch env genesis hp cp sp spv = some out) :
    ∃ b r light, Watchtower.Attested env genesis spv b r light ∧
      out = ⟨b.header.state.totalWork, b.height, genesis⟩ :=
  Watchtower.watch_sound zk strip h

/-- The header chain behind an attested claim, for the authorized header
program with the initial history: the state was reached from the genesis
header, and the commitment verified against the Merkle root of the block at
the claimed height, unless a hash collides. -/
theorem circuit_claim_header {PV Seq L : Type} {env : LightModel.Env PV Seq L} {genesis : Bytes}
    {spv : LightModel.Spv} {b : LightModel.Base Seq} {r : CommitChain.Record Seq} {light : L}
    (att : Watchtower.Attested env genesis spv b r light) {n : Network} (pl : Plain n)
    {hEnv : Guest.Env PV} (hv : hEnv.verify = env.verify) (hd : hEnv.decode = env.decodeHeader)
    (zk : Guest.ZkSound hEnv n r.ids.header) (hist : b.header.history = Guest.initialHistory)
    (hroot : spv.header.root.length = 32) (hmp : ∀ t ∈ spv.mmrPath, t.length = 32) :
    Collision sha256 ∨ Collision doubleSha ∨ ∃ chain, Reach n b.header.state chain ∧
      chain.head? = some hEnv.genesis ∧ ((∀ x ∈ chain, x.root.length = 32) →
        ∃ blk, chain[b.height]? = some blk ∧
          verifyMerkleProof (env.crypto.txid r.tx) spv.index spv.path blk.root = true) :=
  Watchtower.attested_header att pl hv hd zk hist hroot hmp

/-- The EVM history behind an attested claim, for the authorized state
program with the initial history. -/
theorem circuit_claim_state {PV Seq L B L' : Type} {env : LightModel.Env PV Seq L}
    {genesis : Bytes} {spv : LightModel.Spv} {b : LightModel.Base Seq}
    {r : CommitChain.Record Seq} {light : L} (att : Watchtower.Attested env genesis spv b r light)
    {sEnv : StateModel.Env B L'} {sem : StateChain.Semantics B} (f : StateChain.Faithful sEnv sem)
    {pr : StateModel.Proofs PV} (hv : pr.verify = env.verify) (hd : pr.decode = env.decodeState)
    (zk : StateChain.ZkSound sEnv pr r.ids.state)
    (hist : b.state.history = StateModel.initialHistory) :
    Collision sha256 ∨ StateChain.Clash sEnv.hash ∨ ∃ G n0 steps,
      StateChain.History sEnv sem G n0 steps ∧
      StateChain.Summarizes sEnv b.state.state G n0 steps :=
  Watchtower.attested_state att f hv hd zk hist

/-- The commitment of an attested claim binds the EVM genesis of the state
proof and the program histories of both proofs, unless SHA-256 collides. -/
theorem circuit_claim_bound {PV Seq L : Type} {env : LightModel.Env PV Seq L} {genesis : Bytes}
    {spv : LightModel.Spv} {b : LightModel.Base Seq} {r : CommitChain.Record Seq} {light : L}
    (att : Watchtower.Attested env genesis spv b r light)
    (lens : (∀ sh, env.validatorsHash light = some sh → sh.length = 32) ∧
      r.evmGenesis.length = 32 ∧ r.historyRoot.length = 32 ∧ r.checkpointRoot.length = 32 ∧
      r.ids.header.length = 32 ∧ r.ids.state.length = 32 ∧ r.ids.commit.length = 32 ∧
      r.ids.watchtower.length = 32 ∧ b.state.state.genesisHash.length = 32) :
    Collision sha256 ∨ (r.evmGenesis = b.state.state.genesisHash ∧
      r.historyRoot = LightModel.programHistoryRoot
        (LightModel.finalizeHistory 1 b.header.history r.ids.header)
        (LightModel.finalizeHistory 2 b.state.history r.ids.state)) :=
  Watchtower.attested_bound att lens

/-- Under the stated reading of the tendermint check, validators with more
than two thirds of the power of a set with the hash of the committed
sequencer set cast distinct valid votes for the consensus block of the tip. -/
theorem circuit_claim_quorum {PV Seq L : Type} {env : LightModel.Env PV Seq L} {genesis : Bytes}
    {spv : LightModel.Spv} {b : LightModel.Base Seq} {r : CommitChain.Record Seq} {light : L}
    (att : Watchtower.Attested env genesis spv b r light) (tm : Watchtower.Tendermint env) :
    env.crypto.seqHash (tm.validators light) = env.crypto.seqHash r.sequencers ∧
    ∃ counted : List Seq, counted.Sublist (tm.validators light) ∧
      (∀ v ∈ counted, (tm.vote light v).isSome) ∧ (counted.map (tm.vote light)).Nodup ∧
      Thresholds.Enough (counted.map tm.power).sum ((tm.validators light).map tm.power).sum :=
  Watchtower.attested_quorum att tm

/-- Under the proof-system assumption for the pinned commit-chain program, an
accepted operator run has an attested claim for its genesis, commits the tip
of that header chain, the constant and the bitmap, verified the withdrawal
leaf of its Gateway and graph against the accumulator of the state output,
and answered exactly the challenges the bitmap names. -/
theorem circuit_operator {PV Seq L : Type} [DecidableEq Seq] {env : LightModel.Env PV Seq L}
    {encode : CommitModel.Output Seq → PV}
    (zk : CommitChain.ZkSound env.crypto ⟨env.verify, env.decodeCommit, encode⟩
      LightModel.rootCommitProgramId)
    (strip : ∀ t, env.crypto.txid t.strip = env.crypto.txid t) {req : LightModel.Request}
    {hp cp sp : LightModel.Proof PV} {spv : LightModel.Spv} {out : LightModel.OperatorOutput}
    (h : LightModel.propose env req hp cp sp spv = some out) :
    ∃ b r light, Watchtower.Attested env req.genesis spv b r light ∧
      out = ⟨b.header.state.best, LightModel.operatorConstant req.graphId req.genesis req.gateway
        req.initTxid req.keys, req.included⟩ ∧
      b.state.state.withdrawals.verifyProof (StateModel.withdrawalLeaf req.gateway req.graphId)
        req.withdrawalIndex req.withdrawalPath = true ∧
      (∀ i < 256, req.included.testBit i = true ↔ ∃ ch ∈ req.challenges, ch.nodeIndex = i) ∧
      ∀ ch ∈ req.challenges, Operator.Answered env b req ch := by
  obtain ⟨b, r, light, att, ho, hw, hidx, hall⟩ := Operator.propose_sound zk strip h
  exact ⟨b, r, light, att, ho, hw, fun i hi => Operator.bitmap_iff hidx i hi, hall⟩

/-- An answered challenge that carries an accepted proof of the authorized
watchtower program for the operator's graph has an attested claim, and when
the claim is for the operator's genesis the operator's chain has at least its
work and its commitment height. -/
theorem circuit_operator_claim {PV Seq L : Type} [DecidableEq Seq] {env : LightModel.Env PV Seq L}
    {encode : CommitModel.Output Seq → PV}
    (zk : CommitChain.ZkSound env.crypto ⟨env.verify, env.decodeCommit, encode⟩
      LightModel.rootCommitProgramId)
    (strip : ∀ t, env.crypto.txid t.strip = env.crypto.txid t) {b : LightModel.Base Seq}
    {req : LightModel.Request} {ch : LightModel.Challenge} (ans : Operator.Answered env b req ch)
    (ws : Operator.WatchSound env b.commit.state.ids.watchtower) {pf : LightModel.Proof PV}
    (hc : env.carried ch.spv.tx = some (req.graphId, pf))
    (hv : env.verify pf.proof pf.publicValues pf.vkHash pf.version =
      some b.commit.state.ids.watchtower) :
    ∃ spv' b' r' light',
      Watchtower.Attested env (env.decodeWatch pf.publicValues).genesis spv' b' r' light' ∧
      (env.decodeWatch pf.publicValues).work = b'.header.state.totalWork ∧
      (env.decodeWatch pf.publicValues).height = b'.height ∧
      ((env.decodeWatch pf.publicValues).genesis = req.genesis →
        b'.header.state.totalWork ≤ b.header.state.totalWork ∧ b'.height ≤ b.height) :=
  Operator.answered_claim zk strip ans ws hc hv

/-- Equal operator constants commit to the same graph id, genesis, Gateway,
challenge-init transaction id and watchtower keys, unless SHA-256 collides. -/
theorem circuit_operator_constant {g g' ge ge' gw gw' it it' : Bytes} {keys keys' : List Bytes}
    (l : g.length = 16 ∧ ge.length = 32 ∧ gw.length = 20 ∧ it.length = 32 ∧
      ∀ x ∈ keys, x.length = 32)
    (l' : g'.length = 16 ∧ ge'.length = 32 ∧ gw'.length = 20 ∧ it'.length = 32 ∧
      ∀ x ∈ keys', x.length = 32)
    (h : LightModel.operatorConstant g ge gw it keys =
      LightModel.operatorConstant g' ge' gw' it' keys') :
    Collision sha256 ∨ (g = g' ∧ ge = ge' ∧ gw = gw' ∧ it = it' ∧ keys = keys') :=
  Operator.constant_inj l l' h

/-- What the inclusion check of the guest programs gives without a condition
on the path length: an id that it accepts against a state reached by the
header-chain program has a Merkle path to the root of a block of the consumed
chain, unless SHA-256 or the double hash collides. A path does not make the
id a transaction id (`circuit_inclusion_root`). `circuit_inclusion_listed` is
the statement the settlement claims can use. -/
theorem circuit_inclusion_premise {n : Network} (pl : Plain n) {s : ChainState}
    {chain : List Header} (r : Reach n s chain) (hroots : ∀ b ∈ chain, b.root.length = 32) :
    Collision sha256 ∨ Collision doubleSha ∨
      ∀ x, Composition.BitVM.Inclusion.Verified s x → Composition.BitVM.Inclusion.Included chain x :=
  Composition.BitVM.Inclusion.spv_premise pl r hroots

/-- The inclusion premise of the settlement claims for the guest programs. An
id that their check accepts with a path as long as the tree of the
authenticated block is deep is a transaction id of a block of the consumed
chain, unless SHA-256 or the double hash collides. The programs do not check
the path length. It is part of `Exact`. -/
theorem circuit_inclusion_listed {n : Network} (pl : Plain n) {s : ChainState}
    {blocks : Composition.BitVM.Inclusion.Blocks} (r : Reach n s (blocks.map Prod.fst))
    (rooted : Composition.BitVM.Inclusion.Rooted blocks)
    (hroots : ∀ b ∈ blocks.map Prod.fst, b.root.length = 32) :
    Collision sha256 ∨ Collision doubleSha ∨
      ∀ x, Composition.BitVM.Inclusion.Exact s blocks x →
        Composition.BitVM.Inclusion.Listed blocks x :=
  Composition.BitVM.Inclusion.spv_listed pl r rooted hroots

/-- A Merkle path of any length is too weak a notion of inclusion for the
settlement claims. The root of every block has the empty path. If every value
with a path were confirmed, final and named on the ledger, the ledger would
hold an entry whose id is the Merkle root of each block. -/
theorem circuit_inclusion_root {chain : List Header}
    {ledger : List (Composition.BitVM.Spend Bytes)} {confirmed finalized : Bytes → Prop}
    (depth : ∀ x, Composition.BitVM.Inclusion.Included chain x → confirmed x)
    (finality : ∀ x, confirmed x → finalized x)
    (named : ∀ x, finalized x → ∃ t ∈ ledger, t.txid = x)
    {height : Nat} {blk : Header} (h : chain[height]? = some blk) :
    Composition.BitVM.Inclusion.Included chain blk.root ∧ ∃ t ∈ ledger, t.txid = blk.root :=
  ⟨Composition.BitVM.Inclusion.included_root h,
    Composition.BitVM.Inclusion.root_named depth finality named h⟩

/-- The withdrawal behind an accepted operator proof. With the assumptions of
`circuit_operator`, the executor assumption, and the proof-system assumption
for the state program that the latest commitment authorizes, run from the
initial program history: the Gateway and graph of the constant have the
status `Processing` in the post-state of a block of an EVM history whose
summary is the state output of the attested claim. The alternatives are a
SHA-256 collision and two headers with one hash. -/
theorem circuit_operator_withdrawal {PV Seq L B L' : Type} [DecidableEq Seq]
    {env : LightModel.Env PV Seq L} {encode : CommitModel.Output Seq → PV}
    (zk : CommitChain.ZkSound env.crypto ⟨env.verify, env.decodeCommit, encode⟩
      LightModel.rootCommitProgramId)
    (strip : ∀ t, env.crypto.txid t.strip = env.crypto.txid t) {req : LightModel.Request}
    {hp cp sp : LightModel.Proof PV} {spv : LightModel.Spv} {out : LightModel.OperatorOutput}
    (h : LightModel.propose env req hp cp sp spv = some out)
    {sEnv : StateModel.Env B L'} {sem : StateChain.Semantics B} (f : StateChain.Faithful sEnv sem)
    {pr : StateModel.Proofs PV} (hv : pr.verify = env.verify) (hd : pr.decode = env.decodeState)
    (hg : req.gateway.length = 20) (hgr : req.graphId.length = 16)
    (hpath : ∀ t ∈ req.withdrawalPath, t.length = 32) :
    ∃ b r light, Watchtower.Attested env req.genesis spv b r light ∧
      out.best = b.header.state.best ∧
      ∀ _ : StateChain.ZkSound sEnv pr r.ids.state,
        b.state.history = StateModel.initialHistory →
        Collision sha256 ∨ StateChain.Clash sEnv.hash ∨ ∃ G n0 steps,
          StateChain.History sEnv sem G n0 steps ∧
          StateChain.Summarizes sEnv b.state.state G n0 steps ∧
          ((∀ st ∈ steps, ∀ w ∈ st.withdrawals, w.gateway.length = 20 ∧ w.graph.length = 16) →
            ∃ st ∈ steps, sem.Valid st.block st.header ∧
              StateChain.Processing sEnv sem st.block ⟨req.gateway, req.graphId⟩) := by
  obtain ⟨b, r, light, att, ho, hw, _, _⟩ := Operator.propose_sound zk strip h
  refine ⟨b, r, light, att, by rw [ho], fun zkS hist => ?_⟩
  rcases Watchtower.attested_state att f hv hd zkS hist with hc | hc | ⟨G, n0, steps, hh, hs⟩
  · exact .inl hc
  · exact .inr (.inl hc)
  · by_cases hcol : Collision sha256
    · exact .inl hcol
    · refine .inr (.inr ⟨G, n0, steps, hh, hs, fun sizes => ?_⟩)
      rcases circuit_withdrawal hh hs sizes _ _ hg hgr _ _ hpath hw with hc | hw'
      · exact absurd hc hcol
      · exact hw'

end Formal
