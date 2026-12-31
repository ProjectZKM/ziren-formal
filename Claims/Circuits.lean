import Projects.BitVMNode.Circuits.Guest
import Projects.BitVMNode.Circuits.Thresholds
import Projects.BitVMNode.Circuits.Extracted
import Projects.BitVMNode.Circuits.CommitChain
import Projects.BitVMNode.Circuits.StateChain

/-! The bitvm-node guest programs: header-chain, commit-chain and state-chain.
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

end Formal
