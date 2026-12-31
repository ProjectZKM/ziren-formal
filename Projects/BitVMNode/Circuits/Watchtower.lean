import Projects.BitVMNode.Circuits.LightModel
import Projects.BitVMNode.Circuits.CommitChain
import Projects.BitVMNode.Circuits.StateChain

/-! The watchtower proof. The specification says what a chain claim attests:
the latest record of a commitment lineage from the claimed genesis is
included in a proved Bitcoin header chain, the header and state proofs are of
the programs that record authorizes, the record commits to the EVM genesis and
the program histories of those proofs, and the consensus block of the state
tip passed the tendermint commit check for a validator set with the hash of
the committed sequencer set. -/

set_option linter.deprecated false

namespace BitVM.Circuits.Watchtower
open Sha256 (Bytes sha256 sha256_length)
open Model (spvVerify)
open Merkle (Collision)
open CommitModel (Crypto Tx)
open CommitChain (Record Lineage Summarizes WellFormed commitment)
open LightModel

/-! ### Specification -/

/-- What an accepted claim for `genesis` attests about the three outputs it
read, the commitment record `r` and the light block `light`. -/
structure Attested {PV Seq L : Type} (env : Env PV Seq L) (genesis : Bytes) (spv : Spv)
    (b : Base Seq) (r : Record Seq) (light : L) : Prop where
  /-- The record is the latest of a lineage from the genesis commitment. -/
  lineage : ∃ rs, Lineage env.crypto genesis (r :: rs)
  summary : Summarizes b.commit.state genesis r
  /-- Its transaction passed the inclusion check against the header chain. -/
  included : spvVerify (env.crypto.txid r.tx) spv.index spv.path spv.header spv.leafIndex
    spv.mmrPath b.header.state.mmr = some b.height
  /-- The commit-chain proof is of the pinned program. -/
  commitProgram : r.ids.commit = rootCommitProgramId
  /-- The header and state outputs come from accepted proofs of the programs
  the record authorizes. -/
  headerProof : ∃ p pv vk ver, env.verify p pv vk ver = some r.ids.header ∧
    env.decodeHeader pv = some b.header ∧ b.header.selfId = r.ids.header
  stateProof : ∃ p pv vk ver, env.verify p pv vk ver = some r.ids.state ∧
    env.decodeState pv = some b.state ∧ b.state.selfId = r.ids.state
  /-- The consensus block of the state tip passed the commit check, and its
  validator-set hash is the hash of the committed sequencers. -/
  consensus : env.parseLight b.state.state.latestCosmos = some light ∧ env.commitOk light = true ∧
    ∃ sh, env.validatorsHash light = some sh ∧ env.crypto.seqHash r.sequencers = some sh ∧
      commitment sh r.evmGenesis r.historyRoot r.checkpointRoot r.ids =
        commitment sh b.state.state.genesisHash
          (programHistoryRoot (finalizeHistory 1 b.header.history r.ids.header)
            (finalizeHistory 2 b.state.history r.ids.state)) r.checkpointRoot r.ids
  /-- The record commits to the upgrade checkpoints of both outputs. -/
  checkpoint : r.checkpointRoot = proofCheckpointRoot b.header.checkpoint b.state.checkpoint

/-! ### The model meets the specification -/

theorem extract_wellformed {Seq : Type} {c : Crypto Seq} {r : Record Seq} (w : WellFormed c r) :
    ∃ sh, c.seqHash r.sequencers = some sh ∧ CommitModel.extractCommitment r.tx.outputs =
      some (commitment sh r.evmGenesis r.historyRoot r.checkpointRoot r.ids) := by
  obtain ⟨value, sh, hsh, houts, _⟩ := w
  refine ⟨sh, hsh, ?_⟩
  rw [houts]
  simp only [CommitModel.extractCommitment, List.cons_append, List.nil_append]
  rw [if_pos (by simp only [commitment, sha256_length])]

/-- The common checks of both programs establish `Attested`. `zk` is the
proof-system assumption for the pinned commit-chain program and `strip` the
law that a transaction id does not cover witnesses. -/
theorem base_sound {PV Seq L : Type} [DecidableEq Seq] {env : Env PV Seq L}
    {encode : CommitModel.Output Seq → PV}
    (zk : CommitChain.ZkSound env.crypto ⟨env.verify, env.decodeCommit, encode⟩ rootCommitProgramId)
    (strip : ∀ t, env.crypto.txid t.strip = env.crypto.txid t) {genesis : Bytes}
    {hp cp sp : Proof PV} {spv : Spv} {b : Base Seq} (h : base env genesis hp cp sp spv = some b) :
    ∃ r light, Attested env genesis spv b r light := by
  simp only [base, Option.bind_eq_bind, Option.bind_eq_some_iff, check_some, Option.pure_def,
    Option.some.injEq, exists_const] at h
  obtain ⟨commitId, hvc, commit, hdc, htx, hgen, headerId, hvh, header, hdh, _, height, hspv,
    stateId, hvs, state, hds, light, hpl, hok, seqHash, hval, hseq, hauth, rfl⟩ := h
  obtain ⟨hroot, _, hcid, hcself, hhid, hhself, hsid, hsself, hcp, hsome, hext⟩ := hauth
  subst hroot
  have cert := CommitChain.proof_sound zk _ cp.proof cp.publicValues cp.vkHash cp.version commit rfl
    hvc hdc hcself
  obtain ⟨r, rs, lin, sum⟩ := CommitChain.certified_lineage strip cert
  rw [← hgen] at lin sum
  obtain ⟨stx, _, sseq, _, _, scp, sids⟩ := sum
  have houts : commit.state.tx.outputs = r.tx.outputs := by rw [stx]; rfl
  obtain ⟨sh, hsh, hex⟩ := extract_wellformed (CommitChain.lineage_head lin)
  rw [sseq, hsh] at hseq
  simp only [Option.some.injEq] at hseq
  subst hseq
  rw [houts, hex] at hext
  obtain ⟨hd, _⟩ := CommitChain.digest_some hext.symm
  refine ⟨r, light, ⟨rs, lin⟩, ⟨stx, hgen.symm, sseq, by assumption, by assumption, scp, sids⟩, ?_,
    by rw [← sids, ← hcid], ⟨hp.proof, hp.publicValues, hp.vkHash, hp.version, ?_, hdh, ?_⟩,
    ⟨sp.proof, sp.publicValues, sp.vkHash, sp.version, ?_, hds, ?_⟩,
    ⟨hpl, hok, sh, hval, hsh, ?_⟩, by rw [← scp, hcp]⟩
  · have : env.crypto.txid r.tx = env.crypto.txid spv.tx := by rw [← htx, stx, strip]
    rw [this]
    exact hspv
  · rw [← sids, ← hhid]; exact hvh
  · rw [← sids, ← hhid]; exact hhself
  · rw [← sids, ← hsid]; exact hvs
  · rw [← sids, ← hsid]; exact hsself
  · rw [hd, ← sids, ← scp, ← hcp, ← hhid, ← hsid]

/-- An accepted watchtower run commits the work of the header chain it read,
the inclusion height of the latest commitment and the genesis it was given,
and that claim is attested. -/
theorem watch_sound {PV Seq L : Type} [DecidableEq Seq] {env : Env PV Seq L}
    {encode : CommitModel.Output Seq → PV}
    (zk : CommitChain.ZkSound env.crypto ⟨env.verify, env.decodeCommit, encode⟩ rootCommitProgramId)
    (strip : ∀ t, env.crypto.txid t.strip = env.crypto.txid t) {genesis : Bytes}
    {hp cp sp : Proof PV} {spv : Spv} {out : WatchOutput}
    (h : watch env genesis hp cp sp spv = some out) :
    ∃ b r light, Attested env genesis spv b r light ∧
      out = ⟨b.header.state.totalWork, b.height, genesis⟩ := by
  unfold watch at h
  cases hb : base env genesis hp cp sp spv with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, Option.map_some, Option.some.injEq] at h
    obtain ⟨r, light, att⟩ := base_sound zk strip hb
    exact ⟨b, r, light, att, h.symm⟩

/-- The record's EVM genesis and program history root are those of the proofs
read, unless SHA-256 collides. The fields are 32-byte arrays in the program. -/
theorem attested_bound {PV Seq L : Type} {env : Env PV Seq L} {genesis : Bytes} {spv : Spv}
    {b : Base Seq} {r : Record Seq} {light : L} (att : Attested env genesis spv b r light)
    (lens : (∀ sh, env.validatorsHash light = some sh → sh.length = 32) ∧
      r.evmGenesis.length = 32 ∧ r.historyRoot.length = 32 ∧ r.checkpointRoot.length = 32 ∧
      r.ids.header.length = 32 ∧ r.ids.state.length = 32 ∧ r.ids.commit.length = 32 ∧
      r.ids.watchtower.length = 32 ∧ b.state.state.genesisHash.length = 32) :
    Collision sha256 ∨ (r.evmGenesis = b.state.state.genesisHash ∧
      r.historyRoot = programHistoryRoot (finalizeHistory 1 b.header.history r.ids.header)
        (finalizeHistory 2 b.state.history r.ids.state)) := by
  obtain ⟨_, _, sh, hval, _, heq⟩ := att.consensus
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩ := lens
  rcases CommitChain.commitment_inj
    (a := (sh, r.evmGenesis, r.historyRoot, r.checkpointRoot))
    (b := (sh, b.state.state.genesisHash, programHistoryRoot
      (finalizeHistory 1 b.header.history r.ids.header)
      (finalizeHistory 2 b.state.history r.ids.state), r.checkpointRoot))
    ⟨l0 sh hval, l1, l2, l3, l4, l5, l6, l7⟩
    ⟨l0 sh hval, l8, by simp only [programHistoryRoot, sha256_length], l3, l4, l5, l6, l7⟩ heq
    with hc | ⟨e, _⟩
  · exact .inl hc
  · simp only [Prod.mk.injEq] at e
    exact .inr ⟨e.2.1, e.2.2.1⟩

/-- The header chain behind an attested claim. With the proof-system
assumption for the authorized header program and the initial program history,
the state was reached from the genesis header and the commitment transaction
verified against the Merkle root of the block at the claimed height. -/
theorem attested_header {PV Seq L : Type} {env : Env PV Seq L} {genesis : Bytes} {spv : Spv}
    {b : Base Seq} {r : Record Seq} {light : L} (att : Attested env genesis spv b r light)
    {n : Model.Network} (pl : HeaderChain.Plain n) {hEnv : Guest.Env PV}
    (hv : hEnv.verify = env.verify) (hd : hEnv.decode = env.decodeHeader)
    (zk : Guest.ZkSound hEnv n r.ids.header) (hist : b.header.history = Guest.initialHistory)
    (hroot : spv.header.root.length = 32) (hmp : ∀ t ∈ spv.mmrPath, t.length = 32) :
    Collision sha256 ∨ Collision Model.doubleSha ∨ ∃ chain, HeaderChain.Reach n b.header.state chain ∧
      chain.head? = some hEnv.genesis ∧ ((∀ x ∈ chain, x.root.length = 32) →
        ∃ blk, chain[b.height]? = some blk ∧
          Model.verifyMerkleProof (env.crypto.txid r.tx) spv.index spv.path blk.root = true) := by
  obtain ⟨p, pv, vk, ver, hver, hdec, hself⟩ := att.headerProof
  rcases Guest.proof_sound zk _ p pv vk ver b.header rfl (hv ▸ hver) (hd ▸ hdec) hself hist
    with hc | cert
  · exact .inl hc
  · obtain ⟨chain, reach, hg⟩ := Guest.certified_reach cert
    by_cases hcol : Collision sha256 ∨ Collision Model.doubleSha
    · rcases hcol with hc | hc
      · exact .inl hc
      · exact .inr (.inl hc)
    · refine .inr (.inr ⟨chain, reach, hg, fun hroots => ?_⟩)
      rcases Spv.spv_sound pl reach hroots _ _ _ _ _ _ _ hroot hmp att.included with hc | hc | hb
      · exact absurd (.inl hc) hcol
      · exact absurd (.inr hc) hcol
      · obtain ⟨blk, hblk, _, hm⟩ := hb
        exact ⟨blk, hblk, hm⟩

/-- The EVM history behind an attested claim, with the proof-system
assumption for the authorized state program and the initial program history. -/
theorem attested_state {PV Seq L B L' : Type} {env : Env PV Seq L} {genesis : Bytes} {spv : Spv}
    {b : Base Seq} {r : Record Seq} {light : L} (att : Attested env genesis spv b r light)
    {sEnv : StateModel.Env B L'} {sem : StateChain.Semantics B} (f : StateChain.Faithful sEnv sem)
    {pr : StateModel.Proofs PV} (hv : pr.verify = env.verify) (hd : pr.decode = env.decodeState)
    (zk : StateChain.ZkSound sEnv pr r.ids.state)
    (hist : b.state.history = StateModel.initialHistory) :
    Collision sha256 ∨ StateChain.Clash sEnv.hash ∨ ∃ G n0 steps,
      StateChain.History sEnv sem G n0 steps ∧
      StateChain.Summarizes sEnv b.state.state G n0 steps := by
  obtain ⟨p, pv, vk, ver, hver, hdec, hself⟩ := att.stateProof
  rcases StateChain.proof_sound zk _ p pv vk ver b.state rfl (hv ▸ hver) (hd ▸ hdec) hself hist
    with hc | cert
  · exact .inl hc
  · exact .inr (StateChain.certified_history f cert)

/-! ### The trusted reading of the tendermint check -/

/-- What `verify_sequencer_commit` means, which this development does not
verify: the light block carries a validator set with the header's
validator-set hash, and the tally of `Thresholds` accepts the valid votes of
that set for the block. A valid vote is a signature that verifies under the
validator's key over the canonical vote bytes of the light block. -/
structure Tendermint {PV Seq L : Type} (env : Env PV Seq L) where
  validators : L → List Seq
  power : Seq → Nat
  vote : L → Seq → Option Nat
  sound : ∀ l, env.commitOk l = true →
    env.validatorsHash l = env.crypto.seqHash (validators l) ∧
      Thresholds.Accepts power (vote l) (validators l)

/-- Under that reading, validators holding more than two thirds of the power
of a set with the hash of the committed sequencer set cast distinct valid
votes for the consensus block of the state tip. The set is the committed one
unless the validator-set hash collides. -/
theorem attested_quorum {PV Seq L : Type} {env : Env PV Seq L} {genesis : Bytes} {spv : Spv}
    {b : Base Seq} {r : Record Seq} {light : L} (att : Attested env genesis spv b r light)
    (tm : Tendermint env) :
    env.crypto.seqHash (tm.validators light) = env.crypto.seqHash r.sequencers ∧
    ∃ counted : List Seq, counted.Sublist (tm.validators light) ∧
      (∀ v ∈ counted, (tm.vote light v).isSome) ∧ (counted.map (tm.vote light)).Nodup ∧
      Thresholds.Enough (counted.map tm.power).sum ((tm.validators light).map tm.power).sum := by
  obtain ⟨_, hok, sh, hval, hsh, _⟩ := att.consensus
  obtain ⟨hset, hacc⟩ := tm.sound light hok
  exact ⟨by rw [← hset, hval, hsh], Thresholds.tally_sound _ _ _ hacc⟩

/-! ### A satisfiable instance and rejected inputs -/

namespace Toy
open CommitChain (toyTxid)

def headerId : Bytes := List.replicate 32 11
def stateId : Bytes := List.replicate 32 12
def watchId : Bytes := List.replicate 32 13
def ids : CommitModel.Ids := ⟨headerId, stateId, rootCommitProgramId, watchId⟩
def gateway : Bytes := List.replicate 20 9
def graph : Bytes := List.replicate 16 4
def zeros : Bytes := List.replicate 32 0

def stateOut : StateModel.Output :=
  ⟨⟨8, List.replicate 32 5, List.replicate 32 6, [],
    ⟨[StateModel.withdrawalLeaf gateway graph], 1⟩⟩, stateId, StateModel.initialHistory, zeros⟩

/-- A commitment to the sequencers `[1, 2, 3]`, the EVM genesis of `stateOut`
and the initial histories of both programs. -/
def commitTx : Tx :=
  ⟨2, 0, [], [⟨100, []⟩, ⟨0, [106, 32] ++ commitment (sha256 [1, 2, 3]) (List.replicate 32 5)
    (programHistoryRoot (finalizeHistory 1 Guest.initialHistory headerId)
      (finalizeHistory 2 StateModel.initialHistory stateId))
    (proofCheckpointRoot zeros zeros) ids⟩]⟩

def commitOut : CommitModel.Output Nat :=
  ⟨⟨0, commitTx, toyTxid commitTx, [1, 2, 3], [], 0, proofCheckpointRoot zeros zeros, ids⟩,
    rootCommitProgramId⟩

def initTx : Tx := ⟨2, 0, [], [⟨5, []⟩]⟩

/-- A transaction that spends connector 0 of `initTx`. -/
def challengeTx : Tx := ⟨2, 0, [⟨toyTxid initTx, 0, [], 0, []⟩], []⟩

/-- A block with the commitment and the challenge. -/
def block : Consensus.Header :=
  ⟨1, zeros, Model.doubleSha (toyTxid commitTx ++ toyTxid challengeTx), 1, 0, 0⟩

def headerOut : Guest.Output :=
  ⟨⟨0, 7, Model.computeBlockHash block, 0, 0, [], ⟨[Model.computeBlockHash block], 1⟩⟩, headerId,
    Guest.initialHistory, zeros⟩

/-- Stand-in proofs: public values 0 to 3 are the header, commit, state and
watchtower outputs. The carried watchtower claim has the given work. -/
def env (claimWork : Nat) : Env Nat Nat Unit :=
  { crypto := CommitChain.toy
    verify := fun _ pv _ _ => [headerId, rootCommitProgramId, stateId, watchId][pv]?
    decodeHeader := fun pv => if pv = 0 then some headerOut else none
    decodeCommit := fun pv => if pv = 1 then some commitOut else none
    decodeState := fun pv => if pv = 2 then some stateOut else none
    parseLight := fun _ => some (), validatorsHash := fun _ => some (sha256 [1, 2, 3])
    commitOk := fun _ => true
    carried := fun tx => if tx = challengeTx then some (graph, ⟨[], 3, [], []⟩) else none
    decodeWatch := fun _ => ⟨claimWork, 0, toyTxid commitTx⟩
    xonlyOk := fun _ => true, taprootOk := fun _ _ _ _ _ => true }

def proof (pv : Nat) : Proof Nat := ⟨[], pv, [], []⟩

def commitSpv : Spv := ⟨commitTx, 0, [toyTxid challengeTx], block, 0, []⟩

/-- The claim for the genesis of the commitment is accepted with the work of
the header output and the height of the block. -/
theorem example_accepted : watch (env 7) (toyTxid commitTx) (proof 0) (proof 1) (proof 2)
    commitSpv = some ⟨7, 0, toyTxid commitTx⟩ := by
  decide +kernel

/-- Rejected: another genesis, a state proof in place of the header proof,
and a Merkle path that does not lead to the block's root. -/
theorem example_rejected :
    (watch (env 7) zeros (proof 0) (proof 1) (proof 2) commitSpv).isNone = true ∧
    (watch (env 7) (toyTxid commitTx) (proof 2) (proof 1) (proof 2) commitSpv).isNone = true ∧
    (watch (env 7) (toyTxid commitTx) (proof 0) (proof 1) (proof 2)
      { commitSpv with path := [zeros] }).isNone = true := by
  decide +kernel

end Toy

end BitVM.Circuits.Watchtower
