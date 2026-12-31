import Projects.BitVMNode.Circuits.CommitModel
import Projects.BitVMNode.Circuits.StateModel

/-! Reviewed model of the watchtower guest: `watch_longest_chain` in
`circuits/crates/bitcoin-light-client-circuit/src/lib.rs` with the functions it
calls there, and its `main`. The checks it shares with the operator guest are
`base`. A panic is `none`. Groth16 verification, the decoders, the tendermint
light-client checks, the Taproot signature check and the layout of a challenge
commitment are the parameters of `Env`, which both guests use. -/

set_option linter.deprecated false

namespace BitVM.Circuits.LightModel
open Sha256 (Bytes sha256)
open Model (MMR spvVerify)
open CommitModel (Tx TxOut Ids Crypto zero32 extractCommitment commitmentDigest)
open Thresholds (Claim claimOk)

/-- `ROOT_COMMIT_PROGRAM_ID`. -/
def rootCommitProgramId : Bytes :=
  [248, 154, 227, 184, 93, 216, 90, 0, 108, 106, 113, 190, 62, 19, 110, 183, 228, 22, 237, 180,
    163, 226, 216, 185, 143, 78, 151, 109, 4, 161, 204, 164]

/-- `verifier::finalize_history` for a program type. -/
def finalizeHistory (type : Nat) (history id : Bytes) : Bytes :=
  sha256 (Guest.tag "bitvm/vk-history-final/v1" ++ [type] ++ history ++ id)

/-- `verifier::program_history_root`. -/
def programHistoryRoot (header state : Bytes) : Bytes :=
  sha256 (Guest.tag "bitvm/program-history/v1" ++ header ++ state)

/-- `verifier::proof_checkpoint_root`. -/
def proofCheckpointRoot (header state : Bytes) : Bytes :=
  sha256 (Guest.tag "bitvm/proof-checkpoint-root/v1" ++ header ++ state)

/-- The proof fields of a `*CircuitInput`. -/
structure Proof (PV : Type) where
  proof : Bytes
  publicValues : PV
  vkHash : Bytes
  version : Bytes

/-- `SPV`. -/
structure Spv where
  tx : Tx
  index : Nat
  path : List Bytes
  header : Consensus.Header
  leafIndex : Nat
  mmrPath : List Bytes

/-- `WatchtowerPublicOutputs` as numbers: work big-endian, height
little-endian in the program. -/
structure WatchOutput where
  work : Nat
  height : Nat
  genesis : Bytes
deriving DecidableEq, Repr

/-- The parts of the two guests that are not modelled. `L` is a parsed light
block. -/
structure Env (PV Seq L : Type) where
  crypto : Crypto Seq
  /-- `verifier::verify_groth16_proof`. -/
  verify : Bytes → PV → Bytes → Bytes → Option Bytes
  /-- `ZKMPublicValues::read::<BlockHeaderCircuitOutput>`. -/
  decodeHeader : PV → Option Guest.Output
  /-- `decode_commit_chain_circuit_output`. -/
  decodeCommit : PV → Option (CommitModel.Output Seq)
  /-- `ZKMPublicValues::read::<StateChainCircuitOutput>`. -/
  decodeState : PV → Option StateModel.Output
  /-- `serde_json::from_slice::<LightBlock>`. -/
  parseLight : Bytes → Option L
  /-- `signed_header.header.validators_hash` when it is the SHA-256 variant. -/
  validatorsHash : L → Option Bytes
  /-- `verify_sequencer_commit` returns. -/
  commitOk : L → Bool
  /-- `extract_data_from_commitment_outputs` and `parse_watchtower_commitment`:
  the graph id and the proof fields a challenge transaction carries. -/
  carried : Tx → Option (Bytes × Proof PV)
  /-- `decode_watchtower_public_outputs` on the 68 carried bytes. -/
  decodeWatch : PV → WatchOutput
  /-- `XOnlyPublicKey::from_slice` succeeds. -/
  xonlyOk : Bytes → Bool
  /-- `verify_taproot_leaf_schnorr_signature` returns `Ok`. -/
  taprootOk : Bytes → Tx → Nat → List TxOut → Bytes → Bool

/-- A failed assertion ends the run. -/
def check (p : Prop) [Decidable p] : Option Unit := if p then some () else none

@[simp] theorem check_some {p : Prop} [Decidable p] {u : Unit} : check p = some u ↔ p := by
  unfold check; split <;> simp_all

/-- `verify_commitment_authorization` with the pinned root id. -/
def Authorized {Seq : Type} (commit : CommitModel.Output Seq) (header : Guest.Output)
    (state : StateModel.Output) (headerId stateId commitId seqHash : Bytes) : Prop :=
  commitId = rootCommitProgramId ∧ commit.state.ids.Valid ∧
  commitId = commit.state.ids.commit ∧ commit.selfId = commitId ∧
  headerId = commit.state.ids.header ∧ header.selfId = headerId ∧
  stateId = commit.state.ids.state ∧ state.selfId = stateId ∧
  proofCheckpointRoot header.checkpoint state.checkpoint = commit.state.checkpointRoot ∧
  (extractCommitment commit.state.tx.outputs).isSome ∧
  extractCommitment commit.state.tx.outputs = commitmentDigest seqHash state.state.genesisHash
    (programHistoryRoot (finalizeHistory 1 header.history headerId)
      (finalizeHistory 2 state.history stateId))
    (proofCheckpointRoot header.checkpoint state.checkpoint) commit.state.ids

instance {Seq : Type} (commit : CommitModel.Output Seq) (header : Guest.Output)
    (state : StateModel.Output) (h s c q : Bytes) : Decidable (Authorized commit header state h s c q) := by
  unfold Authorized; infer_instance

/-- `SPV::verify`. -/
def spvHeight {Seq : Type} (c : Crypto Seq) (spv : Spv) (mmr : MMR) : Option Nat :=
  spvVerify (c.txid spv.tx) spv.index spv.path spv.header spv.leafIndex spv.mmrPath mmr

/-- What both programs establish first. -/
structure Base (Seq : Type) where
  commit : CommitModel.Output Seq
  header : Guest.Output
  state : StateModel.Output
  height : Nat

/-- The checks common to `watch_longest_chain` and `propose_longest_chain`:
the three proofs, the inclusion of the latest commitment, the consensus
commit of the latest state block and the authorization by the commitment.
`block_height + 1` wraps in a release build. -/
def base {PV Seq L : Type} (env : Env PV Seq L) (genesis : Bytes) (hp cp sp : Proof PV)
    (spv : Spv) : Option (Base Seq) := do
  let commitId ← env.verify cp.proof cp.publicValues cp.vkHash cp.version
  let commit ← env.decodeCommit cp.publicValues
  check (env.crypto.txid commit.state.tx = env.crypto.txid spv.tx)
  check (genesis = commit.state.genesis)
  let headerId ← env.verify hp.proof hp.publicValues hp.vkHash hp.version
  let header ← env.decodeHeader hp.publicValues
  check (header.state.mmr.size = (header.state.height + 1) % 2 ^ 32)
  let height ← spvHeight env.crypto spv header.state.mmr
  let stateId ← env.verify sp.proof sp.publicValues sp.vkHash sp.version
  let state ← env.decodeState sp.publicValues
  let light ← env.parseLight state.state.latestCosmos
  check (env.commitOk light = true)
  let seqHash ← env.validatorsHash light
  check (env.crypto.seqHash commit.state.sequencers = some seqHash)
  check (Authorized commit header state headerId stateId commitId seqHash)
  pure ⟨commit, header, state, height⟩

/-- `watch_longest_chain` and the three commits of the watchtower `main`. -/
def watch {PV Seq L : Type} (env : Env PV Seq L) (genesis : Bytes) (hp cp sp : Proof PV)
    (spv : Spv) : Option WatchOutput :=
  (base env genesis hp cp sp spv).map fun b => ⟨b.header.state.totalWork, b.height, genesis⟩

end BitVM.Circuits.LightModel
