import Projects.BitVMNode.Circuits.Guest
import Projects.BitVMNode.Circuits.Thresholds

/-! Reviewed model of the commit-chain guest: `commit_chain_circuit` in
`circuits/crates/commit-chain/src/lib.rs`, `CommitChainState::apply_commit` in
`commit_chain.rs` and the witness check of `publisher.rs`. A panic or an error
that is unwrapped is `none`. Transaction ids, the tendermint validator-set
hash, the BIP143 signature hash, DER parsing and ECDSA verification are the
parameters of `Crypto`. SHA-256 and the script layouts are concrete. -/

set_option linter.deprecated false

namespace BitVM.Circuits.CommitModel
open Sha256 Guest Thresholds

/-- `[0u8; 32]`. -/
def zero32 : Bytes := List.replicate 32 0

/-- `bitcoin::TxIn`. -/
structure TxIn where
  prevTxid : Bytes
  vout : Nat
  scriptSig : Bytes
  sequence : Nat
  witness : List Bytes
deriving DecidableEq, Repr

/-- `bitcoin::TxOut`. -/
structure TxOut where
  value : Nat
  script : Bytes
deriving DecidableEq, Repr

/-- `bitcoin::Transaction`. -/
structure Tx where
  version : Nat
  lockTime : Nat
  inputs : List TxIn
  outputs : List TxOut
deriving DecidableEq, Repr

/-- The loop that replaces every input witness by `Witness::new()`. -/
def Tx.strip (t : Tx) : Tx := { t with inputs := t.inputs.map fun i => { i with witness := [] } }

/-- `AuthorizedProgramIds`. -/
structure Ids where
  header : Bytes
  state : Bytes
  commit : Bytes
  watchtower : Bytes
deriving DecidableEq, Repr

/-- `AuthorizedProgramIds::validate`. -/
def Ids.Valid (i : Ids) : Prop := zero32 ∉ [i.header, i.state, i.commit, i.watchtower]

instance (i : Ids) : Decidable i.Valid := by unfold Ids.Valid; infer_instance

/-- The functions the model does not define. -/
structure Crypto (Seq : Type) where
  /-- `Transaction::compute_txid` as raw bytes. -/
  txid : Tx → Bytes
  /-- `sequencer_hash`, `none` when a conversion panics or the hash is not
  the SHA-256 variant. -/
  seqHash : List Seq → Option Bytes
  /-- `SighashCache::p2wsh_signature_hash` of an input for a script, an amount
  and the sighash byte of the signature, read with `from_consensus`. -/
  sighash : Tx → Nat → Bytes → Nat → Nat → Bytes
  /-- `EcdsaSignature::from_der` succeeds. -/
  der : Bytes → Bool
  /-- `verify_ecdsa` of a DER signature for a key and a message. -/
  ecdsa : Bytes → Bytes → Bytes → Bool

/-- `validate_publisher_set`. Keys are their 33-byte serializations. -/
def ValidSet (keys : List Bytes) (threshold : Nat) : Prop :=
  keys ≠ [] ∧ keys.length ≤ 20 ∧ threshold ≠ 0 ∧ threshold ≤ keys.length ∧ keys.Nodup

instance (keys : List Bytes) (t : Nat) : Decidable (ValidSet keys t) := by
  unfold ValidSet; infer_instance

/-- `Builder::push_int` for 1 to 20: `OP_1` to `OP_16`, then a one-byte push. -/
def pushInt (n : Nat) : Bytes := if n ≤ 16 then [80 + n] else [1, n]

/-- `create_sequencer_update_script` after validation: threshold, the keys as
33-byte pushes, the key count, `OP_CHECKMULTISIG`. -/
def updateScript (keys : List Bytes) (threshold : Nat) : Bytes :=
  pushInt threshold ++ keys.flatMap (fun k => 33 :: k) ++ pushInt keys.length ++ [174]

/-- `ScriptBuf::new_p2wsh(&script.wscript_hash())`. -/
def p2wsh (script : Bytes) : Bytes := [0, 32] ++ sha256 script

/-- `commit_chain_commitment_digest`. The three assertions are the guard. -/
def commitmentDigest (seqHash evmGenesis historyRoot checkpointRoot : Bytes) (ids : Ids) :
    Option Bytes :=
  if historyRoot = zero32 ∨ checkpointRoot = zero32 ∨ ¬ ids.Valid then none
  else some (sha256 (tag "bitvm/commit-chain/v2" ++ seqHash ++ evmGenesis ++ historyRoot ++
    checkpointRoot ++ ids.header ++ ids.state ++ ids.commit ++ ids.watchtower))

/-- `extract_commit_chain_commitment`: exactly two outputs, the second of zero
value with the script `OP_RETURN` and one minimal push of 32 bytes. -/
def extractCommitment : List TxOut → Option Bytes
  | [_, ⟨0, 106 :: 32 :: d⟩] => if d.length = 32 then some d else none
  | _ => none

/-- `verify_p2wsh_multisig_witness` for input 0. `none` is `Err`. The matching
loop is `Thresholds.matched`. -/
def publisherWitness {Seq : Type} (c : Crypto Seq) (tx : Tx) (prevout : TxOut)
    (keys : List Bytes) (threshold : Nat) : Option Bool :=
  let redeem := updateScript keys threshold
  match tx.inputs with
  | [] => none
  | i0 :: _ =>
    if prevout.script ≠ p2wsh redeem then none
    else if i0.witness.length < 2 then none
    else if i0.witness.getLast? ≠ some redeem then none
    else
      let raw := (i0.witness.drop 1).take (i0.witness.length - 2)
      if raw = [] then some false
      else if raw.any (fun s => s = [] ∨ !c.der s.dropLast) then none
      else some (decide (threshold ≤ matched
        (fun s k => c.ecdsa s.dropLast k (c.sighash tx 0 redeem prevout.value (s.getLastD 0)))
        threshold keys raw 0))

/-- `CircuitCommit`. -/
structure Commit (Seq : Type) where
  tx : Tx
  genesis : Bytes
  keys : List Bytes
  threshold : Nat
  nextKeys : Option (List Bytes)
  nextThreshold : Option Nat
  sequencers : List Seq
  evmGenesis : Bytes
  historyRoot : Bytes
  height : Nat
  checkpointRoot : Bytes
  ids : Ids

/-- `CircuitCommit::active_publisher_set`. -/
def Commit.activeSet {Seq : Type} (m : Commit Seq) : List Bytes × Nat :=
  match m.nextKeys, m.nextThreshold with
  | some k, some t => (k, t)
  | _, _ => (m.keys, m.threshold)

/-- `CommitChainState`. -/
structure State (Seq : Type) where
  height : Nat
  tx : Tx
  genesis : Bytes
  sequencers : List Seq
  keys : List Bytes
  threshold : Nat
  checkpointRoot : Bytes
  ids : Ids

/-- `CommitChainState::new`. -/
def State.new {Seq : Type} (genesis : Bytes) : State Seq :=
  { height := 2 ^ 32 - 1, tx := ⟨2, 0, [], []⟩, genesis := genesis, sequencers := [], keys := [],
    threshold := 2 ^ 16 - 1, checkpointRoot := zero32, ids := ⟨zero32, zero32, zero32, zero32⟩ }

/-- The assertions of one iteration of `apply_commit`. -/
def Checks {Seq : Type} (c : Crypto Seq) (s : State Seq) (m : Commit Seq) : Prop :=
  m.genesis = s.genesis ∧
  (s.tx.outputs = [] → c.txid m.tx = s.genesis) ∧
  (extractCommitment m.tx.outputs).isSome ∧
  extractCommitment m.tx.outputs = (c.seqHash m.sequencers).bind (fun sh =>
    commitmentDigest sh m.evmGenesis m.historyRoot m.checkpointRoot m.ids) ∧
  (s.tx.outputs ≠ [] →
    m.tx.inputs.head?.map (fun i => (i.prevTxid, i.vout)) = some (c.txid s.tx, 0) ∧
    ValidSet s.keys s.threshold ∧
    s.tx.outputs.head?.bind (fun prevout => publisherWitness c m.tx prevout s.keys s.threshold) =
      some true) ∧
  ValidSet m.activeSet.1 m.activeSet.2 ∧
  m.tx.outputs.head?.map (·.script) = some (p2wsh (updateScript m.activeSet.1 m.activeSet.2))

instance {Seq : Type} [DecidableEq Seq] (c : Crypto Seq) (s : State Seq) (m : Commit Seq) :
    Decidable (Checks c s m) := by unfold Checks; infer_instance

/-- One iteration of `apply_commit`. The stored height is the input's. -/
def applyCommit {Seq : Type} [DecidableEq Seq] (c : Crypto Seq) (s : State Seq)
    (m : Commit Seq) : Option (State Seq) :=
  if Checks c s m then
    some { height := m.height, tx := m.tx.strip, genesis := s.genesis, sequencers := m.sequencers,
           keys := m.activeSet.1, threshold := m.activeSet.2, checkpointRoot := m.checkpointRoot,
           ids := m.ids }
  else none

/-- `CommitChainState::apply_commit`. -/
def applyCommits {Seq : Type} [DecidableEq Seq] (c : Crypto Seq) (s : State Seq)
    (ms : List (Commit Seq)) : Option (State Seq) :=
  ms.foldlM (applyCommit c) s

/-- `CommitChainCircuitOutput`. -/
structure Output (Seq : Type) where
  state : State Seq
  selfId : ProgramId

/-- `CommitChainPrevProofType` with the proof fields. -/
inductive Prev (PV : Type)
  | genesis
  | proof (proof : Bytes) (publicValues : PV) (vkHash version : Bytes)

/-- `CommitChainCircuitInput`. -/
structure Input (PV Seq : Type) where
  prev : Prev PV
  selfId : ProgramId
  commits : List (Commit Seq)

/-- Groth16 verification and bincode. -/
structure Env (PV Seq : Type) where
  /-- `verifier::verify_groth16_proof`. -/
  verify : Bytes → PV → Bytes → Bytes → Option ProgramId
  /-- `decode_commit_chain_circuit_output`. -/
  decode : PV → Option (Output Seq)
  /-- `zkm_zkvm::io::commit`. -/
  encode : Output Seq → PV

/-- `commit_chain_circuit`. -/
def circuit {PV Seq : Type} [DecidableEq Seq] (c : Crypto Seq) (env : Env PV Seq)
    (i : Input PV Seq) : Option (Output Seq) :=
  match i.commits with
  | [] => none
  | first :: _ =>
    match i.prev with
    | .genesis => (applyCommits c (.new first.genesis) i.commits).map fun s => ⟨s, i.selfId⟩
    | .proof p pv vk ver =>
      match env.verify p pv vk ver with
      | none => none
      | some previousId =>
        match env.decode pv with
        | none => none
        | some out =>
          if out.selfId ≠ previousId ∨ previousId ≠ i.selfId then none
          else (applyCommits c out.state i.commits).map fun s => ⟨s, i.selfId⟩

/-- The guest `main`. -/
def main {PV Seq : Type} [DecidableEq Seq] (c : Crypto Seq) (env : Env PV Seq)
    (i : Input PV Seq) : Option PV :=
  (circuit c env i).map env.encode

end BitVM.Circuits.CommitModel
