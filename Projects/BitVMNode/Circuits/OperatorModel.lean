import Projects.BitVMNode.Circuits.LightModel

/-! Reviewed model of the operator guest: `propose_longest_chain` in
`circuits/crates/bitcoin-light-client-circuit/src/lib.rs` with the functions it
calls there, and its `main`. It continues `LightModel`, whose `base` holds the
checks shared with the watchtower guest. -/

set_option linter.deprecated false

namespace BitVM.Circuits.LightModel
open Sha256 (Bytes sha256)
open Model (MMR spvVerify)
open CommitModel (Tx TxOut Ids Crypto zero32 extractCommitment commitmentDigest)
open Thresholds (Claim claimOk)

/-- `IndexedWatchtowerChallenge`. -/
structure Challenge where
  nodeIndex : Nat
  spv : Spv
  prevTxs : List Tx

/-- `checked_transaction_prevouts`. -/
def checkedPrevouts {Seq : Type} (c : Crypto Seq) (tx : Tx) (prevs : List Tx) :
    Option (List TxOut) :=
  if prevs.length ≠ tx.inputs.length then none
  else (tx.inputs.zip prevs).mapM fun x =>
    if c.txid x.2 ≠ x.1.prevTxid then none else x.2.outputs[x.1.vout]?

/-- The tail of the challenge loop: a commitment that does not parse, a proof
that does not verify, another program or another graph is skipped. Otherwise
`check_watchtower_claim_against_operator` decides. -/
def claimPasses {PV Seq L : Type} (env : Env PV Seq L) (watchtowerId graphId genesis : Bytes)
    (work height : Nat) (tx : Tx) : Bool :=
  match env.carried tx with
  | none => true
  | some (graph, pf) =>
    match env.verify pf.proof pf.publicValues pf.vkHash pf.version with
    | none => true
    | some id =>
      if id ≠ watchtowerId ∨ graph ≠ graphId then true
      else
        claimOk ⟨(env.decodeWatch pf.publicValues).genesis, (env.decodeWatch pf.publicValues).work,
          (env.decodeWatch pf.publicValues).height⟩ genesis work height

/-- One iteration of the challenge loop. -/
def challenge {PV Seq L : Type} (env : Env PV Seq L) (b : Base Seq) (graphId genesis initTxid : Bytes)
    (initTx : Option Tx) (keys : List Bytes) (ch : Challenge) : Option Unit := do
  let h ← spvHeight env.crypto ch.spv b.header.state.mmr
  check (h ≤ b.header.state.height)
  let inputIndex ← ch.spv.tx.inputs.findIdx?
    (fun i => i.prevTxid = initTxid ∧ i.vout = 2 * ch.nodeIndex)
  let prevOuts ← checkedPrevouts env.crypto ch.spv.tx ch.prevTxs
  let init ← initTx
  let prevOut ← init.outputs[2 * ch.nodeIndex]?
  let key ← keys[ch.nodeIndex]?
  check (env.xonlyOk key = true)
  check (prevOuts[inputIndex]? = some prevOut)
  check (env.taprootOk ([32] ++ key ++ [172]) ch.spv.tx inputIndex prevOuts key = true)
  check (claimPasses env b.commit.state.ids.watchtower graphId genesis b.header.state.totalWork
    b.height ch.spv.tx = true)

/-- `hash_operator_constant`. -/
def operatorConstant (graphId genesis gateway initTxid : Bytes) (keys : List Bytes) : Bytes :=
  sha256 (Guest.tag "bitvm/operator-constant/v4" ++ graphId ++ genesis ++ gateway ++ initTxid ++
    [keys.length / 256 % 256, keys.length % 256] ++ keys.flatten)

/-- `OperatorPublicOutputs`, the bitmap as a number. -/
structure OperatorOutput where
  best : Bytes
  constant : Bytes
  included : Nat
deriving DecidableEq, Repr

/-- The inputs of the operator `main` other than the proofs. -/
structure Request where
  included : Nat
  graphId : Bytes
  genesis : Bytes
  gateway : Bytes
  withdrawalIndex : Nat
  withdrawalPath : List Bytes
  initTxid : Bytes
  initTx : Option Tx
  keys : List Bytes
  challenges : List Challenge
  committed : Bytes

/-- `validate_watchtower_challenge_indices`. -/
def IndicesOk (included count : Nat) (indices : List Nat) : Prop :=
  count ≠ 0 ∧ count ≤ 256 ∧ (∀ i ∈ indices, i < count) ∧ indices.Nodup ∧
    ∀ i < 256, included.testBit i = decide (i ∈ indices)

instance (a b : Nat) (l : List Nat) : Decidable (IndicesOk a b l) := by
  unfold IndicesOk; infer_instance

/-- `propose_longest_chain` and the three commits of the operator `main`. -/
def propose {PV Seq L : Type} (env : Env PV Seq L) (r : Request) (hp cp sp : Proof PV)
    (spv : Spv) : Option OperatorOutput := do
  let b ← base env r.genesis hp cp sp spv
  check (IndicesOk r.included r.keys.length (r.challenges.map (·.nodeIndex)))
  check ((r.initTx.map env.crypto.txid).getD r.initTxid = r.initTxid)
  check (r.challenges ≠ [] → r.initTx.isSome = true)
  check (∀ ch ∈ r.challenges,
    (challenge env b r.graphId r.genesis r.initTxid r.initTx r.keys ch).isSome = true)
  check (b.state.state.withdrawals.verifyProof (StateModel.withdrawalLeaf r.gateway r.graphId)
    r.withdrawalIndex r.withdrawalPath = true)
  check (r.committed = b.header.state.best)
  pure ⟨r.committed, operatorConstant r.graphId r.genesis r.gateway r.initTxid r.keys, r.included⟩

end BitVM.Circuits.LightModel
