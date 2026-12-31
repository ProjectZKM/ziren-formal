import Projects.BitVMNode.Circuits.CommitModel

/-! Reviewed model of the state-chain guest: `state_chain_circuit` in
`circuits/crates/state-chain/src/lib.rs`, `StateChainState::apply_blocks` and
`execute_el_block_and_check_withdraw_tx` in `state_chain.rs`, and
`check_el_block_from_payload` in `cbft.rs`. A panic is `none`. The EVM
executor, Keccak, the header hash, JSON and protobuf decoding are the
parameters of `Env`. SHA-256, the withdrawal leaf, the data-hash tree and the
accumulator are concrete. -/

set_option linter.deprecated false

namespace BitVM.Circuits.StateModel
open Sha256 Model

/-- The fields of `alloy_consensus::Header` that the circuit reads. -/
structure EvmHeader where
  number : Nat
  parentHash : Bytes
  rest : Bytes
deriving DecidableEq, Repr

/-- `ExecutionPayload` as far as it is compared. -/
structure Payload where
  number : Nat
  hash : Bytes
  parent : Bytes
deriving DecidableEq, Repr

/-- `WithdrawalSlot`: contract, base slot, graph ids. -/
structure Slot where
  gateway : Bytes
  base : Bytes
  graphs : List Bytes
deriving DecidableEq, Repr

/-- `WITHDRAW_DATA_BASE_SLOT`: slot 16 as a 32-byte word. -/
def baseSlot : Bytes := List.replicate 31 0 ++ [16]

/-- `withdrawal_leaf`. -/
def withdrawalLeaf (gateway graph : Bytes) : Bytes :=
  sha256 (Guest.tag "bitvm/withdrawal-leaf/v1" ++ gateway ++ graph)

/-- The 64-byte Keccak input for a graph id: the id, sixteen zero bytes, the
base slot. -/
def slotPreimage (graph base : Bytes) : Bytes := graph ++ List.replicate 16 0 ++ base

/-- `largest_power_of_two_less_than` for at least two items. -/
def splitPoint (n : Nat) : Nat := 2 ^ Nat.log2 (n - 1)

/-- `compute_merkle_root`: the RFC 6962 tree. The first argument bounds the
depth. -/
def treeRoot : Nat → List Bytes → Bytes
  | _, [] => sha256 []
  | _, [x] => sha256 (0 :: x)
  | 0, _ => []
  | fuel + 1, xs =>
    sha256 (1 :: treeRoot fuel (xs.take (splitPoint xs.length)) ++
      treeRoot fuel (xs.drop (splitPoint xs.length)))

/-- `merkle_root_from_base64_txns`. -/
def dataRoot (txns : List Bytes) : Bytes := treeRoot txns.length (txns.map sha256)

/-- `CircuitStateBlock` over an abstract `EthClientExecutorInput`. -/
structure Block (B : Type) where
  cosmosTxns : List Bytes
  cosmosBlock : Bytes
  evm : B
  withdrawals : List Slot

/-- `StateChainState`. -/
structure State where
  height : Nat
  genesisHash : Bytes
  latestHash : Bytes
  latestCosmos : Bytes
  withdrawals : MMR
deriving DecidableEq, Repr

/-- The parts of the guest that are not modelled. `L` is a parsed light block. -/
structure Env (B L : Type) where
  /-- `EthClientExecutor::execute` with the slots and values to check. -/
  execute : B → List (Bytes × Bytes × Nat) → Option EvmHeader
  /-- `current_block.number` of the input. -/
  number : B → Nat
  /-- `current_block.hash_slow()` of the input. -/
  inputHash : B → Bytes
  /-- `Header::hash_slow`. -/
  hash : EvmHeader → Bytes
  keccak : Bytes → Bytes
  /-- `serde_json::from_slice::<LightBlock>`. -/
  parseLight : Bytes → Option L
  /-- `signed_header.header.data_hash` as 32 bytes. -/
  dataHash : L → Option Bytes
  /-- `parse_cbft_tx_payload` when it returns a payload. -/
  payload : Bytes → Option Payload

/-- `storage_info` of `execute_el_block_and_check_withdraw_tx`: the expected
value is the constant 1. -/
def storageInfo {B L : Type} (env : Env B L) (ws : List Slot) : List (Bytes × Bytes × Nat) :=
  ws.flatMap fun w => w.graphs.map fun g => (w.gateway, env.keccak (slotPreimage g w.base), 1)

/-- The leaves of `block_withdrawal_records`. -/
def records (ws : List Slot) : List Bytes :=
  ws.flatMap fun w => w.graphs.map fun g => withdrawalLeaf w.gateway g

/-- One iteration of `apply_blocks`. -/
def applyBlock {B L : Type} (env : Env B L) (s : State) (b : Block B) : Option State :=
  if b.withdrawals.any (fun w => w.base ≠ baseSlot) then none
  else
    match env.execute b.evm (storageInfo env b.withdrawals), env.parseLight b.cosmosBlock with
    | some hdr, some light =>
      if hdr.number ≠ env.number b.evm ∨ hdr.number ≠ s.height then none
      else if env.hash hdr = s.genesisHash then
        some { s with height := s.height + 1, latestHash := env.hash hdr,
                      latestCosmos := b.cosmosBlock }
      else
        match env.dataHash light, b.cosmosTxns.head?.bind env.payload,
            (records b.withdrawals).foldlM MMR.append s.withdrawals with
        | some dh, some pl, some mmr =>
          if hdr.parentHash ≠ s.latestHash ∨ pl.number ≠ env.number b.evm ∨
              pl.hash ≠ env.hash hdr ∨ pl.parent ≠ s.latestHash ∨ dh ≠ dataRoot b.cosmosTxns then
            none
          else some { s with height := s.height + 1, latestHash := env.hash hdr,
                             latestCosmos := b.cosmosBlock, withdrawals := mmr }
        | _, _, _ => none
    | _, _ => none

/-- `StateChainState::apply_blocks`. -/
def applyBlocks {B L : Type} (env : Env B L) (s : State) (bs : List (Block B)) : Option State :=
  bs.foldlM (applyBlock env) s

/-- `verifier::initial_history(ProgramType::State)`. -/
def initialHistory : Bytes := sha256 (Guest.tag "bitvm/vk-history-seed/v1" ++ [2])

/-- `verifier::next_history` for the state program. -/
def nextHistory (previousHistory previousId currentId : Bytes) : Bytes :=
  if previousId = currentId then previousHistory
  else sha256 (Guest.tag "bitvm/vk-history-step/v1" ++ ([2] ++ previousHistory ++ previousId))

/-- `verifier::proof_checkpoint` for the state program. -/
def proofCheckpoint (previousCheckpoint previousId currentId publicValuesHash : Bytes) : Bytes :=
  sha256 (Guest.tag "bitvm/proof-upgrade/v1" ++
    ([2] ++ previousCheckpoint ++ previousId ++ currentId ++ publicValuesHash))

/-- `StateChainCircuitOutput`. -/
structure Output where
  state : State
  selfId : Guest.ProgramId
  history : Bytes
  checkpoint : Bytes
deriving DecidableEq

inductive Prev (PV : Type)
  | genesis
  | proof (proof : Bytes) (publicValues : PV) (vkHash version : Bytes)

/-- `StateChainCircuitInput`. -/
structure Input (PV B : Type) where
  prev : Prev PV
  selfId : Guest.ProgramId
  blocks : List (Block B)

/-- Groth16 verification and bincode. -/
structure Proofs (PV : Type) where
  verify : Bytes → PV → Bytes → Bytes → Option Guest.ProgramId
  decode : PV → Option Output
  encode : Output → PV
  digest : PV → Bytes

/-- `state_chain_circuit`. -/
def circuit {PV B L : Type} (env : Env B L) (pr : Proofs PV) (i : Input PV B) : Option Output :=
  match i.prev with
  | .genesis =>
    match i.blocks with
    | [] => none
    | first :: _ =>
      (applyBlocks env ⟨env.number first.evm, env.inputHash first.evm, env.inputHash first.evm,
        first.cosmosBlock, ⟨[], 0⟩⟩ i.blocks).map fun s =>
          ⟨s, i.selfId, initialHistory, List.replicate 32 0⟩
  | .proof p pv vk ver =>
    match pr.verify p pv vk ver with
    | none => none
    | some previousId =>
      match pr.decode pv with
      | none => none
      | some out =>
        if out.selfId ≠ previousId then none
        else (applyBlocks env out.state i.blocks).map fun s =>
          ⟨s, i.selfId, nextHistory out.history previousId i.selfId,
            if previousId = i.selfId then out.checkpoint
            else proofCheckpoint out.checkpoint previousId i.selfId (pr.digest pv)⟩

/-- The guest `main`. -/
def main {PV B L : Type} (env : Env B L) (pr : Proofs PV) (i : Input PV B) : Option PV :=
  (circuit env pr i).map pr.encode

end BitVM.Circuits.StateModel
