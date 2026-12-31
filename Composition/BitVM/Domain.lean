import Projects.BitVMNode.BitvmGc.Graph.Proofs

/-! Types for the Rust to Solidity settlement boundary. The projection retains
scalar transaction identifiers, transaction components and successful calls. -/
namespace Composition.BitVM

inductive Field where
  | peginTxid | kickoffTxid | take1Txid | take2Txid
  | watchtowerChallengeInitTxid | proverAssertTxid | operatorCommitTimeoutTxid

inductive Part where
  | versionLE | inputs | outputs | zeroLock

inductive Action where
  | committee | processing | pegMatch | txMatch | verified | claim | complete | pay

/-- Serialized vectors include the count. The constructor supplies zero locktime. -/
structure Body where
  versionLE : Vector UInt8 4
  inputs : List UInt8
  outputs : List UInt8

def Body.part (b : Body) : Part → List UInt8
  | .versionLE => b.versionLE.toList
  | .inputs => b.inputs
  | .outputs => b.outputs
  | .zeroLock => [0, 0, 0, 0]

def Body.consensus (b : Body) : List UInt8 :=
  b.versionLE.toList ++ b.inputs ++ b.outputs ++ [0, 0, 0, 0]

/-- External calls are predicates for this invocation and its supplied proof.
The graph and withdrawal have already been selected at the same graph ID. -/
structure Invocation (α : Type) where
  posted : Field → α
  withdrawPeg : α
  zero : α
  raw : Body
  authorized : Prop
  processing : Prop
  verified : α → Prop
  rewardPaid : Prop

/-- Flags record successful writes performed by this call. -/
structure Writes where
  claimed : Bool := false
  completed : Bool := false

def allow {α : Type} (c : Invocation α) (candidate : α) (key : Field) : Action → Prop
  | .committee => c.authorized
  | .processing => c.processing
  | .pegMatch => c.posted .peginTxid ≠ c.zero ∧ c.posted .peginTxid = c.withdrawPeg
  | .txMatch => candidate = c.posted key
  | .verified => c.verified candidate
  | .pay => c.rewardPaid
  | .claim | .complete => True

def write (op : Action) (s : Writes) : Writes :=
  match op with
  | .claim => { s with claimed := true }
  | .complete => { s with completed := true }
  | _ => s

/-- A successful trace satisfies each guard and preserves all its writes.
Failure and rollback leave no successful trace. -/
def exec {α : Type} (c : Invocation α) (candidate : α) (key : Field) (out : Writes) :
    List Action → Writes → Prop
  | [], s => out = s
  | op :: ops, s => allow c candidate key op ∧ exec c candidate key out ops (write op s)

end Composition.BitVM
