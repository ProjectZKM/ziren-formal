import Projects.ZirenMetis.Bridge.Layout

/-! Projections at the successful return of aggregate and the successful write in
acceptRange. The selected verifier and its proof relation remain parameters. -/
open Aeneas Aeneas.Std Spec
namespace Metis.Bridge
noncomputable section

structure Adapter where
  proofConfigHash : Bytes
  aggregationVkey : Bytes
  programs : ProgramWords

def guestInput (v : SettlementPublicValues) (p : ProgramWords) : List Std.U8 :=
  serialize (rustPublic v ++ rustPrograms p)

def adapterInput (v : SettlementPublicValues) (a : Adapter) : List Std.U8 :=
  serialize (l1Public v ++ adapterWords a.programs)

def adapterGuard (v : SettlementPublicValues) (a : Adapter) : Prop :=
  let data := serialize (l1Public v)
  data.length = publicBytes ∧ (data.drop configOffset).take 32 = a.proofConfigHash.val

structure Journal where
  values : SettlementPublicValues
  programs : ProgramWords

structure Request where
  values : SettlementPublicValues
  adapter : Adapter

/-- The equation required from the proof layer, including the precise program key.
  It does not follow from a successful staticcall alone. -/
def Bound (key : Bytes) (j : Journal) (r : Request) : Prop :=
  r.adapter.aggregationVkey = key ∧ adapterGuard r.values r.adapter ∧
  guestInput j.values j.programs = adapterInput r.values r.adapter

/-- Fields of the Accepted record together with the network and instance that scope
  acceptedID. The hash itself is left abstract. -/
structure Endpoint where
  network : Bytes
  settlement : Bytes
  record : AcceptedRecord

def endpoint (v : SettlementPublicValues) : Endpoint :=
  ⟨v.network, v.«instance», v.batchCommitment, v.proofConfigHash, v.post⟩

def Continuous (before after : OutboxCheckpoint) : Prop :=
  before.present = true → after.present = true ∧ after.identity = before.identity ∧
  before.count.val ≤ after.count.val ∧ (before.count = after.count → before.root = after.root)

/-- Projection of the successful store, retaining the endpoint and continuity checks.
  Authorization, route eligibility, publication and verifier success are external. -/
def Stored (height : Std.U64) (r : Request) (e : Endpoint) : Prop :=
  height.val ≠ 0 ∧ height = r.values.post.consensusHeight ∧
  Continuous r.values.parent.outbox r.values.post.outbox ∧ e = endpoint r.values

structure Claim where
  source : Bytes
  capacity : Std.U64
  count : Std.U64
  root : Bytes

/-- A projection of OutboxStorage.verify. The storage relation represents the
  external deployment, canonical decoding, slot and storage-tail checks together. -/
abbrev Storage := Bytes → Claim → Std.U64 → Prop

def RootAt (storage : Storage) (stateRoot : Bytes) (c : Claim) (globalCount : Std.U64) : Prop :=
  storage stateRoot c globalCount ∧ c.capacity.val ≠ 0 ∧ c.count.val ≠ 0 ∧
  (globalCount = c.count ∨
   (c.count.val < globalCount.val ∧ c.count.val % c.capacity.val = 0))

/-- Metis to Ethereum. The endpoint has been read from the selected settlement. -/
def VerifyAccepted (storage : Storage) (recordID : Endpoint → Bytes)
    (height : Std.U64) (id : Bytes) (e : Endpoint) (c : Claim) (rawLength : Nat) : Prop :=
  let post := e.record.postAnchor
  let cp := post.outbox
  height.val ≠ 0 ∧ post.consensusHeight = height ∧ recordID e = id ∧
  cp.present = true ∧ cp.identity = c.source ∧ c.count.val ≤ cp.count.val ∧ c.count.val ≠ 0 ∧
  (if cp.count = c.count then rawLength = 64 ∧ cp.root = c.root
   else RootAt storage post.executionStateRoot c cp.count)

/-- Ethereum to Metis. Use the L1Origin state and pinned L1 hub, independently
  of Accepted records. The origin lookup and supply of canonical proof data are external. -/
structure Origin where
  id : Bytes
  ethereumNetwork : Bytes
  stateRoot : Bytes

def VerifyApplied (hub : Storage) (origin : Origin) (network supplied : Bytes) (c : Claim) : Prop :=
  origin.ethereumNetwork = network ∧ origin.id = supplied ∧
  ∃ globalCount, RootAt hub origin.stateRoot c globalCount

end
end Metis.Bridge
