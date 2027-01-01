import Composition.Metis.Settlement

/-! Metis settlement interface and the two directions of Outbox authentication.
The verifier's binding to a successful aggregation run is a named premise. -/
open Aeneas Aeneas.Std Spec metis_da Metis.Bridge

namespace Formal

/-- Equality of the 1024 committed bytes determines every public field, all
    three child keys and the network configuration. -/
theorem metis_abi (v w : SettlementPublicValues) (p : ProgramWords) (a : Adapter) :
    (serialize (l1Public w)).length = 896 ∧
    (serialize (adapterWords a.programs)).length = 128 ∧
    (adapterInput w a).length = 1024 ∧
    (adapterGuard w a ↔ w.proofConfigHash = a.proofConfigHash) ∧
    (guestInput v p = adapterInput w a ↔ v = w ∧ p = a.programs) := by
  obtain ⟨prefixSize, suffixSize, totalSize, _⟩ := layout w a
  exact ⟨prefixSize, suffixSize, totalSize, guard_iff w a, same_journal v w p a⟩

/-- Sufficient conditions on the other public inputs and the selected adapter
    for the projected guest computations to return the adapter's exact bytes. -/
theorem metis_output (f l : DaPublicValues) (k : Keys) (v : SettlementPublicValues)
    (a : Adapter) (publish : Bytes → List Bytes → Bytes) (masks : List Bytes)
    (keys : Approved k a.programs)
    (publication : v.rangePublicationCommitment = publish (packedRange f l) masks)
    (route : v.proofConfigHash = a.proofConfigHash) :
    adapterGuard v a ∧ output f l k v publish masks = .ok (adapterInput v a) :=
  projected_output f l k v a publish masks keys publication route

/-- For the approved program, guarded verification followed by a successful
    write connects the endpoint to an issued journal of that very program. -/
theorem metis_checkpoint (verify : Verifier) (key : Bytes) (issued : Journal → Prop)
    (r : Request) (proof : List Std.U8) (sound : SoundFor verify key issued)
    (approved : r.adapter.aggregationVkey = key) (guards : adapterGuard r.values r.adapter)
    (success : verify r.adapter.aggregationVkey (adapterInput r.values r.adapter) proof)
    (h : Std.U64) (e : Endpoint) (write : Stored h r e) :
    ∃ j, issued j ∧ Bound key j r ∧ j.values = r.values ∧ j.programs = r.adapter.programs ∧
      j.values.proofConfigHash = r.adapter.proofConfigHash ∧ e = endpoint j.values ∧
      j.values.post.consensusHeight = h ∧ h.val ≠ 0 ∧
      Continuous j.values.parent.outbox j.values.post.outbox := by
  obtain ⟨j, valid, bound⟩ := from_verifier verify key issued r proof sound approved guards success
  obtain ⟨_, fields, programs, config⟩ := bound_fields key j r bound
  exact ⟨j, valid, bound, fields, programs, config, retained key h j r e bound write⟩

/-- Metis to Ethereum. A historical root is backed by a separate storage
    verification at the committed execution state. -/
theorem metis_accepted (key : Bytes) (h : Std.U64) (j : Journal) (r : Request) (e : Endpoint)
    (storage : Storage) (recordID : Endpoint → Bytes) (expected : Bytes) (c : Claim) (len : Nat)
    (proof : Bound key j r) (write : Stored h r e)
    (accepted : VerifyAccepted storage recordID h expected e c len) :
    let post := j.values.post
    let cp := post.outbox
    recordID (endpoint j.values) = expected ∧ post.consensusHeight = h ∧ cp.present = true ∧
    cp.identity = c.source ∧ c.count.val ≠ 0 ∧
    ((cp.count = c.count ∧ len = 64 ∧ cp.root = c.root) ∨
     (c.count.val < cp.count.val ∧ c.capacity.val ≠ 0 ∧ c.count.val % c.capacity.val = 0 ∧
       storage post.executionStateRoot c cp.count)) :=
  accepted_root key h j r e storage recordID expected c len proof write accepted

/-- Ethereum to Metis. The claim uses the authenticated state for the supplied
    Ethereum origin and the selected source hub. -/
theorem metis_applied (hub : Storage) (o : Origin) (network supplied : Bytes) (c : Claim)
    (applied : VerifyApplied hub o network supplied c) :
    o.ethereumNetwork = network ∧ o.id = supplied ∧ c.capacity.val ≠ 0 ∧ c.count.val ≠ 0 ∧
    ∃ n, hub o.stateRoot c n ∧ (n = c.count ∨
      (c.count.val < n.val ∧ c.count.val % c.capacity.val = 0)) :=
  applied_root hub o network supplied c applied

end Formal
