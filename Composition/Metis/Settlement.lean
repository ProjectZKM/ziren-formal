import Lib.Bridge
import Projects.Ziren.ZkmProver.Proofs
import Projects.ZirenMetis.MetisAggregation.Proofs
import Projects.ZirenMetis.Bridge.Model

/-! Composition from the extracted range/key encoders to the data recorded by L1. -/
open Aeneas Aeneas.Std Spec metis_da metis_aggregation zkm_prover.utils
namespace Metis.Bridge
noncomputable section

theorem layout (v : SettlementPublicValues) (a : Adapter) :
    (serialize (l1Public v)).length = 896 ∧
    (serialize (adapterWords a.programs)).length = 128 ∧
    (adapterInput v a).length = 1024 ∧
    (serialize (l1Record (endpoint v).record)).length = 384 ∧
    guestInput v a.programs = adapterInput v a := by
  unfold adapterInput
  simp only [byte_length, List.length_append, l1Public, l1Record, adapterWords,
    List.length_cons, List.length_nil]
  exact ⟨trivial, trivial, trivial, trivial, rfl⟩

theorem third_word (x y z : Bytes) (ws : List Bytes) :
    ((serialize (x :: y :: z :: ws)).drop configOffset).take 32 = z.val := by
  change ((x.val ++ (y.val ++ (z.val ++ serialize ws))).drop 64).take 32 = z.val
  have size : (x.val ++ y.val).length = 64 := by simp
  have width : z.val.length = 32 := by simp
  rw [← List.append_assoc, ← size, List.drop_left]
  simpa only [width] using (List.take_left (l₁ := z.val) (l₂ := serialize ws))

theorem guard_iff (v : SettlementPublicValues) (a : Adapter) :
    adapterGuard v a ↔ v.proofConfigHash = a.proofConfigHash := by
  unfold adapterGuard
  dsimp only
  rw [(layout v a).1, l1Public, third_word, ← Std.Array.eq_iff]
  exact and_iff_right rfl

set_option maxHeartbeats 700000 in
theorem same_journal (v w : SettlementPublicValues) (p : ProgramWords) (a : Adapter) :
    guestInput v p = adapterInput w a ↔ v = w ∧ p = a.programs := by
  unfold guestInput adapterInput
  rw [serialize_injective.eq_iff]
  simp [rustPublic, l1Public, rustPrograms, adapterWords, SettlementPublicValues.ext_iff,
    StateAnchor.ext_iff, OutboxCheckpoint.ext_iff, ProgramWords.ext_iff, and_assoc]

structure Keys where
  range : Key
  da : Key
  signature : Key
  networkConfig : Bytes

def Approved (k : Keys) (p : ProgramWords) : Prop :=
  words_to_bytes_be k.range = .ok p.rangeVkeyCommitment ∧
  words_to_bytes_be k.da = .ok p.daVkeyCommitment ∧
  words_to_bytes_be k.signature = .ok p.signatureVkeyCommitment ∧
  k.networkConfig = p.configHash

def packedRange (first last : DaPublicValues) : Bytes :=
  .from (rangeBytes first.startHeight last.endHeight
    first.startExecutionTime last.endExecutionTime) (by simp [rangeBytes])

/-- The three key encodings and packed range computation in aggregate's success path.
  Remaining commitments in v and the authenticated batch masks are supplied inputs. -/
def output (first last : DaPublicValues) (k : Keys) (v : SettlementPublicValues)
    (publish : Bytes → List Bytes → Bytes) (masks : List Bytes) : RustM (List Std.U8) := do
  let r ← range_word first last
  let rk ← vkey_commitment k.range
  let dk ← vkey_commitment k.da
  let sk ← vkey_commitment k.signature
  pure (guestInput {v with rangePublicationCommitment := publish r masks}
    ⟨rk, dk, sk, k.networkConfig⟩)

theorem key_encoding (k : Key) (b : Bytes) (h : words_to_bytes_be k = .ok b) :
    vkey_commitment k = .ok b := by
  obtain ⟨x, hx, ex⟩ := Proofs.Ziren.ZkmProver.words_correct k
  obtain ⟨y, hy, ey⟩ := Proofs.ZirenMetis.MetisAggregation.vkey_correct k
  have e : x = y := Std.Array.ext x y (ex.trans ey.symm)
  rw [hy, ← e, ← hx, h]

theorem projected_output (f l : DaPublicValues) (k : Keys) (v : SettlementPublicValues)
    (a : Adapter) (publish : Bytes → List Bytes → Bytes) (masks : List Bytes)
    (keys : Approved k a.programs)
    (publication : v.rangePublicationCommitment = publish (packedRange f l) masks)
    (route : v.proofConfigHash = a.proofConfigHash) :
    adapterGuard v a ∧ output f l k v publish masks = .ok (adapterInput v a) := by
  refine ⟨(guard_iff v a).mpr route, ?_⟩
  obtain ⟨r, hr, er⟩ := Proofs.ZirenMetis.MetisAggregation.range_correct f l
  have eq : r = packedRange f l := Std.Array.ext r _ (by simpa [packedRange] using er)
  obtain ⟨rk, dk, sk, cfg⟩ := keys
  simp only [output, hr, bind_ok, key_encoding _ _ rk, key_encoding _ _ dk,
    key_encoding _ _ sk, cfg, eq, ← publication]
  rfl

theorem bound_fields (key : Bytes) (j : Journal) (r : Request) (h : Bound key j r) :
    r.adapter.aggregationVkey = key ∧ j.values = r.values ∧ j.programs = r.adapter.programs ∧
    j.values.proofConfigHash = r.adapter.proofConfigHash := by
  obtain ⟨kv, gv, bytes⟩ := h
  obtain ⟨v,p⟩ := (same_journal _ _ _ _).mp bytes
  exact ⟨kv, v, p, v ▸ (guard_iff _ _).mp gv⟩

theorem checkpoint (key : Bytes) (height : Std.U64) :
    Lib.Bridge.Preserves (fun j => endpoint j.values) id
      (fun j e => ∃ r, Bound key j r ∧ Stored height r e) := by
  apply Lib.Bridge.compose (mid := fun r : Request => endpoint r.values)
  · exact fun j r h => congrArg endpoint (bound_fields key j r h).2.1
  · exact fun _ _ h => h.2.2.2.symm

theorem retained (key : Bytes) (h : Std.U64) (j : Journal) (r : Request) (e : Endpoint)
    (proof : Bound key j r) (write : Stored h r e) :
    e = endpoint j.values ∧ j.values.post.consensusHeight = h ∧ h.val ≠ 0 ∧
    Continuous j.values.parent.outbox j.values.post.outbox := by
  have same := (bound_fields _ _ _ proof).2.1
  have data := checkpoint key h j e ⟨r, proof, write⟩
  exact ⟨data.symm, same.symm ▸ write.2.1.symm, write.1, same.symm ▸ write.2.2.1⟩

/-- The checkpoint directly authenticates only its own count. A historical root
  must be at a complete epoch boundary and refer to the committed execution state. -/
theorem accepted_root (key : Bytes) (h : Std.U64) (j : Journal) (r : Request) (e : Endpoint)
    (storage : Storage) (recordID : Endpoint → Bytes) (expected : Bytes) (c : Claim) (len : Nat)
    (proof : Bound key j r) (write : Stored h r e)
    (accepted : VerifyAccepted storage recordID h expected e c len) :
    let post := j.values.post
    let cp := post.outbox
    recordID (endpoint j.values) = expected ∧ post.consensusHeight = h ∧ cp.present = true ∧
    cp.identity = c.source ∧ c.count.val ≠ 0 ∧
    ((cp.count = c.count ∧ len = 64 ∧ cp.root = c.root) ∨
     (c.count.val < cp.count.val ∧ c.capacity.val ≠ 0 ∧ c.count.val % c.capacity.val = 0 ∧
       storage post.executionStateRoot c cp.count)) := by
  have same := (retained _ _ _ _ _ proof write).1
  subst e
  obtain ⟨_, height, rid, present, source, _, nz, root⟩ := accepted
  refine ⟨rid, height, present, source, nz, ?_⟩
  split at root
  · rename_i eq
    exact .inl ⟨eq, root⟩
  · rename_i ne
    obtain ⟨state, capacity, _, eq | ⟨lt, multiple⟩⟩ := root
    · exact False.elim (ne eq)
    · exact .inr ⟨lt, capacity, multiple, state⟩

/-- The reverse direction needs an authenticated L1 state. Its root does not
  come from a Metis Accepted record. -/
theorem applied_root (hub : Storage) (o : Origin) (network supplied : Bytes) (c : Claim)
    (applied : VerifyApplied hub o network supplied c) :
    o.ethereumNetwork = network ∧ o.id = supplied ∧ c.capacity.val ≠ 0 ∧ c.count.val ≠ 0 ∧
    ∃ n, hub o.stateRoot c n ∧ (n = c.count ∨
      (c.count.val < n.val ∧ c.count.val % c.capacity.val = 0)) := by
  obtain ⟨domain, origin, n, state, cap, nz, cases⟩ := applied
  exact ⟨domain, origin, cap, nz, n, state, cases⟩

abbrev Verifier := Bytes → List Std.U8 → List Std.U8 → Prop

/-- The application-specific consequence required of the external verifier.
  Issued identifies successful runs of the approved aggregation program. -/
def SoundFor (verify : Verifier) (key : Bytes) (issued : Journal → Prop) : Prop :=
  ∀ data proof, verify key data proof →
    ∃ j, issued j ∧ guestInput j.values j.programs = data

theorem from_verifier (verify : Verifier) (key : Bytes) (issued : Journal → Prop)
    (r : Request) (proof : List Std.U8) (sound : SoundFor verify key issued)
    (approved : r.adapter.aggregationVkey = key) (guards : adapterGuard r.values r.adapter)
    (success : verify r.adapter.aggregationVkey (adapterInput r.values r.adapter) proof) :
    ∃ j, issued j ∧ Bound key j r := by
  rw [approved] at success
  obtain ⟨j, hj, eq⟩ := sound _ _ success
  exact ⟨j, hj, approved, guards, eq⟩

end
end Metis.Bridge
