import Projects.ZkmFleet.Quota.Lifecycle
import Projects.ZkmFleet.Policy.Proof
import Projects.ZkmFleet.Policy.Replay
import Projects.ZkmFleet.Leases.Proofs

namespace Formal
open Fleet.Quota

theorem fleet_launch (n : Namespace) (rows : List Allocation) (a : Allocation)
    (stored available : Bool) (r : Job) (fresh : Fresh rows a)
    (launch : (place r available (reserveJob n rows a stored)).launch = true) :
    Budgeted n rows a ∧ stored = true ∧
    (place r available (reserveJob n rows a stored)).job = ⟨"queued", true, true⟩ :=
  launch_budgeted n rows a stored available r fresh launch

/-- Relate the lease guards to reconciliation on the same effective record. -/
theorem fleet_report (f : Fleet.Leases.Facts) (r : Job)
    (held : f.held = r.quota_held)
    (ended : (f.terminal ∨ f.preempted) ↔ Ended r.state) :
    Fleet.Leases.releaseReport f = true ↔
      f.safeId ∧ f.objectStatus ∧ ¬f.purged ∧ f.workerMatches ∧ f.leaseMatches ∧
      f.accepted ∧ reconcile r f.cleaned = .release := by
  rw [Fleet.Leases.report_release, release_iff, held, ended]
  grind

open Fleet.Policy in
theorem fleet_preemption (r : Request) (ip : String) (selected : List String)
    (sorted : List Candidate)
    (perm : sorted.Perm (pool r.candidates ip r.space r.priority r.now selected))
    (count : Nat) (id : String) (h : id ∈ (sorted.take count).map Candidate.id) :
    id ∉ selected ∧ ∃ c ∈ r.candidates, c.id = id ∧ c.node_ip = ip ∧
      EligibleAt c r.space r.priority r.now :=
  picked_safe r ip selected sorted perm count id h

open Fleet.Policy in
theorem fleet_retry (a : Attempt) (s : State) (r o r' o' : Int) :
    outcome a s r o = .retrying r' o' ↔
    a.ok = false ∧ s = .other ∧
    (if a.cause = some .oom ∧ o > 0 then r = r' ∧ o - 1 = o'
     else r > 0 ∧ r - 1 = r' ∧ o = o') :=
  retry_iff a s r o r' o'

end Formal
