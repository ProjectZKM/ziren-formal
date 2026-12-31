import Std
import Projects.ZkmFleet.Leases.Extraction

/-! Lease replay and the release of two independent reservations for a
single admitted batch job. A requeue under a new lease starts a new trace. -/
namespace Fleet.Leases

structure Assignment where
  worker : String
  job : String
  lease : String

def Assignment.read (a : Assignment) : Selector → String
  | .worker => a.worker
  | .job => a.job
  | .lease => a.lease

/-- Replay addresses the same node and transports the saved job and lease. -/
theorem replay_identity (a : Assignment) (f : Facts) :
    (retryQueued f = true ↔ f.assigned ∧ f.queued ∧ ¬f.stopping) ∧
    payload.map a.read = [a.worker, a.job, a.lease] := by
  simp [retryQueued, and_assoc, payload, Assignment.read]

theorem reuse_launch (f : Facts) (h : f.launch) :
    reuse f = true ↔ f.commandWorkerMatches ∧ f.operationMatches ∧ f.parametersMatch := by
  simp [reuse, h, and_assoc]

/-- Same-lease entry, with a local record and no stop marker. -/
theorem replay_eligible (terminal running started gone : Bool) :
    onReplay terminal running started gone = .eligible ↔
      ¬terminal ∧ ¬running ∧ ¬started ∧ gone := by
  cases terminal <;> cases running <;> cases started <;> cases gone <;> simp [onReplay]

theorem running_replay (terminal started gone : Bool) :
    onReplay terminal true started gone = .acknowledge ∧ startsRunner true = false := by
  cases terminal <;> exact ⟨rfl, rfl⟩

theorem cleanup_iff (running gone : Bool) :
    onCleanup running gone = true ↔ ¬running ∧ gone := by
  cases running <;> cases gone <;> decide

/-- Conditions for requesting durable quota release. The terminal and preempted
flags refer to the reconciled record at this point of the controller. -/
theorem report_release (f : Facts) :
    releaseReport f = true ↔
      f.safeId ∧ f.objectStatus ∧ ¬f.purged ∧ f.workerMatches ∧ f.leaseMatches ∧
      f.accepted ∧ (f.terminal ∨ f.preempted) ∧ f.cleaned ∧ f.held := by
  simp [releaseReport, and_assoc]

theorem launch_release (f : Facts) :
    releaseLaunch f = true ↔
      f.commandWorkerMatches ∧ ¬f.commandDone ∧ f.launch ∧ f.failed ∧
      f.leaseMatches ∧ f.workerMatches ∧ f.cleaned ∧ f.held := by
  simp [releaseLaunch, and_assoc]

theorem stop_release (f : Facts) :
    releaseStop f = true ↔
      f.commandWorkerMatches ∧ ¬f.commandDone ∧ f.stopCommand ∧ ¬f.failed ∧
      f.cleaned ∧ f.leaseMatches ∧ f.workerMatches ∧ f.stopping ∧ f.held := by
  simp [releaseStop, and_assoc]

theorem quota_fenced (f : Facts)
    (h : releaseReport f ∨ releaseLaunch f ∨ releaseStop f) :
    f.held ∧ f.workerMatches ∧ f.leaseMatches ∧ f.cleaned := by
  rw [report_release, launch_release, stop_release] at h
  grind

inductive Resource where
  | quota | device

/-- Each event concerns the same lease. A command result names an existing
job. Committed indicates successful durable release. -/
inductive Event where
  | relay (action : Relay)
  | replay (decision : Replay)
  | cleanup (running gone : Bool)
  | report (facts : Facts) (committed : Bool)
  | result (facts : Facts) (committed : Bool)

/-- Interpret the extracted guards as release events, independently for each
resource. Admission, new claims and retries of a job attempt are out of scope. -/
def releases : Resource → Event → Bool
  | .device, .cleanup running gone => onCleanup running gone
  | .quota, .report f committed => releaseReport f && committed
  | .quota, .result f committed => (releaseLaunch f || releaseStop f) && committed
  | _, _ => false

def heldAfter (r : Resource) (initial : Bool) (es : List Event) : Bool :=
  es.foldl (fun held e => held && !releases r e) initial

theorem disconnect_retains (r : Resource) (held : Bool) :
    heldAfter r held (unavailable.map Event.relay) = held ∧
    heldAfter r held (rejected.map Event.relay) = held := by
  cases r <;> cases held <;> exact ⟨rfl, rfl⟩

/-- A necessary confirmation for each release, independent of the remaining
job status and command eligibility checks. -/
def Confirmed : Resource → Event → Prop
  | .device, .cleanup running gone => ¬running ∧ gone
  | .quota, .report f committed | .quota, .result f committed =>
      f.held ∧ f.workerMatches ∧ f.leaseMatches ∧ f.cleaned ∧ committed
  | _, _ => False

theorem release_confirmed (r : Resource) (e : Event) (h : releases r e) : Confirmed r e := by
  cases r <;> cases e <;> simp [releases, Confirmed, cleanup_iff] at h ⊢
  · obtain ⟨hr, hc⟩ := h
    have := quota_fenced _ (Or.inl hr)
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, hc⟩
  · obtain ⟨hr, hc⟩ := h
    have := quota_fenced _ (Or.inr hr)
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, hc⟩
  · exact h

theorem retain_unconfirmed (r : Resource) (es : List Event) (held : Bool)
    (h : ∀ e ∈ es, ¬Confirmed r e) : heldAfter r held es = held := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp h
    have noRelease : releases r e = false :=
      Bool.eq_false_iff.mpr fun hr => head (release_confirmed r e hr)
    simpa [heldAfter, noRelease] using ih tail

theorem separate_releases (f : Facts) (h : releaseReport f) :
    heldAfter .device true [.cleanup false true] = false ∧
    heldAfter .quota true [.cleanup false true] = true ∧
    heldAfter .quota true [.cleanup false true, .report f false] = true ∧
    heldAfter .quota true [.cleanup false true, .report f true] = false := by
  simp [heldAfter, releases, onCleanup, h]

end Fleet.Leases
