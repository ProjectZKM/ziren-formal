import Projects.ZkmFleet.App.Extraction
import Lib.Lease

namespace Fleet.App

/-- On a known SetApp result, release and promotion use the same cleanup
evidence. The old command's done bit is sampled before the result is saved. -/
theorem release_iff (f : Facts) :
    release f = true ↔ f.sameWorker = true ∧ f.done = false ∧ f.setApp = true ∧
      f.error = false ∧ f.container = true ∧ f.disabled = some true ∧ f.stopClean = true := by
  simp [release, and_assoc]

theorem cleanup_handoff (f : Facts) (owner : f.sameWorker = true)
    (app : f.setApp = true) (container : f.container = true)
    (stop : f.disabled = some true) (openCmd : f.done = false) :
    release f = stopConfirmed { f with done := true } ∧
      release { f with done := true } = false := by
  simp [release, stopConfirmed, owner, app, container, stop, openCmd]

/-- During draining, neither a pending acknowledgement nor a failed update
can advance the two command gates on the recorded-stop path. -/
theorem drain_acks (stop update : Facts) :
    stopConfirmed stop = true ∧ updateConfirmed update = true ↔
    stop.done = true ∧ stop.error = false ∧ stop.stopClean = true ∧
    update.done = true ∧ update.error = false ∧ update.wroteEntry = true := by
  simp [stopConfirmed, updateConfirmed, and_assoc]

/-- This equivalence is limited to the first decision. Recovery may already
have an update command and then bypasses this decision. -/
theorem stop_bypass (f : Facts) (first : f.hasStop = false) (new : f.hasUpdate = false) :
    issueStop f = false ↔ f.intentDisabled = true ∧ f.freshDisabledClean = true := by
  simp [issueStop, down, first, new]

/-- Exact admission guard for a container start carrying a scale ID.
An already matching running entry is an explicit alternative to new room. -/
theorem admission (f : Facts) (container : f.container = true) (scale : f.hasScale = true)
    (start : f.disabled = some false) :
    admitStart f = true ↔
      f.done = false ∧ f.admitted = false ∧ f.setApp = true ∧ f.obsolete = false ∧
      f.aboveReplicas = false ∧ f.placedElsewhere = false ∧
      (f.matchingRunning = true ∨ (f.workerReady = true ∧ f.draining = false ∧
        f.tooOld = false ∧ f.freeFits = true)) ∧ f.quotaError = false := by
  simp [admitStart, room, eligible, container, scale, start, and_assoc]

/-- A newly admitted, still-open start on this worker is counted by the
pending command filter, and cannot be admitted again in the same state. -/
theorem charge_after_admission (f : Facts) (owner : f.sameWorker = true)
    (container : f.container = true) (scale : f.hasScale = true)
    (start : f.disabled = some false) (ok : admitStart f = true) :
    pendingCharge { f with admitted := true } = true ∧
    admitStart { f with admitted := true } = false := by
  obtain ⟨d, _, a, _⟩ := (admission f container scale start).mp ok
  simp [pendingCharge, admitStart, d, a, start, owner]

theorem finish_iff (f : Facts) :
    finish f = true ↔ f.startPending = false ∧ f.startError = false ∧
      f.refused = false ∧ applied f = true := by
  cases h : applied f <;> simp [finish, h]

/-- Match on a single fresh entry so evidence from different replicas cannot
be combined to certify readiness or cleanup. -/
theorem complete_evidence (f : Facts) (ok : finish f = true) :
    f.connected = true ∧ ∃ e ∈ f.entries, e.sameName = true ∧
      e.sameResources = true ∧ e.sameDisabled = true ∧
      (if f.targetDisabled then e.cleaned = true else e.ready = true ∨ e.native = true) := by
  obtain ⟨_, _, _, observed⟩ := (finish_iff f).mp ok
  cases h : f.targetDisabled <;> simpa [applied, h, and_assoc] using observed

/-- A namespace and its serialized deployment reservation key. -/
abbrev Account := String × String

/-- Effect of a successfully persisted SetApp result on held quota.
The key in an event is the account addressed by this command. -/
def settle (before : Account → Bool) (e : Account × Facts) (after : Account → Bool) : Prop :=
  ∀ k, after k = if e.1 = k ∧ release e.2 = true then false else before k

/-- During a sequence of SetApp results, a held account can disappear
only with a matching worker and a confirmed, error-free stop. -/
theorem release_trace {before after : Account → Bool} {events : List (Account × Facts)}
    (run : Lib.StateMachine.Run settle before events after) (k : Account)
    (held : before k = true) (freed : after k = false) :
    ∃ e ∈ events, e.1 = k ∧ e.2.sameWorker = true ∧ e.2.done = false ∧
      e.2.setApp = true ∧ e.2.error = false ∧ e.2.container = true ∧
      e.2.disabled = some true ∧ e.2.stopClean = true := by
  have step : ∀ a e b key, settle a e b → a key = true → b key ≠ true →
      e.1 = key ∧ release e.2 = true := by
    intro a e b key change prior lost
    apply Classical.byContradiction
    intro h
    exact lost (by rw [change, ite_eq_right h, prior])
  obtain ⟨e, mem, atKey, released⟩ := Lib.Lease.release_witness
    (fun s key => s key = true) (fun e key => e.1 = key ∧ release e.2 = true)
    step run k held (by simp [freed])
  exact ⟨e, mem, atKey, (release_iff e.2).mp released⟩

end Fleet.App
