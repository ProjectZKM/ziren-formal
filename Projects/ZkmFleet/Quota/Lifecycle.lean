import Projects.ZkmFleet.Quota.Policy

/-! Fresh batch placement versus restoration of an existing reservation. -/
namespace Fleet.Quota

def Fresh (rows : List Allocation) (a : Allocation) :=
  ∀ old ∈ rows, old.id ≠ a.id

private theorem absent {rows : List Allocation} {a : Allocation} (h : Fresh rows a) :
    rows.find? (fun row => row.id == a.id) = none := by
  simpa [List.find?_eq_none, Fresh] using h

/-- A changed or new allocation checked in ordinary mode always passes both levels. -/
theorem write_budgeted (n : Namespace) (rows : List Allocation) (a : Allocation)
    (wrote : allocate n rows a false = .write) : Budgeted n rows a := by
  apply (limits_iff n rows a).mp
  unfold allocate at wrote
  dsimp only at wrote
  split at wrote
  · split at wrote
    · contradiction
    · split at wrote
      · contradiction
      · exact wrote
  · exact wrote

/-- A restore of a missing record bypasses the ordinary admission test. -/
theorem restore_missing (n : Namespace) (rows : List Allocation) (a : Allocation)
    (fresh : Fresh rows a) :
    allocate n rows a true = .write := by
  simp [allocate, absent fresh]

theorem unchanged (n : Namespace) (rows : List Allocation) (a : Allocation)
    (stored restore : Bool)
    (same : (rows.find? (fun row => row.id == a.id) == some a) = true) :
    reserveJob n rows a stored restore = true := by
  simp only [reserveJob, same, ite_true]

private theorem checked (n : Namespace) (rows : List Allocation) (a : Allocation) :
    (checkLimits n rows a).ok = true ↔ checkLimits n rows a = .write := by
  unfold checkLimits
  dsimp only
  split
  · simp [Admission.ok]
  · split <;> simp [Admission.ok]

/-- For a fresh key, success requires both the checked budget and durable storage. -/
theorem reservation (n : Namespace) (rows : List Allocation) (a : Allocation) (stored : Bool)
    (fresh : Fresh rows a) :
    reserveJob n rows a stored false = true ↔ Budgeted n rows a ∧ stored = true := by
  simp [reserveJob, allocate, absent fresh, checked, limits_iff]

theorem launch_iff (r : Job) (available : Bool) (reserve : Bool → Bool) :
    (place r available reserve).launch = true ↔ available = true ∧ reserve false = true := by
  cases available <;> cases h : reserve false <;> simp [place, h] <;> split <;> simp

theorem reservation_failed (r : Job) (reserve : Bool → Bool) (failed : reserve false = false) :
    place r true reserve = ⟨⟨"waiting_quota", false, false⟩, false⟩ := by
  simp [place, failed]

/-- At the selected-worker cut, the fresh launch branch requires ordinary quota
admission and leaves a queued job with both a worker and a held reservation. -/
theorem launch_budgeted (n : Namespace) (rows : List Allocation) (a : Allocation)
    (stored available : Bool) (r : Job) (fresh : Fresh rows a)
    (launch : (place r available (reserveJob n rows a stored)).launch = true) :
    Budgeted n rows a ∧ stored = true ∧
    (place r available (reserveJob n rows a stored)).job = ⟨"queued", true, true⟩ := by
  obtain ⟨openGate, held⟩ := (launch_iff _ _ _).mp launch
  obtain ⟨within, persisted⟩ := (reservation n rows a stored fresh).mp held
  exact ⟨within, persisted, by simp [place, openGate, held]⟩

def Ended (state : String) : Prop :=
  state = "succeeded" ∨ state = "failed" ∨ state = "cancelled" ∨
    state = "lost" ∨ state = "preempted"

private theorem ended (r : Job) :
    (terminal r.state || r.state == "preempted") = true ↔ Ended r.state := by
  simp [terminal, Ended, or_assoc]

/-- The quota branch of an accepted heartbeat acts on the effective job state. -/
theorem release_iff (r : Job) (cleaned : Bool) :
    reconcile r cleaned = .release ↔
      r.quota_held = true ∧ cleaned = true ∧ Ended r.state := by
  rw [← ended]
  unfold reconcile
  cases r.quota_held <;> cases cleaned <;> cases terminal r.state <;>
    cases r.state == "preempted" <;> simp <;> split <;> simp

theorem restore_iff (r : Job) (cleaned : Bool) :
    reconcile r cleaned = .reserve true ↔
      r.quota_held = false ∧ ¬ (cleaned = true ∧ Ended r.state) := by
  rw [← ended]
  unfold reconcile
  by_cases h : r.state = "preempted" <;> cases r.quota_held <;> cases cleaned <;>
    cases terminal r.state <;> simp [h]

theorem no_admission_on_report (r : Job) (cleaned : Bool) :
    reconcile r cleaned ≠ .reserve false := by
  unfold reconcile
  split <;> split <;> simp

end Fleet.Quota
