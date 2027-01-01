import Composition.Metis.Settlement.Model

namespace Metis.ERC20.Settlement
open Examples Lib.Simulation

theorem inventory : schedules.Nodup ∧ ∀ xs, xs ∈ schedules ↔ xs.Perm actions :=
  ⟨nodup_distinctSchedules actions, fun _ => mem_distinctSchedules⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem schedule_count : schedules.length = 60 := by decide +kernel

theorem fixture_sends :
    ((start deposit).ok, (start deposit).state) = (true, [(deposit, .debit)]) ∧
    ((start withdrawal).ok, (start withdrawal).state) = (true, [(withdrawal, .debit)]) := by decide

theorem one_call (k : Key) (h : History) (a : Attempt) :
    (machine k).run h [a] = bridge.run h [(k, prepare k h a)] := rfl

theorem extends_history {s : History} (prior : Observed s) (cmd : Command) :
    Observed (bridge.run s [cmd]).state := by
  obtain ⟨_, past⟩ := prior
  exact ⟨_, past.append (bridge.trace_sound view s [[cmd]])⟩

theorem safe_of_observed (k : Key) {s : History} (h : Observed s) : safe k s = true := by
  have accounted := reconcile h [k] (fun _ => true) k.domain.direction
  have single := once h k
  rw [Lib.Bridge.split_count roles] at single
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (Eq.symm accounted), decide_eq_true single⟩

theorem checked (k : Key) (xs : List Attempt) {s : History} (prior : Observed s) :
    checkPrefixes (safe k) s (replay (machine k) transaction s xs) = true := by
  induction xs generalizing s with
  | nil => simpa [checkPrefixes, replay] using safe_of_observed k prior
  | cons a xs ih =>
    have next := extends_history prior (k, prepare k s a)
    rw [← one_call] at next
    have tail := ih next
    simp only [checkPrefixes, replay, transaction, List.all_cons, Bool.and_eq_true_iff] at tail ⊢
    exact ⟨safe_of_observed k prior, tail⟩

theorem every_prefix (k : Key) (xs : List Attempt) :
    checkPrefixes (safe k) (start k).state (run k xs) = true :=
  checked k xs (extends_history ⟨[], .nil []⟩ (k, .send true))

theorem resumed_prefixes (k : Key) (xs : List Attempt) :
    checkPrefixes (safe k) (start k).state (retry k (run k xs)) = true := by
  unfold retry run
  rw [replay_append]
  exact every_prefix k (xs ++ retries)

theorem opening_iff (k : Key) (h : History) :
    (refundSlot k h).verified = true ↔ .cancel 2 ∈ localLog k h := by
  exact List.contains_iff_mem

/-- One further valid attempt consumes a pending recipient cancellation.
Immediately replaying that same opening cannot pay again. -/
theorem pending_retry {k : Key} (fixture : k = deposit ∨ k = withdrawal) (s : History)
    (pending : (localLog k s).head? = some (.cancel 2)) :
    let first := (machine k).run s [.refund]
    let second := (machine k).run first.state [.refund]
    first.ok = true ∧ first.state = (k, .refund 2) :: s ∧
      second.ok = false ∧ second.state = first.state := by
  have avail : hasCancellation k s = true :=
    (opening_iff k s).mpr (List.mem_of_mem_head? (Option.mem_def.mpr pending))
  have result : (machine k).run s [.refund] = ⟨true, (k, .refund 2) :: s⟩ := by
    rw [Lib.Execution.Model.singleton]
    simp only [machine, prepare, bridge, pending, refundSlot, avail]
    rcases fixture with rfl | rfl <;> rfl
  simp only [result]
  simp [Lib.Execution.Model.singleton, machine, prepare, bridge, localLog, decideEffect, consumable, debitAt]

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem five_actions :
    tally deposit (baseline deposit) = ⟨300, 40, 18, 2, 40⟩ ∧
    tally withdrawal (baseline withdrawal) = ⟨300, 40, 18, 2, 40⟩ := by decide +kernel

theorem seven_actions :
    tally deposit (resumed deposit) = ⟨420, 40, 20, 0, 40⟩ ∧
    tally withdrawal (resumed withdrawal) = ⟨420, 40, 20, 0, 40⟩ := by decide +kernel

end Metis.ERC20.Settlement
