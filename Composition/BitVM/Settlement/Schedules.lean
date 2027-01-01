import Composition.BitVM.Settlement.Proofs
import Composition.BitVM.Execution.Generate
import Lib.Simulation

/-! Each frame is one transaction, including rejected attempts. -/
namespace Composition.BitVM.Settlement
open Execution Execution.Generate Execution.Fixture Stake.Lifecycle.Example Lib.Simulation

inductive Attempt where
  | init | cancel | proceed
  deriving DecidableEq

def Attempt.action : Attempt → Generate.Action
  | .init => .init
  | .cancel => .cancel
  | .proceed => .proceed

def opening : List Generate.Action := [.request, .answer, .pegin, .graph]

def attempts : List Attempt := [.init, .init, .cancel, .proceed, .proceed]

def schedules : List (List Attempt) := distinctSchedules attempts

theorem complete (xs : List Attempt) : xs ∈ schedules ↔ xs.Perm attempts :=
  mem_distinctSchedules

theorem unique : schedules.Nodup := nodup_distinctSchedules attempts

def oneGraph (s : Execution.State Bank) : Counts := counts s.gateway 0

def ordinary (a : Generate.Action) : Prop :=
  ∃ e input, gatewayView.calls a = [.gateway e input]

/-- The scheduled entries are ordinary Gateway calls. No conditional finish
    command or witness for an external Bitcoin transition is needed here. -/
theorem reachable {s : Execution.State Bank} {xs : List Generate.Action}
    (startOK : Machine.Reachable world s.gateway) (calls : ∀ a ∈ xs, ordinary a) :
    Machine.Reachable world (replay (executor env) gatewayView s xs).final.gateway := by
  induction xs generalizing s with
  | nil => exact startOK
  | cons a xs ih =>
    rw [replay]
    apply ih _ (fun b h => calls b (List.mem_cons_of_mem _ h))
    obtain ⟨e, args, one⟩ := calls a (by simp)
    rw [one, Lib.Execution.Model.singleton]
    cases ok : (executor env).commit s (.gateway e args) with
    | none => exact startOK
    | some t => exact .step startOK (.entry e args ((gateway_iff env s e args t).mp ok).1)

/-- All transaction boundaries after the opening, for any length and order
    of the three attempts, including repetitions. -/
theorem safe_prefixes (xs : List Attempt) :
    let s := (replay (executor env) gatewayView start opening).final
    checkPrefixes (fun t => (oneGraph t).safe) s
      (replay (executor env) gatewayView s (xs.map Attempt.action)) = true := by
  have opened : Machine.Reachable world (replay (executor env) gatewayView start opening).final.gateway := by
    apply reachable (s := start) .start
    intro a h
    simp [opening] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  apply (prefixes_iff _ _ _ _ _).mpr
  intro ys hp
  apply safe (reachable opened ?_)
  intro a h
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp (hp.subset h)
  cases b <;> exact ⟨_, _, rfl⟩

def emit : IO Unit := do
  let prior := replay (executor env) gatewayView start opening
  unless prior.frames.all (·.ok) && checkPrefixes (fun s => (oneGraph s).safe) start prior do
    throw (IO.userError "invalid settlement prefix")
  IO.println (toString (prior.frames.map (·.output)))
  for schedule in schedules do
    let r := replay (executor env) gatewayView prior.final (schedule.map Attempt.action)
    unless checkPrefixes (fun s => (oneGraph s).safe) prior.final r do
      throw (IO.userError "unsafe graph counters")
    let mut previous := oneGraph prior.final
    let mut rows := #[]
    for f in r.frames do
      let c := oneGraph f.state
      unless f.ok || c = previous do throw (IO.userError "reverted counts changed")
      rows := rows.push (f.output ++ [c.escrow, c.refund, c.burn])
      previous := c
    IO.println (toString rows.toList)

end Composition.BitVM.Settlement
