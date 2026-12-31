import Lib.Resource
import Lib.Lease
import Lib.Transaction
import Projects.ZkmFleet.GPU.Invariant
import Projects.ZkmFleet.Leases.Proofs

/-! Trace properties for two independent projections. -/

namespace Fleet.GPU
open Lib.StateMachine

/-- A serialized request carries the observation used at the admission point. -/
structure Request where
  holder : String
  need : Need
  replace : Bool
  busy : List String
  short : Bool

/-- The observable change of the claim files, assuming successful persistence.
Replay, refusal and a shortage leave these files unchanged. -/
def update (s : Snapshot) (q : Request) : Option Snapshot :=
  match claim {s with busy := q.busy, scalarShort := q.short} q.holder q.need q.replace with
  | .write r => some (install s r)
  | _ => none

theorem update_valid (s : Snapshot) (q : Request) (t : Snapshot)
    (valid : Valid s) (committed : update s q = some t) : Valid t := by
  unfold update at committed
  split at committed <;> try contradiction
  next r h =>
    cases committed
    have hv := preserved {s with busy := q.busy, scalarShort := q.short}
      q.holder q.need q.replace r ⟨valid.devices, valid.accounts, valid.localRows⟩ h
    exact ⟨hv.devices, hv.accounts, hv.localRows⟩

/-- Exclusive ownership after any number of serialized ledger requests,
including replacements, replays and refusals with changing observations. -/
theorem trace_exclusive {s t : Snapshot} {qs : List Request}
    (valid : Valid s) (trace : Run (Lib.Transaction.Atomic update) s qs t) :
    Valid t ∧ ∀ a ∈ t.claims, ∀ b ∈ t.claims,
      ∀ g ∈ a.gpus, g ∈ b.gpus → a.holder = b.holder := by
  have final := Lib.Transaction.serial update update_valid valid trace
  refine ⟨final, ?_⟩
  intro a ha b hb g ga gb
  exact Lib.Resource.unique_owner Claim.holder Claim.gpus final.accounts
    (fun _ _ h => h.2) ha hb ga gb

end Fleet.GPU

namespace Fleet.Leases
open Lib.StateMachine

/-- Track one reservation from admission until release. The resource selects
the node file or the scheduler account. -/
def Transition (r : Resource) (before : Bool) (e : Event) (after : Bool) :=
  after = (before && !releases r e)

theorem run_of_fold (r : Resource) (events : List Event) (held : Bool) :
    Run (Transition r) held events (heldAfter r held events) := by
  induction events generalizing held with
  | nil => exact .nil _
  | cons e es ih => exact .cons (show Transition r held e (held && !releases r e) from rfl) (ih _)

theorem release_evidence (r : Resource) (events : List Event)
    (released : heldAfter r true events = false) : ∃ e ∈ events, Confirmed r e := by
  apply Lib.Lease.release_witness (fun (b : Bool) (_ : Unit) => b = true)
    (fun e _ => Confirmed r e) _ (run_of_fold r events true) () rfl
  · simp [released]
  · intro a e b _ move start finish
    apply release_confirmed
    simp [Transition, start] at move
    simp [move] at finish
    exact finish

end Fleet.Leases
