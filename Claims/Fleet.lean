import Projects.ZkmFleet.Traces

open Fleet.GPU Fleet.Leases Lib.StateMachine

namespace Formal

theorem fleet_allocation (s : Snapshot) (holder : String) (n : Need) (replace : Bool)
    (r : Claim) (cap : s.capacity.Nodup) (wrote : claim s holder n replace = .write r) :
    Allocation s holder n r := allocated s holder n replace r cap wrote

theorem fleet_exclusive {s t : Snapshot} {qs : List Request}
    (valid : Valid s) (trace : Run (Lib.Transaction.Atomic update) s qs t) :
    Valid t ∧ ∀ a ∈ t.claims, ∀ b ∈ t.claims,
      ∀ g ∈ a.gpus, g ∈ b.gpus → a.holder = b.holder := trace_exclusive valid trace

theorem fleet_confirmation (r : Resource) (events : List Event)
    (released : heldAfter r true events = false) : ∃ e ∈ events, Confirmed r e :=
  release_evidence r events released

end Formal
