import Composition.Ziren.Execution.Root

namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall
open ZirenDet.Step (Represents)
open Lib.Memory

/-- A single fragment in the machine relation used by execution_root.
Recover the whole terminal state, including registers and memory, from
the boundary interpretation. -/
theorem checked_fragment {p : Isa.Program} {xs : List (Access F (List F) ℕ)}
    {init : List (Cell F (List F) ℕ)} {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W}
    {shards : List Shard} (history : Supplies xs init)
    (net : Network T regs shards) (env : Environment)
    (effects : ∀ c ∈ (gather shards).calls, ∀ a, Responds (gather shards) regs c a → env.permits c a)
    (pv : ℕ → F) (rows : List MachineRow) (inv : Isa.State → List F → Prop)
    (balance : Ziren.Lookup.Balanced (initial pv :: rows.map send) (final pv :: rows.map receive))
    (grows : ∀ r ∈ rows, timestamp (receive r) < timestamp (send r))
    (inputs : ∀ r ∈ rows, ∀ s, Represents inv s (receive r) → Inputs p T xs init (gather shards) s r)
    (preserve : ∀ r ∈ rows, ∀ s t, Represents inv s (receive r) →
      Legal p env (gather shards) regs s r t → inv t (send r))
    {start stop : Isa.State} (boot : Represents inv start (initial pv))
    (extract : ∀ t, Represents inv t (final pv) → t = stop) :
    (Composition.Ziren.Execution.machine (Legal p env (gather shards) regs)).run start stop :=
  Composition.Ziren.Execution.fragment
    (mixed_shard history net env effects pv rows inv balance grows inputs preserve) boot extract

#print axioms ZirenDet.Receivers.checked_fragment
#print axioms Composition.Ziren.Execution.fragment
#print axioms Composition.Ziren.Execution.published_fields
#print axioms Composition.Ziren.Execution.execution_root
end ZirenDet.Receivers
