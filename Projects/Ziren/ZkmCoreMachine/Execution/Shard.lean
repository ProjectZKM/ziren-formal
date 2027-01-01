import Projects.Ziren.ZkmCoreMachine.Syscall.Shard

namespace ZirenDet.Step
open ZirenDet Lib.Memory
open ZirenDet.Syscall (shard_run timestamp initial final)

/-- The State port carries two PCs. The interpretation of the rest of a
state at this exact bus boundary must also hold. -/
def Represents (inv : Isa.State → List F → Prop) (s : Isa.State) (port : List F) : Prop :=
  At s port ∧ inv s port

def InstructionStep (p : Isa.Program) (s : Isa.State) (r : InstructionRow)
    (t : Isa.State) : Prop :=
  s.trapped = false ∧ At s r.receive ∧ Isa.step p s = some t ∧ At t r.send

/-- No existential successor or row-level execution premise. The invariant
preservation premise is a safety obligation for writes, conditional on a
step. It is not an existence proof. -/
theorem instruction_shard {p : Isa.Program} {T : List (List F)}
    {xs : List (Access F (List F) ℕ)} {init : List (Cell F (List F) ℕ)}
    (history : Supplies xs init) (pv : ℕ → F) (rows : List InstructionRow)
    (inv : Isa.State → List F → Prop)
    (balance : Ziren.Lookup.Balanced (initial pv :: rows.map InstructionRow.send)
      (final pv :: rows.map InstructionRow.receive))
    (grows : ∀ r ∈ rows, timestamp r.receive < timestamp r.send)
    (inputs : ∀ r ∈ rows, ∀ s, Represents inv s r.receive →
      Ready p T s ∧ RowInputs T xs init s r)
    (preserve : ∀ r ∈ rows, ∀ s t, Represents inv s r.receive →
      InstructionStep p s r t → inv t r.send) :
    ∃ order, order.Perm rows ∧
      Lib.Chain.Linked InstructionRow.receive InstructionRow.send (initial pv) order (final pv) ∧
      ∀ s, Represents inv s (initial pv) →
        ∃ t, Lib.StateMachine.Run (InstructionStep p) s order t ∧ Represents inv t (final pv) := by
  apply shard_run pv _ _ rows (Represents inv) _ balance grows
  intro r hr s rep
  obtain ⟨pre, checks⟩ := inputs r hr s rep
  obtain ⟨t, step, state⟩ := row_successor pre history checks rep.1
  have legal : InstructionStep p s r t := ⟨pre.live, rep.1, step, state⟩
  exact ⟨t, legal, state, preserve r hr s t rep legal⟩

/-- The run is an iteration of the interpreter on the *whole* state. -/
def execute (p : Isa.Program) : ℕ → Isa.State → Option Isa.State
  | 0, s => some s
  | n+1, s => if s.trapped then none else (Isa.step p s).bind (execute p n)

theorem run_executes {p : Isa.Program} {s t : Isa.State} {order : List InstructionRow}
    (run : Lib.StateMachine.Run (InstructionStep p) s order t) :
    execute p order.length s = some t := by
  induction run with
  | nil => rfl
  | cons h _ ih => simp [execute, h.1, h.2.2.1, ih]

#print axioms ZirenDet.Step.instruction_shard
#print axioms ZirenDet.Step.run_executes
end ZirenDet.Step
