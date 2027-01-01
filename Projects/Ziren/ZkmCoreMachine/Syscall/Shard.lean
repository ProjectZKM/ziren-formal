import Lib.Chain
import Projects.Ziren.ZkmCoreMachine.Syscall.Calls

/-! The State bus of one shard. `eval_public_values` sends the tuple `initial pv` and receives
the tuple `final pv`, and every instruction row receives one State tuple and sends one. The
theorems are stated for any kind of row, given by the tuple it receives and the tuple it sends,
so that the step theorem of each instruction chip can be supplied as a premise. -/

namespace ZirenDet.Syscall
open ZirenDet ZirenDet.Step

variable {ρ σ : Type}

/-- The timestamp of a State tuple. -/
def timestamp (m : List F) : ℕ := (m.getD 1 0).val

/-- The program counters in the public values. A state is at the tuple that the shard sends
exactly when `start_pc` and `start_next_pc` are its program counters, and at the tuple that the
shard receives exactly when `next_pc` and `next_next_pc` are. -/
theorem shard_boundary (pv : ℕ → F) (s : Isa.State) :
    (At s (initial pv) ↔
      (pv startPc).val = s.pc.toNat ∧ (pv startNextPc).val = s.nextPc.toNat) ∧
    (At s (final pv) ↔
      (pv nextPc).val = s.pc.toNat ∧ (pv nextNextPc).val = s.nextPc.toNat) := by
  constructor
  · constructor
    · rintro ⟨sh, t, pc, next, eq, hpc, hnext⟩
      unfold initial at eq
      simp only [List.cons.injEq, and_true] at eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
      exact ⟨hpc, hnext⟩
    · exact fun ⟨a, b⟩ => ⟨_, _, _, _, rfl, a, b⟩
  · constructor
    · rintro ⟨sh, t, pc, next, eq, hpc, hnext⟩
      unfold final at eq
      simp only [List.cons.injEq, and_true] at eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
      exact ⟨hpc, hnext⟩
    · exact fun ⟨a, b⟩ => ⟨_, _, _, _, rfl, a, b⟩

/-- A shard is a run. Let the State bus balance between the public values and the rows, let
the timestamp grow on every row, and let every row perform a step between states that its two
tuples represent. Then the rows have an order in which each receives what the previous one
sent, and in that order they are a run from any state represented by `initial pv` to a state
represented by `final pv`, one step for each row. -/
theorem shard_run (pv : ℕ → F) (receive send : ρ → List F) (rows : List ρ)
    (represents : σ → List F → Prop) (step : σ → ρ → σ → Prop)
    (balanced : Ziren.Lookup.Balanced (initial pv :: rows.map send)
      (final pv :: rows.map receive))
    (grows : ∀ row ∈ rows, timestamp (receive row) < timestamp (send row))
    (steps : ∀ row ∈ rows, ∀ s, represents s (receive row) →
      ∃ t, step s row t ∧ represents t (send row)) :
    ∃ order, order.Perm rows ∧ Lib.Chain.Linked receive send (initial pv) order (final pv) ∧
      ∀ s, represents s (initial pv) →
        ∃ t, Lib.StateMachine.Run step s order t ∧ represents t (final pv) :=
  Lib.Chain.run timestamp receive send represents step rows (initial pv) (final pv)
    (Ziren.Lookup.exact_budget balanced) grows steps

/-- The shard and the timestamps of the rows. When every row also sends the shard that it
receives, every row receives the execution shard of the public values at a timestamp that is
not before the initial timestamp, and the last timestamp is not before the initial one. -/
theorem shard_rows (pv : ℕ → F) (receive send : ρ → List F) (rows : List ρ)
    (balanced : Ziren.Lookup.Balanced (initial pv :: rows.map send)
      (final pv :: rows.map receive))
    (grows : ∀ row ∈ rows, timestamp (receive row) < timestamp (send row))
    (shard : ∀ row ∈ rows, (send row).head? = (receive row).head?) :
    (pv initialTimestamp).val ≤ (pv lastTimestamp).val ∧
      ∀ row ∈ rows, (receive row).head? = some (pv executionShard) ∧
        (pv initialTimestamp).val ≤ timestamp (receive row) := by
  obtain ⟨order, perm, linked⟩ := Lib.Chain.ordered timestamp receive send rows (initial pv)
    (final pv) (Ziren.Lookup.exact_budget balanced) grows
  have inv := linked.invariant
    (holds := fun m => m.head? = some (pv executionShard) ∧
      (pv initialTimestamp).val ≤ timestamp m)
    (fun row hr hyp => ⟨(shard row (perm.subset hr)).trans hyp.1,
      le_trans hyp.2 (le_of_lt (grows row (perm.subset hr)))⟩) ⟨rfl, le_refl _⟩
  exact ⟨inv.1.2, fun row hr => inv.2 row (perm.symm.subset hr)⟩

/-- A SyscallInstrs row sends the shard that it receives, and its timestamp grows. -/
theorem syscall_passes {T : List (List F)} {s : Isa.State} {w : Row} (h : Premises T s w) :
    (stateSend w).head? = (stateReceive w).head? ∧
      timestamp (stateReceive w) < timestamp (stateSend w) := by
  obtain ⟨t, lt, sh, pc, next, pc', next', er, es⟩ := syscall_clock h
  have code := (s.reg 2).isLt
  have cyc : cycles (s.reg 2) < 256 := by
    unfold cycles
    omega
  rw [er, es]
  refine ⟨rfl, ?_⟩
  show ((t : ℕ) : F).val < ((t + 5 + cycles (s.reg 2) : ℕ) : F).val
  rw [ZMod.val_natCast_of_lt (show t < 2130706433 by omega),
    ZMod.val_natCast_of_lt (show t + 5 + cycles (s.reg 2) < 2130706433 by omega)]
  omega

end ZirenDet.Syscall
