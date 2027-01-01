import Projects.Ziren.ZkmCoreMachine.Receivers.Extraction
import Projects.Ziren.ZkmCoreMachine.Receivers.Model
import Projects.Ziren.ZkmCoreMachine.Syscall.Calls

/-! The rows of the SyscallCore and SyscallPrecompile chips. Each passes one call between the
buses of its shard and the buses between the shards. -/

namespace ZirenDet.Receivers
open ZirenDet
open ZirenDet.Syscall (halves)
open ZirenDet.Bridge.Alu (Encodes num)

/-- Two range-checked halves are the halves of one word. -/
theorem halves_of {lo hi : F} (hl : lo.val ≤ 65535) (hh : hi.val ≤ 65535) :
    ∃ x : Isa.W, [lo, hi] = halves x ∧ lo + hi * 65536 = ((x.toNat : ℕ) : F) := by
  refine ⟨BitVec.ofNat 32 (lo.val + 65536 * hi.val), ?_⟩
  have e : (BitVec.ofNat 32 (lo.val + 65536 * hi.val)).toNat = lo.val + 65536 * hi.val := by
    rw [BitVec.toNat_ofNat]
    omega
  have l : (lo.val + 65536 * hi.val) % 65536 = lo.val := by omega
  have h : (lo.val + 65536 * hi.val) / 65536 = hi.val := by omega
  constructor
  · rw [halves, e, l, h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · rw [e]
    push_cast [ZMod.natCast_zmod_val]
    ring

/-- The halves determine the word. -/
theorem halves_inj {x y : Isa.W} (h : halves x = halves y) : x = y := by
  simp only [halves, List.cons.injEq, and_true] at h
  have hx := x.isLt
  have hy := y.isLt
  have lo := Step.natCast_inj (by omega) (by omega) h.1
  have hi := Step.natCast_inj (by omega) (by omega) h.2
  apply BitVec.eq_of_toNat_eq
  omega

/-- A SyscallCore row. It receives one call and sends the same call to the other shards, with the
same halves of both arguments. It sends a result of two halves with the identifier of the call.
For a Linux call it receives that result, with the arguments, from the instruction. For any other
call it receives no result and the two halves that it sends are zero. -/
theorem core_row {w : CoreRow} (h : Chips.SyscallCore.SyscallCore.constraints w) :
    ∃ sh clk id : F, ∃ a0 a1 : Isa.W, ∃ linux : Bool, ∃ r0 r1 : F,
      coreCall w = (1, [sh, clk, id] ++ halves a0 ++ halves a1 ++ [if linux then 1 else 0]) ∧
      coreForward w = (1, [sh, clk, id] ++ halves a0 ++ halves a1) ∧
      coreResult w = (if linux then 1 else 0, [sh, clk, r0, r1] ++ halves a0 ++ halves a1) ∧
      coreReturn w = (1, [sh, clk, id, r0, r1]) ∧
      (linux = false → r0 = 0 ∧ r1 = 0) := by
  unfold Chips.SyscallCore.SyscallCore.constraints Chips.SyscallCore.SyscallCore.constraints_0 at h
  obtain ⟨flag, z0, z1, l0, h0, l1, h1, -⟩ := h
  obtain ⟨a0, e0, -⟩ := halves_of l0 h0
  obtain ⟨a1, e1, -⟩ := halves_of l1 h1
  refine ⟨w.v0, w.v1, w.v2, a0, a1, decide (w.v9 = 1), w.v7, w.v8, ?_⟩
  rw [← e0, ← e1]
  rcases Bridge.Alu.bit flag with f | f
  · rw [f] at z0 z1
    have n : decide (w.v9 = 1) = false := decide_eq_false (by rw [f]; decide)
    rw [n]
    refine ⟨?_, rfl, ?_, rfl, fun _ => ⟨?_, ?_⟩⟩
    · rw [coreCall, f]
      rfl
    · rw [coreResult, f]
      rfl
    · linear_combination -z0
    · linear_combination -z1
  · have n : decide (w.v9 = 1) = true := decide_eq_true f
    rw [n]
    refine ⟨?_, rfl, ?_, rfl, fun e => absurd e (by decide)⟩
    · rw [coreCall, f]
      rfl
    · rw [coreResult, f]
      rfl

/-- A SyscallPrecompile row. It receives one call from the other shards and sends the same call
to the chip of the call, with the halves of each argument joined to the argument modulo the field
characteristic. It receives a result of two halves with the identifier of the call. When its Linux
flag is set it sends that result with the halves of both arguments. Otherwise it sends no result
and the two halves that it receives are zero. -/
theorem table_row {w : TableRow} (h : Chips.SyscallPrecompile.SyscallPrecompile.constraints w) :
    ∃ sh clk id : F, ∃ a0 a1 : Isa.W, ∃ linux : Bool, ∃ r0 r1 : F,
      tableForward w = (1, [sh, clk, id] ++ halves a0 ++ halves a1) ∧
      tableCall w = (1, [sh, clk, id, ((a0.toNat : ℕ) : F), ((a1.toNat : ℕ) : F)]) ∧
      tableReturn w = (1, [sh, clk, id, r0, r1]) ∧
      tableResult w = (if linux then 1 else 0, [sh, clk, r0, r1] ++ halves a0 ++ halves a1) ∧
      (linux = false → r0 = 0 ∧ r1 = 0) := by
  unfold Chips.SyscallPrecompile.SyscallPrecompile.constraints
    Chips.SyscallPrecompile.SyscallPrecompile.constraints_0 at h
  obtain ⟨flag, z0, z1, l0, h0, l1, h1, -⟩ := h
  obtain ⟨a0, e0, j0⟩ := halves_of l0 h0
  obtain ⟨a1, e1, j1⟩ := halves_of l1 h1
  refine ⟨w.v0, w.v1, w.v2, a0, a1, decide (w.v9 = 1), w.v7, w.v8, ?_⟩
  rw [← e0, ← e1, ← j0, ← j1]
  rcases Bridge.Alu.bit flag with f | f
  · rw [f] at z0 z1
    have n : decide (w.v9 = 1) = false := decide_eq_false (by rw [f]; decide)
    rw [n]
    refine ⟨rfl, rfl, rfl, ?_, fun _ => ⟨?_, ?_⟩⟩
    · rw [tableResult, f]
      rfl
    · linear_combination -z0
    · linear_combination -z1
  · have n : decide (w.v9 = 1) = true := decide_eq_true f
    rw [n]
    refine ⟨rfl, rfl, rfl, ?_, fun e => absurd e (by decide)⟩
    rw [tableResult, f]
    rfl

end ZirenDet.Receivers
