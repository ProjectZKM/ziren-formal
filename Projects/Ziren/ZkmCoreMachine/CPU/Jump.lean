import Projects.Ziren.ZkmCoreMachine.CPU.Opcode

namespace ZirenDet.CPU
open Chips.Jump
set_option maxHeartbeats 1000000

/-- Operand words at the KoalaBear state bus. -/
def pack (a b c d : F) := a + b * 256 + c * 65536 + d * 16777216

/-- Jump preserves the shard, spends five ticks and transfers the delayed PC.
The new target must be nonzero. -/
def Step (received sent : List F) (target : F) : Prop :=
  ∃ shard clk delay : F, received = [shard, clk, delay] ∧
    sent = [shard, clk + 5, delay, target] ∧ target ≠ 0

private theorem bit {x : F} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  simpa only [mul_eq_zero, sub_eq_zero] using h

/-- Exactly one of the three jump selectors is active, or the row is padding. -/
theorem selector (w : top.W) (h : top.constraints w) :
    top.outputs w = [0, 0, 0] ∨ top.outputs w = [1, 0, 0] ∨
    top.outputs w = [0, 1, 0] ∨ top.outputs w = [0, 0, 1] := by
  obtain ⟨a, b, c, s, _⟩ := h
  have total := bit s
  rcases bit a with ha | ha <;> rcases bit b with hb | hb <;> rcases bit c with hc | hc <;>
    simp only [top.outputs, ha, hb, hc] at total ⊢ <;> first
      | solve | simp
      | exact (absurd total (by decide))

/-- The instruction-frame opcode agrees with the active jump selector. -/
theorem decoded (w : top.W) (h : top.constraints w) :
    (top.outputs w = [0, 0, 0] ∧ opcode w = 0) ∨
    (top.outputs w = [1, 0, 0] ∧ opcode w = 27) ∨
    (top.outputs w = [0, 1, 0] ∧ opcode w = 28) ∨
    (top.outputs w = [0, 0, 1] ∧ opcode w = 29) := by
  have valid := selector w h
  simp only [top.outputs, List.cons.injEq, and_true] at valid
  rcases valid with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
    simp [top.outputs, opcode, a, b, c]

private theorem sent_step (s clk delay target inv t next dest : F)
    (tick : t - (clk + 5) = 0) (pc : next - delay = 0)
    (dc : dest - target = 0) (nz : target * inv - 1 = 0) :
    Step [s, clk, delay] [s, t, next, dest] target := by
  refine ⟨s, clk, delay, rfl, ?_, ?_⟩
  · rw [sub_eq_zero.mp tick, sub_eq_zero.mp pc, sub_eq_zero.mp dc]
  · intro h
    simp [h] at nz

namespace Jump_is_jump
open Chips.Jump.Jump_is_jump

theorem transition (w : W) (h : constraints w) :
    Step (in_state_recv w) (out_state_send w) (pack w.v24 w.v25 w.v26 w.v27) := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nz, b0, b1, b2, b3, _⟩ := h0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, tick, pc, dest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clk, delay⟩ := h1
  unfold in_state_recv out_state_send
  rw [sub_eq_zero.mp clk, sub_eq_zero.mp delay]
  rw [← sub_eq_zero.mp b0, ← sub_eq_zero.mp b1, ← sub_eq_zero.mp b2, ← sub_eq_zero.mp b3]
  exact sent_step _ _ _ _ w.v45 _ _ _ tick pc dest nz

end Jump_is_jump

namespace Jump_is_jumpi
open Chips.Jump.Jump_is_jumpi

theorem transition (w : W) (h : constraints w) :
    Step (in_state_recv w) (out_state_send w) (pack w.v24 w.v25 w.v26 w.v27) := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nz, b0, b1, b2, b3, _⟩ := h0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, tick, pc, dest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clk, delay⟩ := h1
  unfold in_state_recv out_state_send
  rw [sub_eq_zero.mp clk, sub_eq_zero.mp delay]
  rw [← sub_eq_zero.mp b0, ← sub_eq_zero.mp b1, ← sub_eq_zero.mp b2, ← sub_eq_zero.mp b3]
  exact sent_step _ _ _ _ w.v45 _ _ _ tick pc dest nz

end Jump_is_jumpi

namespace Jump_is_jumpdirect
open Chips.Jump.Jump_is_jumpdirect

theorem transition (w : W) (h : constraints w) :
    Step (in_state_recv w) (out_state_send w) (pack w.v40 w.v41 w.v42 w.v43) := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nz, _⟩ := h0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, tick, pc, dest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clk, delay⟩ := h1
  unfold in_state_recv out_state_send
  rw [sub_eq_zero.mp clk, sub_eq_zero.mp delay]
  exact sent_step _ _ _ _ w.v45 _ _ _ tick pc dest nz

end Jump_is_jumpdirect

end ZirenDet.CPU
