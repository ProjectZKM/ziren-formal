import Projects.Ziren.ZkmCoreMachine.Memory.Order

namespace ZirenDet.Bridge.Memory

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

section
open Chips.LoadWord.LoadWord_is_lw

theorem lw_value (w : W) (h : constraints w) :
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_0_val w ∧
    out_mem_write_1_val w = in_mem_read_1_val w ∧
    (in_program_op_a_0 w = 0 → out_mem_write_2_val w = in_mem_read_0_val w) ∧
    (in_program_op_a_0 w = 1 → out_mem_write_2_val w = [0,0,0,0]) := by
  simp only [constraints, constraints_0, constraints_1, sub_eq_zero] at h
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · unfold out_mem_write_0_addr in_mem_read_0_addr
    grind only
  all_goals
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, c, d, _⟩, _⟩ := h
    intro zero
    unfold in_program_op_a_0 at zero
    simp [out_mem_write_2_val, in_mem_read_0_val, a, b, c, d, zero]

theorem lw_order (w : W) (h : constraints w)
    (prevS : w.v38.val ≤ 65535) (prevT : w.v39.val < 67108864) :
    Later w.v38 w.v39 w.v0 w.v345 := by
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  have t : w.v345 - (w.v2 * 65536 + w.v1) = 0 := by assumption
  rw [sub_eq_zero.mp t]
  apply ordered (flag := w.v40) (lo := w.v41) (hi := w.v42) prevS prevT <;> assumption

end

section
open Chips.StoreWord.StoreWord_is_sw

theorem sw_value (w : W) (h : constraints w) :
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_2_val w ∧
    out_mem_write_1_val w = in_mem_read_1_val w ∧
    out_mem_write_2_val w = in_mem_read_2_val w := by
  simp only [constraints, constraints_0, constraints_1, sub_eq_zero] at h
  simp only [out_mem_write_0_addr, in_mem_read_0_addr, out_mem_write_0_val, in_mem_read_2_val,
    out_mem_write_1_val, in_mem_read_1_val, out_mem_write_2_val, List.cons.injEq]
  grind only

theorem sw_order (w : W) (h : constraints w)
    (prevS : w.v38.val ≤ 65535) (prevT : w.v39.val < 67108864) :
    Later w.v38 w.v39 w.v0 w.v345 := by
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  have t : w.v345 - (w.v2 * 65536 + w.v1) = 0 := by assumption
  rw [sub_eq_zero.mp t]
  apply ordered (flag := w.v40) (lo := w.v41) (hi := w.v42) prevS prevT <;> assumption

end

/-- The receiver observes the stored register, given an exact memory-bus edge. -/
theorem sw_lw (s : Chips.StoreWord.StoreWord_is_sw.W) (l : Chips.LoadWord.LoadWord_is_lw.W)
    (hs : Chips.StoreWord.StoreWord_is_sw.constraints s)
    (hl : Chips.LoadWord.LoadWord_is_lw.constraints l)
    (edge : Chips.StoreWord.StoreWord_is_sw.out_mem_write_0_val s =
      Chips.LoadWord.LoadWord_is_lw.in_mem_read_0_val l)
    (dest : Chips.LoadWord.LoadWord_is_lw.in_program_op_a_0 l = 0) :
    Chips.LoadWord.LoadWord_is_lw.out_mem_write_2_val l =
      Chips.StoreWord.StoreWord_is_sw.in_mem_read_2_val s := by
  exact ((lw_value l hl).2.2.2.1 dest).trans (edge.symm.trans (sw_value s hs).2.1)

end ZirenDet.Bridge.Memory
