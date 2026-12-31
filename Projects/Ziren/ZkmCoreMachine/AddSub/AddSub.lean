import Projects.Ziren.ZkmCoreMachine.AddSub.Carry
import ZirenDet.Chips.AddSub

/-! Functional correctness of real AddSub rows that write a nonzero register. -/

namespace ZirenDet.Bridge.AddSub
open ZirenDet.Chips.AddSub

/-- An ADD row writes the wrapping sum of its register operands. -/
theorem add_computes_alu (w : AddSub_is_add.W) (hw : AddSub_is_add.constraints w)
    (h_op_a_0 : AddSub_is_add.in_program_op_a_0 w = 0) :
    toWord (AddSub_is_add.out_mem_write_2_val w) =
      Isa.alu Isa.Opc.ADD (toWord (AddSub_is_add.in_mem_read_0_val w))
        (toWord (AddSub_is_add.in_mem_read_1_val w)) := by
  change w.v12 = 0 at h_op_a_0
  rcases hw with ⟨gate, _, h0, h1, h2, h3, _, _, _, _, _, _, _, _, _, _, _,
    b0, b1, b2, b3, _, c0, c1, c2, c3, _, _, _, _, _, a0, a1, a2, a3, _⟩
  rw [sub_eq_zero, h_op_a_0, sub_zero] at gate
  simp only [gate, one_mul] at h0 h1 h2 h3
  exact (carries b0 b1 b2 b3 c0 c1 c2 c3 a0 a1 a2 a3 h0 h1 h2 h3 rfl rfl rfl rfl).symm

/-- A SUB row enforces result + second operand = first operand modulo 2^32. -/
theorem sub_computes_alu (w : AddSub_is_sub.W) (hw : AddSub_is_sub.constraints w)
    (h_op_a_0 : AddSub_is_sub.in_program_op_a_0 w = 0) :
    toWord (AddSub_is_sub.out_mem_write_2_val w) =
      Isa.alu Isa.Opc.SUB (toWord (AddSub_is_sub.in_mem_read_0_val w))
        (toWord (AddSub_is_sub.in_mem_read_1_val w)) := by
  change w.v12 = 0 at h_op_a_0
  rcases hw with ⟨_, gate, _, _, _, _, h0, h1, h2, h3, _, _, _, _, _, _, _,
    b0, b1, b2, b3, _, c0, c1, c2, c3, _, _, _, _, _, a0, a1, a2, a3, _⟩
  rw [sub_eq_zero, h_op_a_0, sub_zero] at gate
  simp only [gate, one_mul] at h0 h1 h2 h3
  exact BitVec.eq_sub_iff_add_eq.mpr
    (carries a0 a1 a2 a3 c0 c1 c2 c3 b0 b1 b2 b3 h0 h1 h2 h3 rfl rfl rfl rfl)

end ZirenDet.Bridge.AddSub
