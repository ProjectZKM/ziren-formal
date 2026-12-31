import Projects.Ziren.ZkmCoreMachine.Alu.Lt
import Projects.Ziren.ZkmCoreMachine.Forms.Link.Lt
import Projects.Ziren.ZkmCoreMachine.Forms.Word

/-! The SLTU result, proved on the named columns without the raw extraction. -/

namespace ZirenDet.Forms
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes compared num encodes_limbs encodes_zero toNat_word)
open Lt Lt.Lt_is_sltu

/-- A gated comparison bit in the low limb encodes the comparison, or zero. -/
private theorem written {a z r : F} {p : Prop} [Decidable p]
    (value : a - (1 - z) * r = 0) (zero : z * a = 0) (hr : r = if p then 1 else 0) :
    Encodes [a, 0, 0, 0] (if z = 0 then (if p then 1 else 0) else 0) := by
  by_cases hz : z = 0
  · rw [ite_eq_left hz, sub_eq_zero.mp value, hr, hz, sub_zero, one_mul]
    split <;> exact encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [ite_eq_right hz, (mul_eq_zero.mp zero).resolve_left hz]
    exact encodes_zero

/-- An SLTU row writes the unsigned comparison, or zero for register zero. -/
theorem sltu_computes_alu_readable (row : LtCols) (aux : Aux) (h : Constraints row aux) :
    Encodes (limbs row.frame.op_a_access.access.value) (if row.frame.op_a_0 = 0 then
      Isa.alu Isa.Opc.SLTU (toWord (limbs row.frame.op_b_access.access.value))
        (toWord (limbs row.frame.op_c_access.access.value)) else 0) := by
  obtain ⟨eval, frame, bytes, reads, -, -⟩ := h
  simp only [Group.eval, Group.eval_r_type_frame, Group.byte_send, Group.memory_send]
    at eval frame bytes reads
  casesm* _ ∧ _
  have sign : (row.is_sign_eq - 1) * (row.bit_b + row.bit_c - 1) = 0 := by assumption
  have value : row.frame.op_a_access.access.value 0 - (1 - row.frame.op_a_0) *
      (row.bit_b * (1 - row.bit_c) + row.is_sign_eq * row.sltu) = 0 := by assumption
  rw [‹row.bit_b = 0›, ‹row.bit_c = 0›] at sign
  rw [‹row.bit_b = 0›, show row.is_sign_eq = 1 by linear_combination -sign, zero_mul, zero_add,
    one_mul] at value
  generalize row.frame.op_b_access.access.value = b at *
  generalize row.frame.op_c_access.access.value = c at *
  have cmp : row.sltu = if num (b 0) (b 1) (b 2) (b 3) < num (c 0) (c 1) (c 2) (c 3)
      then 1 else 0 := by
    apply compared (f0 := row.byte_flags 0) (f1 := row.byte_flags 1) (f2 := row.byte_flags 2)
      (f3 := row.byte_flags 3) (e := row.is_comp_eq) (i := row.not_eq_inv)
      (x := row.comparison_bytes 0) (y := row.comparison_bytes 1) <;> assumption
  simpa [limbs, Isa.alu, Isa.Opc.ADD, Isa.Opc.SUB, Isa.Opc.AND, Isa.Opc.OR, Isa.Opc.XOR,
    Isa.Opc.NOR, Isa.Opc.SLT, Isa.Opc.SLTU, BitVec.ult, toNat_word, *] using written value ‹_› cmp

/-- The readable proof gives the statement on the raw extraction. -/
theorem sltu_computes_alu_raw (w : Chips.Lt.Lt_is_sltu.W) (hw : Chips.Lt.Lt_is_sltu.constraints w) :
    Encodes (Chips.Lt.Lt_is_sltu.out_mem_write_2_val w)
      (if Chips.Lt.Lt_is_sltu.in_program_op_a_0 w = 0 then
        Isa.alu Isa.Opc.SLTU (toWord (Chips.Lt.Lt_is_sltu.in_mem_read_0_val w))
          (toWord (Chips.Lt.Lt_is_sltu.in_mem_read_1_val w)) else 0) := by
  obtain ⟨row, aux, rfl⟩ := toRaw_surjective w
  exact sltu_computes_alu_readable row aux ((link row aux).mp hw)

end ZirenDet.Forms
