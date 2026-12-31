import Projects.Ziren.ZkmCoreMachine.AddSub.Zero
import Projects.Ziren.ZkmCoreMachine.Forms.Link.AddSub
import Projects.Ziren.ZkmCoreMachine.Forms.Word

/-! The addition and subtraction theorems, stated on the named columns.

Each theorem follows from the theorem of the same name on the raw extraction through the
generated link of its module. -/

namespace ZirenDet.Forms
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)

/-- An ADD row writes the wrapping sum of its register operands. -/
theorem add_computes_alu (row : AddSub.AddSubCols) (aux : AddSub.AddSub_is_add.Aux)
    (h : AddSub.AddSub_is_add.Constraints row aux) (nonzero : row.frame.op_a_0 = 0) :
    toWord (limbs row.frame.op_a_access.access.value) =
      Isa.alu Isa.Opc.ADD (toWord (limbs row.frame.op_b_access.access.value))
        (toWord (limbs row.frame.op_c_access.access.value)) :=
  Bridge.AddSub.add_computes_alu (AddSub.AddSub_is_add.toRaw row aux) ((AddSub.AddSub_is_add.link row aux).mpr h) nonzero

/-- ADD on register zero writes the zero word. -/
theorem add_zero_write (row : AddSub.AddSubCols) (aux : AddSub.AddSub_is_add.Aux)
    (h : AddSub.AddSub_is_add.Constraints row aux) (zero : row.frame.op_a_0 = 1) :
    limbs row.frame.op_a_access.access.value = [0, 0, 0, 0] :=
  Bridge.AddSub.add_zero_write (AddSub.AddSub_is_add.toRaw row aux) ((AddSub.AddSub_is_add.link row aux).mpr h) zero

/-- Every operand pair has a satisfying named ADD row. -/
theorem add_exists (b c : Isa.W) :
    ∃ (row : AddSub.AddSubCols) (aux : AddSub.AddSub_is_add.Aux), AddSub.AddSub_is_add.Constraints row aux ∧
      row.frame.op_a_0 = 0 ∧ toWord (limbs row.frame.op_b_access.access.value) = b ∧
      toWord (limbs row.frame.op_c_access.access.value) = c ∧
      toWord (limbs row.frame.op_a_access.access.value) = Isa.alu Isa.Opc.ADD b c := by
  obtain ⟨w, hw, h⟩ := Bridge.AddSub.add_exists b c
  obtain ⟨row, aux, rfl⟩ := AddSub.AddSub_is_add.toRaw_surjective w
  exact ⟨row, aux, (AddSub.AddSub_is_add.link row aux).mp hw, h⟩

/-- A SUB row writes the wrapping difference of its register operands. -/
theorem sub_computes_alu (row : AddSub.AddSubCols) (aux : AddSub.AddSub_is_sub.Aux)
    (h : AddSub.AddSub_is_sub.Constraints row aux) (nonzero : row.frame.op_a_0 = 0) :
    toWord (limbs row.frame.op_a_access.access.value) =
      Isa.alu Isa.Opc.SUB (toWord (limbs row.frame.op_b_access.access.value))
        (toWord (limbs row.frame.op_c_access.access.value)) :=
  Bridge.AddSub.sub_computes_alu (AddSub.AddSub_is_sub.toRaw row aux) ((AddSub.AddSub_is_sub.link row aux).mpr h) nonzero

/-- SUB on register zero writes the zero word. -/
theorem sub_zero_write (row : AddSub.AddSubCols) (aux : AddSub.AddSub_is_sub.Aux)
    (h : AddSub.AddSub_is_sub.Constraints row aux) (zero : row.frame.op_a_0 = 1) :
    limbs row.frame.op_a_access.access.value = [0, 0, 0, 0] :=
  Bridge.AddSub.sub_zero_write (AddSub.AddSub_is_sub.toRaw row aux) ((AddSub.AddSub_is_sub.link row aux).mpr h) zero

/-- Every operand pair has a satisfying named SUB row. -/
theorem sub_exists (b c : Isa.W) :
    ∃ (row : AddSub.AddSubCols) (aux : AddSub.AddSub_is_sub.Aux), AddSub.AddSub_is_sub.Constraints row aux ∧
      row.frame.op_a_0 = 0 ∧ toWord (limbs row.frame.op_b_access.access.value) = b ∧
      toWord (limbs row.frame.op_c_access.access.value) = c ∧
      toWord (limbs row.frame.op_a_access.access.value) = Isa.alu Isa.Opc.SUB b c := by
  obtain ⟨w, hw, h⟩ := Bridge.AddSub.sub_exists b c
  obtain ⟨row, aux, rfl⟩ := AddSub.AddSub_is_sub.toRaw_surjective w
  exact ⟨row, aux, (AddSub.AddSub_is_sub.link row aux).mp hw, h⟩

end ZirenDet.Forms
