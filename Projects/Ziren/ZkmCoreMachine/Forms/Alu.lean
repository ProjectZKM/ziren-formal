import Projects.Ziren.ZkmCoreMachine.Alu.Existence
import Projects.Ziren.ZkmCoreMachine.Forms.Link.Bitwise
import Projects.Ziren.ZkmCoreMachine.Forms.Link.Lt
import Projects.Ziren.ZkmCoreMachine.Forms.Link.ShiftLeft
import Projects.Ziren.ZkmCoreMachine.Forms.Word

/-! The comparison, bitwise and shift theorems, stated on the named columns.

Each theorem follows from the theorem of the same name on the raw extraction through the
generated link of its module. -/

namespace ZirenDet.Forms
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes flag)

/-- An SLT row writes the signed comparison of its register operands,
or zero for register zero. -/
theorem slt_computes_alu (row : Lt.LtCols) (aux : Lt.Lt_is_slt.Aux)
    (h : Lt.Lt_is_slt.Constraints row aux) :
    Encodes (limbs row.frame.op_a_access.access.value) (if row.frame.op_a_0 = 0 then
      Isa.alu Isa.Opc.SLT (toWord (limbs row.frame.op_b_access.access.value))
        (toWord (limbs row.frame.op_c_access.access.value)) else 0) :=
  Bridge.Alu.slt_computes_alu (Lt.Lt_is_slt.toRaw row aux) ((Lt.Lt_is_slt.link row aux).mpr h)

/-- Every operand pair and both values of the register-zero flag have a satisfying
named SLT row. -/
theorem slt_exists (b c : Isa.W) (zero : Bool) :
    ∃ (row : Lt.LtCols) (aux : Lt.Lt_is_slt.Aux), Lt.Lt_is_slt.Constraints row aux ∧
      row.frame.op_a_0 = flag zero ∧ Encodes (limbs row.frame.op_b_access.access.value) b ∧
      Encodes (limbs row.frame.op_c_access.access.value) c ∧
      Encodes (limbs row.frame.op_a_access.access.value) (if zero then 0 else Isa.alu Isa.Opc.SLT b c) := by
  obtain ⟨w, hw, h⟩ := Bridge.Alu.slt_exists b c zero
  obtain ⟨row, aux, rfl⟩ := Lt.Lt_is_slt.toRaw_surjective w
  exact ⟨row, aux, (Lt.Lt_is_slt.link row aux).mp hw, h⟩

/-- An SLTU row writes the unsigned comparison of its register operands,
or zero for register zero. -/
theorem sltu_computes_alu (row : Lt.LtCols) (aux : Lt.Lt_is_sltu.Aux)
    (h : Lt.Lt_is_sltu.Constraints row aux) :
    Encodes (limbs row.frame.op_a_access.access.value) (if row.frame.op_a_0 = 0 then
      Isa.alu Isa.Opc.SLTU (toWord (limbs row.frame.op_b_access.access.value))
        (toWord (limbs row.frame.op_c_access.access.value)) else 0) :=
  Bridge.Alu.sltu_computes_alu (Lt.Lt_is_sltu.toRaw row aux) ((Lt.Lt_is_sltu.link row aux).mpr h)

/-- Every operand pair and both values of the register-zero flag have a satisfying
named SLTU row. -/
theorem sltu_exists (b c : Isa.W) (zero : Bool) :
    ∃ (row : Lt.LtCols) (aux : Lt.Lt_is_sltu.Aux), Lt.Lt_is_sltu.Constraints row aux ∧
      row.frame.op_a_0 = flag zero ∧ Encodes (limbs row.frame.op_b_access.access.value) b ∧
      Encodes (limbs row.frame.op_c_access.access.value) c ∧
      Encodes (limbs row.frame.op_a_access.access.value) (if zero then 0 else Isa.alu Isa.Opc.SLTU b c) := by
  obtain ⟨w, hw, h⟩ := Bridge.Alu.sltu_exists b c zero
  obtain ⟨row, aux, rfl⟩ := Lt.Lt_is_sltu.toRaw_surjective w
  exact ⟨row, aux, (Lt.Lt_is_sltu.link row aux).mp hw, h⟩

/-- An AND row writes the bitwise conjunction of its register operands,
or zero for register zero. -/
theorem and_computes_alu (row : Bitwise.BitwiseCols) (aux : Bitwise.Bitwise_is_and.Aux)
    (h : Bitwise.Bitwise_is_and.Constraints row aux) :
    Encodes (limbs row.frame.op_a_access.access.value) (if row.frame.op_a_0 = 0 then
      Isa.alu Isa.Opc.AND (toWord (limbs row.frame.op_b_access.access.value))
        (toWord (limbs row.frame.op_c_access.access.value)) else 0) :=
  Bridge.Alu.and_computes_alu (Bitwise.Bitwise_is_and.toRaw row aux) ((Bitwise.Bitwise_is_and.link row aux).mpr h)

/-- Every operand pair and both values of the register-zero flag have a satisfying
named AND row. -/
theorem and_exists (b c : Isa.W) (zero : Bool) :
    ∃ (row : Bitwise.BitwiseCols) (aux : Bitwise.Bitwise_is_and.Aux), Bitwise.Bitwise_is_and.Constraints row aux ∧
      row.frame.op_a_0 = flag zero ∧ Encodes (limbs row.frame.op_b_access.access.value) b ∧
      Encodes (limbs row.frame.op_c_access.access.value) c ∧
      Encodes (limbs row.frame.op_a_access.access.value) (if zero then 0 else Isa.alu Isa.Opc.AND b c) := by
  obtain ⟨w, hw, h⟩ := Bridge.Alu.and_exists b c zero
  obtain ⟨row, aux, rfl⟩ := Bitwise.Bitwise_is_and.toRaw_surjective w
  exact ⟨row, aux, (Bitwise.Bitwise_is_and.link row aux).mp hw, h⟩

/-- An OR row writes the bitwise disjunction of its register operands,
or zero for register zero. -/
theorem or_computes_alu (row : Bitwise.BitwiseCols) (aux : Bitwise.Bitwise_is_or.Aux)
    (h : Bitwise.Bitwise_is_or.Constraints row aux) :
    Encodes (limbs row.frame.op_a_access.access.value) (if row.frame.op_a_0 = 0 then
      Isa.alu Isa.Opc.OR (toWord (limbs row.frame.op_b_access.access.value))
        (toWord (limbs row.frame.op_c_access.access.value)) else 0) :=
  Bridge.Alu.or_computes_alu (Bitwise.Bitwise_is_or.toRaw row aux) ((Bitwise.Bitwise_is_or.link row aux).mpr h)

/-- Every operand pair and both values of the register-zero flag have a satisfying
named OR row. -/
theorem or_exists (b c : Isa.W) (zero : Bool) :
    ∃ (row : Bitwise.BitwiseCols) (aux : Bitwise.Bitwise_is_or.Aux), Bitwise.Bitwise_is_or.Constraints row aux ∧
      row.frame.op_a_0 = flag zero ∧ Encodes (limbs row.frame.op_b_access.access.value) b ∧
      Encodes (limbs row.frame.op_c_access.access.value) c ∧
      Encodes (limbs row.frame.op_a_access.access.value) (if zero then 0 else Isa.alu Isa.Opc.OR b c) := by
  obtain ⟨w, hw, h⟩ := Bridge.Alu.or_exists b c zero
  obtain ⟨row, aux, rfl⟩ := Bitwise.Bitwise_is_or.toRaw_surjective w
  exact ⟨row, aux, (Bitwise.Bitwise_is_or.link row aux).mp hw, h⟩

/-- A XOR row writes the bitwise exclusive or of its register operands,
or zero for register zero. -/
theorem xor_computes_alu (row : Bitwise.BitwiseCols) (aux : Bitwise.Bitwise_is_xor.Aux)
    (h : Bitwise.Bitwise_is_xor.Constraints row aux) :
    Encodes (limbs row.frame.op_a_access.access.value) (if row.frame.op_a_0 = 0 then
      Isa.alu Isa.Opc.XOR (toWord (limbs row.frame.op_b_access.access.value))
        (toWord (limbs row.frame.op_c_access.access.value)) else 0) :=
  Bridge.Alu.xor_computes_alu (Bitwise.Bitwise_is_xor.toRaw row aux) ((Bitwise.Bitwise_is_xor.link row aux).mpr h)

/-- Every operand pair and both values of the register-zero flag have a satisfying
named XOR row. -/
theorem xor_exists (b c : Isa.W) (zero : Bool) :
    ∃ (row : Bitwise.BitwiseCols) (aux : Bitwise.Bitwise_is_xor.Aux), Bitwise.Bitwise_is_xor.Constraints row aux ∧
      row.frame.op_a_0 = flag zero ∧ Encodes (limbs row.frame.op_b_access.access.value) b ∧
      Encodes (limbs row.frame.op_c_access.access.value) c ∧
      Encodes (limbs row.frame.op_a_access.access.value) (if zero then 0 else Isa.alu Isa.Opc.XOR b c) := by
  obtain ⟨w, hw, h⟩ := Bridge.Alu.xor_exists b c zero
  obtain ⟨row, aux, rfl⟩ := Bitwise.Bitwise_is_xor.toRaw_surjective w
  exact ⟨row, aux, (Bitwise.Bitwise_is_xor.link row aux).mp hw, h⟩

/-- A NOR row writes the negated bitwise disjunction of its register operands,
or zero for register zero. -/
theorem nor_computes_alu (row : Bitwise.BitwiseCols) (aux : Bitwise.Bitwise_is_nor.Aux)
    (h : Bitwise.Bitwise_is_nor.Constraints row aux) :
    Encodes (limbs row.frame.op_a_access.access.value) (if row.frame.op_a_0 = 0 then
      Isa.alu Isa.Opc.NOR (toWord (limbs row.frame.op_b_access.access.value))
        (toWord (limbs row.frame.op_c_access.access.value)) else 0) :=
  Bridge.Alu.nor_computes_alu (Bitwise.Bitwise_is_nor.toRaw row aux) ((Bitwise.Bitwise_is_nor.link row aux).mpr h)

/-- Every operand pair and both values of the register-zero flag have a satisfying
named NOR row. -/
theorem nor_exists (b c : Isa.W) (zero : Bool) :
    ∃ (row : Bitwise.BitwiseCols) (aux : Bitwise.Bitwise_is_nor.Aux), Bitwise.Bitwise_is_nor.Constraints row aux ∧
      row.frame.op_a_0 = flag zero ∧ Encodes (limbs row.frame.op_b_access.access.value) b ∧
      Encodes (limbs row.frame.op_c_access.access.value) c ∧
      Encodes (limbs row.frame.op_a_access.access.value) (if zero then 0 else Isa.alu Isa.Opc.NOR b c) := by
  obtain ⟨w, hw, h⟩ := Bridge.Alu.nor_exists b c zero
  obtain ⟨row, aux, rfl⟩ := Bitwise.Bitwise_is_nor.toRaw_surjective w
  exact ⟨row, aux, (Bitwise.Bitwise_is_nor.link row aux).mp hw, h⟩

/-- An SLL row writes the first operand shifted left by the low five bits of the second,
or zero for register zero. -/
theorem sll_computes_alu (row : ShiftLeft.ShiftLeftCols) (aux : ShiftLeft.ShiftLeft.Aux)
    (h : ShiftLeft.ShiftLeft.Constraints row aux) :
    Encodes (limbs row.frame.op_a_access.access.value) (if row.frame.op_a_0 = 0 then
      Isa.alu Isa.Opc.SLL (toWord (limbs row.frame.op_b_access.access.value))
        (toWord (limbs row.frame.op_c_access.access.value)) else 0) :=
  Bridge.Alu.sll_computes_alu (ShiftLeft.ShiftLeft.toRaw row aux) ((ShiftLeft.ShiftLeft.link row aux).mpr h)

/-- Every operand pair and both values of the register-zero flag have a satisfying
named SLL row. -/
theorem sll_exists (b c : Isa.W) (zero : Bool) :
    ∃ (row : ShiftLeft.ShiftLeftCols) (aux : ShiftLeft.ShiftLeft.Aux), ShiftLeft.ShiftLeft.Constraints row aux ∧
      row.frame.op_a_0 = flag zero ∧ Encodes (limbs row.frame.op_b_access.access.value) b ∧
      Encodes (limbs row.frame.op_c_access.access.value) c ∧
      Encodes (limbs row.frame.op_a_access.access.value) (if zero then 0 else Isa.alu Isa.Opc.SLL b c) := by
  obtain ⟨w, hw, h⟩ := Bridge.Alu.sll_exists b c zero
  obtain ⟨row, aux, rfl⟩ := ShiftLeft.ShiftLeft.toRaw_surjective w
  exact ⟨row, aux, (ShiftLeft.ShiftLeft.link row aux).mp hw, h⟩

end ZirenDet.Forms
