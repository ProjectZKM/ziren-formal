import Projects.Ziren.ZkmCoreMachine.Step.Immediate
import Projects.Ziren.ZkmCoreMachine.Step.Extraction
import Projects.Ziren.ZkmCoreMachine.AddSub.Zero
import Projects.Ziren.ZkmCoreMachine.Alu.Bitwise
import Projects.Ziren.ZkmCoreMachine.Alu.Lt
import Projects.Ziren.ZkmCoreMachine.Alu.ShiftLeft
import Projects.Ziren.ZkmCoreMachine.Integer.Immediate
import Projects.Ziren.ZkmCoreMachine.Integer.ShiftLeftImm
import Projects.Ziren.ZkmCoreMachine.Integer.ShiftRight

/-! The rows of the register-form and immediate-form ALU chips. Each theorem takes a satisfying row, the Program
tuple it sends as a member of the table, the State tuple it receives as the program counters
of `s`, and the Memory tuples it consumes as registers of `s`. -/

namespace ZirenDet.Step
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes encodes_limbs encodes_zero)

variable {p : Isa.Program} {T : List (List F)} {s s' : Isa.State}

open Chips.AddSub.AddSub_is_add in
/-- The value that a real ADD row writes, for either value of the register-zero flag. -/
theorem add_encodes (w : W) (hw : constraints w)
    (hz : in_program_op_a_0 w = 0 ∨ in_program_op_a_0 w = 1) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.ADD (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  rcases hz with hz | hz
  · rw [ite_eq_left hz]
    have value := Bridge.AddSub.add_computes_alu w hw hz
    rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, a0, a1, a2, a3, _⟩
    exact encodes_limbs a0 a1 a2 a3 value
  · rw [ite_eq_right (by rw [hz]; exact one_ne_zero), Bridge.AddSub.add_zero_write w hw hz]
    exact encodes_zero

open Chips.AddSub.AddSub_is_sub in
/-- The value that a real SUB row writes, for either value of the register-zero flag. -/
theorem sub_encodes (w : W) (hw : constraints w)
    (hz : in_program_op_a_0 w = 0 ∨ in_program_op_a_0 w = 1) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SUB (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  rcases hz with hz | hz
  · rw [ite_eq_left hz]
    have value := Bridge.AddSub.sub_computes_alu w hw hz
    rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, a0, a1, a2, a3, _⟩
    exact encodes_limbs a0 a1 a2 a3 value
  · rw [ite_eq_right (by rw [hz]; exact one_ne_zero), Bridge.AddSub.sub_zero_write w hw hz]
    exact encodes_zero

open Chips.AddSub.AddSub_is_add in
/-- A satisfying `AddSub_is_add` row performs the step of the ADD and ADDU at its program counter. -/
theorem add_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : AddSub_is_add_fetch w ∈ T) (state : At s (AddSub_is_add_state_receive w))
    (regs : ∀ m ∈ AddSub_is_add_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.ADD (AddSub_is_add_state_send w) (AddSub_is_add_memory_sends w)
      (AddSub_is_add_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (add_encodes w hw)

open Chips.AddSub.AddSub_is_sub in
/-- A satisfying `AddSub_is_sub` row performs the step of the SUB and SUBU at its program counter. -/
theorem sub_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : AddSub_is_sub_fetch w ∈ T) (state : At s (AddSub_is_sub_state_receive w))
    (regs : ∀ m ∈ AddSub_is_sub_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.SUB (AddSub_is_sub_state_send w) (AddSub_is_sub_memory_sends w)
      (AddSub_is_sub_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (sub_encodes w hw)

open Chips.Bitwise.Bitwise_is_and in
/-- A satisfying `Bitwise_is_and` row performs the step of the AND at its program counter. -/
theorem and_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : Bitwise_is_and_fetch w ∈ T) (state : At s (Bitwise_is_and_state_receive w))
    (regs : ∀ m ∈ Bitwise_is_and_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.AND (Bitwise_is_and_state_send w) (Bitwise_is_and_memory_sends w)
      (Bitwise_is_and_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Alu.and_computes_alu w hw)

open Chips.Bitwise.Bitwise_is_or in
/-- A satisfying `Bitwise_is_or` row performs the step of the OR at its program counter. -/
theorem or_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : Bitwise_is_or_fetch w ∈ T) (state : At s (Bitwise_is_or_state_receive w))
    (regs : ∀ m ∈ Bitwise_is_or_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.OR (Bitwise_is_or_state_send w) (Bitwise_is_or_memory_sends w)
      (Bitwise_is_or_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Alu.or_computes_alu w hw)

open Chips.Bitwise.Bitwise_is_xor in
/-- A satisfying `Bitwise_is_xor` row performs the step of the XOR at its program counter. -/
theorem xor_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : Bitwise_is_xor_fetch w ∈ T) (state : At s (Bitwise_is_xor_state_receive w))
    (regs : ∀ m ∈ Bitwise_is_xor_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.XOR (Bitwise_is_xor_state_send w) (Bitwise_is_xor_memory_sends w)
      (Bitwise_is_xor_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Alu.xor_computes_alu w hw)

open Chips.Bitwise.Bitwise_is_nor in
/-- A satisfying `Bitwise_is_nor` row performs the step of the NOR at its program counter. -/
theorem nor_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : Bitwise_is_nor_fetch w ∈ T) (state : At s (Bitwise_is_nor_state_receive w))
    (regs : ∀ m ∈ Bitwise_is_nor_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.NOR (Bitwise_is_nor_state_send w) (Bitwise_is_nor_memory_sends w)
      (Bitwise_is_nor_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Alu.nor_computes_alu w hw)

open Chips.Lt.Lt_is_slt in
/-- A satisfying `Lt_is_slt` row performs the step of the SLT at its program counter. -/
theorem slt_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : Lt_is_slt_fetch w ∈ T) (state : At s (Lt_is_slt_state_receive w))
    (regs : ∀ m ∈ Lt_is_slt_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.SLT (Lt_is_slt_state_send w) (Lt_is_slt_memory_sends w)
      (Lt_is_slt_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Alu.slt_computes_alu w hw)

open Chips.Lt.Lt_is_sltu in
/-- A satisfying `Lt_is_sltu` row performs the step of the SLTU at its program counter. -/
theorem sltu_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : Lt_is_sltu_fetch w ∈ T) (state : At s (Lt_is_sltu_state_receive w))
    (regs : ∀ m ∈ Lt_is_sltu_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.SLTU (Lt_is_sltu_state_send w) (Lt_is_sltu_memory_sends w)
      (Lt_is_sltu_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Alu.sltu_computes_alu w hw)

open Chips.ShiftLeft.ShiftLeft in
/-- A satisfying `ShiftLeft` row performs the step of the SLLV at its program counter. -/
theorem sll_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : ShiftLeft_fetch w ∈ T) (state : At s (ShiftLeft_state_receive w))
    (regs : ∀ m ∈ ShiftLeft_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.SLL (ShiftLeft_state_send w) (ShiftLeft_memory_sends w)
      (ShiftLeft_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Alu.sll_computes_alu w hw)

open Chips.ShiftRight.ShiftRight_is_srl in
/-- A satisfying `ShiftRight_is_srl` row performs the step of the SRLV at its program counter. -/
theorem srl_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : ShiftRight_is_srl_fetch w ∈ T) (state : At s (ShiftRight_is_srl_state_receive w))
    (regs : ∀ m ∈ ShiftRight_is_srl_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.SRL (ShiftRight_is_srl_state_send w) (ShiftRight_is_srl_memory_sends w)
      (ShiftRight_is_srl_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Integer.srl_computes_alu w hw)

open Chips.ShiftRight.ShiftRight_is_sra in
/-- A satisfying `ShiftRight_is_sra` row performs the step of the SRAV at its program counter. -/
theorem sra_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : ShiftRight_is_sra_fetch w ∈ T) (state : At s (ShiftRight_is_sra_state_receive w))
    (regs : ∀ m ∈ ShiftRight_is_sra_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.SRA (ShiftRight_is_sra_state_send w) (ShiftRight_is_sra_memory_sends w)
      (ShiftRight_is_sra_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Integer.sra_computes_alu w hw)

open Chips.ShiftRight.ShiftRight_is_ror in
/-- A satisfying `ShiftRight_is_ror` row performs the step of the ROTRV at its program counter. -/
theorem ror_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : ShiftRight_is_ror_fetch w ∈ T) (state : At s (ShiftRight_is_ror_state_receive w))
    (regs : ∀ m ∈ ShiftRight_is_ror_memory_sends w, Holds s m) :
    RegisterStep p s s' Isa.Opc.ROR (ShiftRight_is_ror_state_send w) (ShiftRight_is_ror_memory_sends w)
      (ShiftRight_is_ror_memory_receives w) :=
  register_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Integer.ror_computes_alu w hw)

open Chips.AddSubImm.AddSubImm_is_add in
/-- A satisfying `AddSubImm_is_add` row performs the step of the ADDI, ADDIU, LUI, MFHI, MFLO, MTHI, MTLO or no-operation at its program counter. -/
theorem add_imm_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : AddSubImm_is_add_fetch w ∈ T) (state : At s (AddSubImm_is_add_state_receive w))
    (regs : ∀ m ∈ AddSubImm_is_add_memory_sends w, Holds s m) :
    ImmediateStep p s s' Isa.Opc.ADD (AddSubImm_is_add_state_send w) (AddSubImm_is_add_memory_sends w)
      (AddSubImm_is_add_memory_receives w) :=
  immediate_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun hc => Bridge.Integer.add_imm_computes_alu w hw hc)

open Chips.BitwiseImm.BitwiseImm_is_and in
/-- A satisfying `BitwiseImm_is_and` row performs the step of the ANDI at its program counter. -/
theorem and_imm_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : BitwiseImm_is_and_fetch w ∈ T) (state : At s (BitwiseImm_is_and_state_receive w))
    (regs : ∀ m ∈ BitwiseImm_is_and_memory_sends w, Holds s m) :
    ImmediateStep p s s' Isa.Opc.AND (BitwiseImm_is_and_state_send w) (BitwiseImm_is_and_memory_sends w)
      (BitwiseImm_is_and_memory_receives w) :=
  immediate_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Integer.and_imm_computes_alu w hw)

open Chips.BitwiseImm.BitwiseImm_is_or in
/-- A satisfying `BitwiseImm_is_or` row performs the step of the ORI at its program counter. -/
theorem or_imm_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : BitwiseImm_is_or_fetch w ∈ T) (state : At s (BitwiseImm_is_or_state_receive w))
    (regs : ∀ m ∈ BitwiseImm_is_or_memory_sends w, Holds s m) :
    ImmediateStep p s s' Isa.Opc.OR (BitwiseImm_is_or_state_send w) (BitwiseImm_is_or_memory_sends w)
      (BitwiseImm_is_or_memory_receives w) :=
  immediate_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Integer.or_imm_computes_alu w hw)

open Chips.BitwiseImm.BitwiseImm_is_xor in
/-- A satisfying `BitwiseImm_is_xor` row performs the step of the XORI at its program counter. -/
theorem xor_imm_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : BitwiseImm_is_xor_fetch w ∈ T) (state : At s (BitwiseImm_is_xor_state_receive w))
    (regs : ∀ m ∈ BitwiseImm_is_xor_memory_sends w, Holds s m) :
    ImmediateStep p s s' Isa.Opc.XOR (BitwiseImm_is_xor_state_send w) (BitwiseImm_is_xor_memory_sends w)
      (BitwiseImm_is_xor_memory_receives w) :=
  immediate_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Integer.xor_imm_computes_alu w hw)

open Chips.LtImm.LtImm_is_slt in
/-- A satisfying `LtImm_is_slt` row performs the step of the SLTI at its program counter. -/
theorem slt_imm_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : LtImm_is_slt_fetch w ∈ T) (state : At s (LtImm_is_slt_state_receive w))
    (regs : ∀ m ∈ LtImm_is_slt_memory_sends w, Holds s m) :
    ImmediateStep p s s' Isa.Opc.SLT (LtImm_is_slt_state_send w) (LtImm_is_slt_memory_sends w)
      (LtImm_is_slt_memory_receives w) :=
  immediate_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun hc => Bridge.Integer.slt_imm_computes_alu w hw hc)

open Chips.LtImm.LtImm_is_sltu in
/-- A satisfying `LtImm_is_sltu` row performs the step of the SLTIU at its program counter. -/
theorem sltu_imm_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : LtImm_is_sltu_fetch w ∈ T) (state : At s (LtImm_is_sltu_state_receive w))
    (regs : ∀ m ∈ LtImm_is_sltu_memory_sends w, Holds s m) :
    ImmediateStep p s s' Isa.Opc.SLTU (LtImm_is_sltu_state_send w) (LtImm_is_sltu_memory_sends w)
      (LtImm_is_sltu_memory_receives w) :=
  immediate_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun hc => Bridge.Integer.sltu_imm_computes_alu w hw hc)

open Chips.ShiftLeftImm.ShiftLeftImm in
/-- A satisfying `ShiftLeftImm` row performs the step of the SLL at its program counter. -/
theorem sll_imm_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : ShiftLeftImm_fetch w ∈ T) (state : At s (ShiftLeftImm_state_receive w))
    (regs : ∀ m ∈ ShiftLeftImm_memory_sends w, Holds s m) :
    ImmediateStep p s s' Isa.Opc.SLL (ShiftLeftImm_state_send w) (ShiftLeftImm_memory_sends w)
      (ShiftLeftImm_memory_receives w) :=
  immediate_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Integer.sll_imm_computes_alu w hw)

open Chips.ShiftRightImm.ShiftRightImm_is_srl in
/-- A satisfying `ShiftRightImm_is_srl` row performs the step of the SRL at its program counter. -/
theorem srl_imm_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : ShiftRightImm_is_srl_fetch w ∈ T) (state : At s (ShiftRightImm_is_srl_state_receive w))
    (regs : ∀ m ∈ ShiftRightImm_is_srl_memory_sends w, Holds s m) :
    ImmediateStep p s s' Isa.Opc.SRL (ShiftRightImm_is_srl_state_send w) (ShiftRightImm_is_srl_memory_sends w)
      (ShiftRightImm_is_srl_memory_receives w) :=
  immediate_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Integer.srl_imm_computes_alu w hw)

open Chips.ShiftRightImm.ShiftRightImm_is_sra in
/-- A satisfying `ShiftRightImm_is_sra` row performs the step of the SRA at its program counter. -/
theorem sra_imm_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : ShiftRightImm_is_sra_fetch w ∈ T) (state : At s (ShiftRightImm_is_sra_state_receive w))
    (regs : ∀ m ∈ ShiftRightImm_is_sra_memory_sends w, Holds s m) :
    ImmediateStep p s s' Isa.Opc.SRA (ShiftRightImm_is_sra_state_send w) (ShiftRightImm_is_sra_memory_sends w)
      (ShiftRightImm_is_sra_memory_receives w) :=
  immediate_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Integer.sra_imm_computes_alu w hw)

open Chips.ShiftRightImm.ShiftRightImm_is_ror in
/-- A satisfying `ShiftRightImm_is_ror` row performs the step of the ROTR at its program counter. -/
theorem ror_imm_step (ctx : Context p T s s') (w : W) (hw : constraints w)
    (lookup : ShiftRightImm_is_ror_fetch w ∈ T) (state : At s (ShiftRightImm_is_ror_state_receive w))
    (regs : ∀ m ∈ ShiftRightImm_is_ror_memory_sends w, Holds s m) :
    ImmediateStep p s s' Isa.Opc.ROR (ShiftRightImm_is_ror_state_send w) (ShiftRightImm_is_ror_memory_sends w)
      (ShiftRightImm_is_ror_memory_receives w) :=
  immediate_row ctx (by decide) lookup state regs rfl (by decide) rfl rfl rfl rfl
    (fun _ => Bridge.Integer.ror_imm_computes_alu w hw)

end ZirenDet.Step
