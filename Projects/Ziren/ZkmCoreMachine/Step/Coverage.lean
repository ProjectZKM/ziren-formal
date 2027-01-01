import Projects.Ziren.ZkmCoreMachine.Step.Immediate

/-! Every instruction of the ISA model has the opcode and the immediate flag of a row relation
with a step theorem. -/

namespace ZirenDet.Step
open ZirenDet

/-- Executor opcodes of the register rows with a step theorem. -/
def registerRows : List ℕ :=
  [Isa.Opc.ADD, Isa.Opc.SUB, Isa.Opc.SLL, Isa.Opc.SRL, Isa.Opc.SRA, Isa.Opc.ROR, Isa.Opc.SLT,
    Isa.Opc.SLTU, Isa.Opc.AND, Isa.Opc.OR, Isa.Opc.XOR, Isa.Opc.NOR]

/-- Executor opcodes of the rows whose step theorem holds for every instruction with the
opcode: branches, jumps, loads, stores and the rows of `AluRows`. -/
def otherRows : List ℕ :=
  [Isa.Opc.BEQ, Isa.Opc.BNE, Isa.Opc.BLTZ, Isa.Opc.BGEZ, Isa.Opc.BLEZ, Isa.Opc.BGTZ,
    Isa.Opc.Jump, Isa.Opc.Jumpi, Isa.Opc.JumpDirect, Isa.Opc.LW, Isa.Opc.LL, Isa.Opc.LB,
    Isa.Opc.LBU, Isa.Opc.LH, Isa.Opc.LHU, Isa.Opc.LWL, Isa.Opc.LWR, Isa.Opc.SW, Isa.Opc.SC,
    Isa.Opc.SB, Isa.Opc.SH, Isa.Opc.SWL, Isa.Opc.SWR, Isa.Opc.MUL, Isa.Opc.MULT, Isa.Opc.MULTU,
    Isa.Opc.DIV, Isa.Opc.DIVU, Isa.Opc.MNE, Isa.Opc.MEQ, Isa.Opc.WSBH, Isa.Opc.CLZ, Isa.Opc.CLO,
    Isa.Opc.SEXT, Isa.Opc.EXT, Isa.Opc.INS, Isa.Opc.MADD, Isa.Opc.MADDU, Isa.Opc.MSUB,
    Isa.Opc.MSUBU, Isa.Opc.TEQ]

/-- The executor form of every instruction is a register form with the opcode of a register
row, an immediate form with the opcode of an immediate row, or has the opcode of another row. -/
theorem covered (i : Isa.Insn) :
    ((Isa.toInternal i).immC = false ∧ (Isa.toInternal i).opcode ∈ registerRows) ∨
    ((Isa.toInternal i).immC = true ∧ (Isa.toInternal i).opcode ∈ immediateOps) ∨
    (Isa.toInternal i).opcode ∈ otherRows := by
  cases i <;> simp only [Isa.toInternal] <;> decide

end ZirenDet.Step
