import Projects.Ziren.ZkmCoreMachine.Decode.Fields
import Mathlib.Tactic.IntervalCases

/-! `Instruction::decode_from` of the pinned executor on every 32-bit word, against the decoder
of the ISA model. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM zkm_decode
open Plonky3Lean.Lib

namespace ZirenDet.Decode

/-- The number of an opcode: its discriminant, which `Opcode::as_field` casts to a field
element. -/
def number (o : Opcode) : ℕ := (read_discriminant o : Std.U8).val

@[simp] theorem number_ADD : number .ADD = 0 := rfl
@[simp] theorem number_SUB : number .SUB = 1 := rfl
@[simp] theorem number_MUL : number .MUL = 2 := rfl
@[simp] theorem number_MULT : number .MULT = 3 := rfl
@[simp] theorem number_MULTU : number .MULTU = 4 := rfl
@[simp] theorem number_DIV : number .DIV = 5 := rfl
@[simp] theorem number_DIVU : number .DIVU = 6 := rfl
@[simp] theorem number_MOD : number .MOD = 7 := rfl
@[simp] theorem number_MODU : number .MODU = 8 := rfl
@[simp] theorem number_SLL : number .SLL = 9 := rfl
@[simp] theorem number_SRL : number .SRL = 10 := rfl
@[simp] theorem number_SRA : number .SRA = 11 := rfl
@[simp] theorem number_ROR : number .ROR = 12 := rfl
@[simp] theorem number_SLT : number .SLT = 13 := rfl
@[simp] theorem number_SLTU : number .SLTU = 14 := rfl
@[simp] theorem number_AND : number .AND = 15 := rfl
@[simp] theorem number_OR : number .OR = 16 := rfl
@[simp] theorem number_XOR : number .XOR = 17 := rfl
@[simp] theorem number_NOR : number .NOR = 18 := rfl
@[simp] theorem number_CLZ : number .CLZ = 19 := rfl
@[simp] theorem number_CLO : number .CLO = 20 := rfl
@[simp] theorem number_BEQ : number .BEQ = 21 := rfl
@[simp] theorem number_BGEZ : number .BGEZ = 22 := rfl
@[simp] theorem number_BGTZ : number .BGTZ = 23 := rfl
@[simp] theorem number_BLEZ : number .BLEZ = 24 := rfl
@[simp] theorem number_BLTZ : number .BLTZ = 25 := rfl
@[simp] theorem number_BNE : number .BNE = 26 := rfl
@[simp] theorem number_Jump : number .Jump = 27 := rfl
@[simp] theorem number_Jumpi : number .Jumpi = 28 := rfl
@[simp] theorem number_JumpDirect : number .JumpDirect = 29 := rfl
@[simp] theorem number_SYSCALL : number .SYSCALL = 30 := rfl
@[simp] theorem number_LB : number .LB = 31 := rfl
@[simp] theorem number_LBU : number .LBU = 32 := rfl
@[simp] theorem number_LH : number .LH = 33 := rfl
@[simp] theorem number_LHU : number .LHU = 34 := rfl
@[simp] theorem number_LW : number .LW = 35 := rfl
@[simp] theorem number_LWL : number .LWL = 36 := rfl
@[simp] theorem number_LWR : number .LWR = 37 := rfl
@[simp] theorem number_LL : number .LL = 38 := rfl
@[simp] theorem number_SB : number .SB = 39 := rfl
@[simp] theorem number_SH : number .SH = 40 := rfl
@[simp] theorem number_SW : number .SW = 41 := rfl
@[simp] theorem number_SWL : number .SWL = 42 := rfl
@[simp] theorem number_SWR : number .SWR = 43 := rfl
@[simp] theorem number_SC : number .SC = 44 := rfl
@[simp] theorem number_INS : number .INS = 45 := rfl
@[simp] theorem number_MADDU : number .MADDU = 46 := rfl
@[simp] theorem number_MSUBU : number .MSUBU = 47 := rfl
@[simp] theorem number_MADD : number .MADD = 48 := rfl
@[simp] theorem number_MSUB : number .MSUB = 49 := rfl
@[simp] theorem number_MEQ : number .MEQ = 50 := rfl
@[simp] theorem number_MNE : number .MNE = 51 := rfl
@[simp] theorem number_WSBH : number .WSBH = 52 := rfl
@[simp] theorem number_EXT : number .EXT = 53 := rfl
@[simp] theorem number_TEQ : number .TEQ = 54 := rfl
@[simp] theorem number_SEXT : number .SEXT = 55 := rfl
@[simp] theorem number_UNIMPL : number .UNIMPL = 255 := rfl

/-- The slice function that casts an opcode as `Opcode::as_field` does returns its number. -/
theorem opcode_number_eq (o : Opcode) : ∃ x, opcode_number o = .ok x ∧ x.val = number o := by
  cases o <;> exact ⟨_, rfl, rfl⟩

/-- The fields of a decoded instruction that the Program table stores. -/
def internal (i : Instruction) : Isa.Internal :=
  ⟨number i.opcode, i.op_a.val, i.op_b.val, i.op_c.val, i.imm_b, i.imm_c⟩

/-- What the executor stores for a word that it does not implement: opcode 255 with the word as
the third operand. -/
def unimplemented (w : Isa.W) : Isa.Internal := ⟨255, 0, 0, w.toNat, true, true⟩

/-- `SYSCALL`: SPECIAL with function 12. The ISA model has no system calls. -/
def Syscall (w : Isa.W) : Prop := fld w 26 6 = 0 ∧ fld w 0 6 = 12

/-- SPECIAL with the function of `DIV` or `DIVU` and 3 in the shift field. The executor decodes
its `MOD` or `MODU`, the ISA model `DIV` or `DIVU`. -/
def Modulo (w : Isa.W) : Prop := fld w 26 6 = 0 ∧ (fld w 0 6 = 26 ∨ fld w 0 6 = 27) ∧ fld w 6 5 = 3

/-- REGIMM with 17 in the `rt` field and a nonzero `rs` field. The ISA model decodes `BAL`, the
executor does not implement the word. -/
def LinkBranch (w : Isa.W) : Prop := fld w 26 6 = 1 ∧ fld w 16 5 = 17 ∧ fld w 21 5 ≠ 0

instance (w : Isa.W) : Decidable (Syscall w) := by unfold Syscall; infer_instance
instance (w : Isa.W) : Decidable (Modulo w) := by unfold Modulo; infer_instance
instance (w : Isa.W) : Decidable (LinkBranch w) := by unfold LinkBranch; infer_instance

/-- The executor form of a word in terms of the ISA model. -/
def expected (w : Isa.W) : Isa.Internal :=
  if Syscall w then ⟨30, 2, 4, 5, false, false⟩
  else if Modulo w then
    ⟨if fld w 0 6 = 26 then 7 else 8, fld w 11 5, fld w 21 5, fld w 16 5, false, false⟩
  else if LinkBranch w then unimplemented w
  else match Isa.decode w with
    | some i => Isa.toInternal i
    | none => unimplemented w

/-- One arm of the decoder: the instruction it returns has the expected fields. -/
local macro "arm" : tactic => `(tactic| (
  simp +decide only
  (try split_ifs) <;> refine ⟨_, rfl, ?_⟩ <;>
  simp [expected, Syscall, Modulo, LinkBranch, Isa.decode, field_eq, internal, unimplemented,
    Isa.toInternal, Isa.regIdx, reg_val, f8_val5, f32_val5, f32_val16, mk_val, sx_val, br_val,
    lu_val, jt_val, bf_val, sextN_eq, boffN_eq, upperN, targetN, shr5N, low16N, extract_val,
    Isa.Opc.ADD, Isa.Opc.SUB, Isa.Opc.MUL, Isa.Opc.MULT, Isa.Opc.MULTU, Isa.Opc.DIV, Isa.Opc.DIVU, Isa.Opc.SLL, Isa.Opc.SRL, Isa.Opc.SRA, Isa.Opc.ROR, Isa.Opc.SLT, Isa.Opc.SLTU, Isa.Opc.AND, Isa.Opc.OR, Isa.Opc.XOR, Isa.Opc.NOR, Isa.Opc.CLZ, Isa.Opc.CLO, Isa.Opc.BEQ, Isa.Opc.BGEZ, Isa.Opc.BGTZ, Isa.Opc.BLEZ, Isa.Opc.BLTZ, Isa.Opc.BNE, Isa.Opc.Jump, Isa.Opc.Jumpi, Isa.Opc.JumpDirect, Isa.Opc.LB, Isa.Opc.LBU, Isa.Opc.LH, Isa.Opc.LHU, Isa.Opc.LW, Isa.Opc.LWL, Isa.Opc.LWR, Isa.Opc.LL, Isa.Opc.SB, Isa.Opc.SH, Isa.Opc.SW, Isa.Opc.SWL, Isa.Opc.SWR, Isa.Opc.SC, Isa.Opc.INS, Isa.Opc.MADDU, Isa.Opc.MSUBU, Isa.Opc.MADD, Isa.Opc.MSUB, Isa.Opc.MEQ, Isa.Opc.MNE, Isa.Opc.WSBH, Isa.Opc.EXT, Isa.Opc.TEQ, Isa.Opc.SEXT, *] <;>
  omega))

/-- The arms of one major opcode that depend on the function field. -/
local macro "arms" w:ident : tactic => `(tactic| (
  simp +decide only
  obtain ⟨d, hf⟩ : ∃ d, fld $w 0 6 = d := ⟨_, rfl⟩
  have hd : d < 64 := hf ▸ fld_lt $w 0 6
  rw [f8_of_eq hf]
  interval_cases d <;> arm))

set_option maxHeartbeats 4000000 in
/-- On every word the decoder returns an instruction, and its fields are the expected ones. -/
theorem decode_from_eq (w : BitVec 32) :
    ∃ i, Instruction.decode_from ⟨w⟩ = .ok (.Ok i) ∧ internal i = expected w := by
  unfold Instruction.decode_from
  simp only [shr26, shr16, shr21, shr11, shr6, lift_eq, bind_ok, to_le_bytes_eq, leBytes_first,
    and_bv, bv_mk, byte5, func6, low16, low26, widen w 16 5, widen w 21 5, widen w 6 5,
    widen w 11 5, narrow w 16 5, narrow w 21 5, sign_extend_low, Instruction.new,
    Instruction.new_with_raw, branch_offset, upper, shl2, shl5, field_operand, is0, is1, is2, is3,
    is16, is17, is24, is31]
  obtain ⟨c, hc⟩ : ∃ c, fld w 26 6 = c := ⟨_, rfl⟩
  have hop : c < 64 := hc ▸ fld_lt w 26 6
  have shifted : f8 (w >>> 26) 0 6 = f8 w 26 6 := by
    simp [f8, fld, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [shifted, f8_of_eq hc]
  clear shifted
  interval_cases c
  case «0» => arms w
  case «28» => arms w
  case «31» => arms w
  all_goals arm

/-- The executor decodes the word `w` to an instruction with the fields `j`. -/
def Decodes (w : Isa.W) (j : Isa.Internal) : Prop :=
  ∃ i, Instruction.decode_from ⟨w⟩ = .ok (.Ok i) ∧ internal i = j

/-- The decoder is a total function: it fails on no word and returns the expected fields. -/
theorem decodes_iff (w : Isa.W) (j : Isa.Internal) : Decodes w j ↔ j = expected w := by
  obtain ⟨i, run, fields⟩ := decode_from_eq w
  constructor
  · rintro ⟨i', run', rfl⟩
    rw [run] at run'
    have e : i = i' := by simpa [RustM.ok.injEq] using run'
    exact e ▸ fields
  · rintro rfl
    exact ⟨i, run, fields⟩

/-- The ISA model decodes no system call. -/
theorem syscall_rejected {w : Isa.W} (h : Syscall w) : Isa.decode w = none := by
  simp [Isa.decode, field_eq, h.1, h.2]

/-- The ISA model decodes `DIV` or `DIVU` where the executor decodes `MOD` or `MODU`. -/
theorem modulo_decoded {w : Isa.W} (h : Modulo w) :
    Isa.decode w = some (if fld w 0 6 = 26 then .div (Isa.reg w 21) (Isa.reg w 16)
      else .divu (Isa.reg w 21) (Isa.reg w 16)) := by
  obtain ⟨op, fn | fn, -⟩ := h <;> simp [Isa.decode, field_eq, op, fn]

/-- The ISA model decodes `BAL` for any `rs` field. -/
theorem linkBranch_decoded {w : Isa.W} (h : LinkBranch w) :
    Isa.decode w = some (.bal (w.extractLsb' 0 16)) := by
  simp [Isa.decode, field_eq, h.1, h.2.1]

/-- Outside the two classes the executor form of a word that the ISA model decodes is
`Isa.toInternal` of the decoded instruction. -/
theorem expected_decoded {w : Isa.W} {i : Isa.Insn} (h : Isa.decode w = some i)
    (hm : ¬ Modulo w) (hl : ¬ LinkBranch w) : expected w = Isa.toInternal i := by
  have hs : ¬ Syscall w := fun s => by simp [syscall_rejected s] at h
  simp [expected, hs, hm, hl, h]

/-- A word that the ISA model rejects is a system call or is not implemented by the executor. -/
theorem expected_rejected {w : Isa.W} (h : Isa.decode w = none) (hs : ¬ Syscall w) :
    expected w = unimplemented w := by
  have hm : ¬ Modulo w := fun m => by simp [modulo_decoded m] at h
  have hl : ¬ LinkBranch w := fun l => by simp [linkBranch_decoded l] at h
  simp [expected, hs, hm, hl, h]

/-- The executor form of a word of the first class: `MOD` or `MODU` on three registers. -/
theorem expected_modulo {w : Isa.W} (m : Modulo w) :
    expected w =
      ⟨if fld w 0 6 = 26 then 7 else 8, fld w 11 5, fld w 21 5, fld w 16 5, false, false⟩ := by
  have hs : ¬ Syscall w := fun s => by
    have fn := s.2
    rcases m.2.1 with h | h <;> omega
  simp [expected, hs, m]

/-- The executor does not implement a word of the second class. -/
theorem expected_linkBranch {w : Isa.W} (l : LinkBranch w) : expected w = unimplemented w := by
  have op := l.1
  have hs : ¬ Syscall w := fun s => by have := s.1; omega
  have hm : ¬ Modulo w := fun m => by have := m.1; omega
  simp [expected, hs, hm, l]

/-- The two decoders agree on a word exactly if the ISA model decodes it and it is in neither
class. -/
theorem expected_eq_iff (w : Isa.W) :
    (Isa.decode w).map Isa.toInternal = some (expected w) ↔
      Isa.decode w ≠ none ∧ ¬ Modulo w ∧ ¬ LinkBranch w := by
  constructor
  · intro h
    refine ⟨fun n => by simp [n] at h, fun m => ?_, fun l => ?_⟩
    · rw [modulo_decoded m, expected_modulo m] at h
      obtain ⟨-, fn | fn, -⟩ := m <;>
        simp [Isa.toInternal, Isa.Opc.DIV, Isa.Opc.DIVU, fn] at h
    · rw [linkBranch_decoded l, expected_linkBranch l] at h
      simp [unimplemented, Isa.toInternal, Isa.Opc.JumpDirect] at h
  · rintro ⟨some, hm, hl⟩
    obtain ⟨i, h⟩ := Option.ne_none_iff_exists'.mp some
    rw [h, expected_decoded h hm hl]
    rfl

/-- The executor and the ISA model decode every word outside the two classes alike. -/
theorem decoder_agrees {w : Isa.W} {i : Isa.Insn} (h : Isa.decode w = some i)
    (hm : ¬ Modulo w) (hl : ¬ LinkBranch w) : Decodes w (Isa.toInternal i) :=
  (decodes_iff w _).mpr (expected_decoded h hm hl).symm

end ZirenDet.Decode
