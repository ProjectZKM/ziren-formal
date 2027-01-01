import Projects.Ziren.ZkmCoreMachine.Step.Fetch

/-! One row of a register-form ALU chip against one step of the ISA model. -/

namespace ZirenDet.Step
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes)

/-- Executor opcodes whose register form writes `alu op` of two registers to a third. -/
def registerOps : List ℕ :=
  [Isa.Opc.ADD, Isa.Opc.SUB, Isa.Opc.MUL, Isa.Opc.SLL, Isa.Opc.SRL, Isa.Opc.SRA, Isa.Opc.ROR,
    Isa.Opc.SLT, Isa.Opc.SLTU, Isa.Opc.AND, Isa.Opc.OR, Isa.Opc.XOR, Isa.Opc.NOR]

theorem registerOps_lt : ∀ op ∈ registerOps, op < 64 := by decide

/-- An instruction with one of these opcodes and a register as third operand names three
general registers, and the ISA model writes `alu` of the second and third to the first. -/
theorem register_form (i : Isa.Insn) {op : ℕ} (ho : (Isa.toInternal i).opcode = op)
    (hc : (Isa.toInternal i).immC = false) (hop : op ∈ registerOps) :
    ∃ rd rs rt : Fin 32, Isa.toInternal i = ⟨op, rd, rs, rt, false, false⟩ ∧
      ∀ s, Isa.exec s i = Isa.State.setReg { s with pc := s.nextPc, nextPc := s.nextPc + 4 } rd
        (Isa.alu op (s.reg rs) (s.reg rt)) := by
  subst ho
  cases i <;> first
    | (exfalso; revert hc; simp only [Isa.toInternal]; first | done | decide)
    | (exfalso; revert hop; simp only [Isa.toInternal]; first | done | decide)
    | exact ⟨_, _, _, rfl, fun _ => rfl⟩

theorem register_fin (s : Isa.State) (r : Fin 32) : register s r.val = s.reg r := by
  simp [register]

theorem reg_written (s : Isa.State) (rd : Fin 32) (v : Isa.W) :
    (s.setReg rd v).reg rd = if rd = 0 then 0 else v := by
  by_cases h : rd = 0 <;> simp [Isa.State.setReg, Isa.State.reg, h]

/-- A write changes one register. -/
theorem register_kept (s : Isa.State) (rd : Fin 32) (v : Isa.W) {n : ℕ} (h : n ≠ rd.val) :
    register (s.setReg rd v) n = register s n := by
  by_cases h0 : rd = 0
  · simp [Isa.State.setReg, h0]
  · by_cases hn : n < 32
    · have other : (⟨n, hn⟩ : Fin 32) ≠ rd := fun e => h (by rw [← e])
      simp [register, hn, Isa.State.setReg, Isa.State.reg, h0, other]
    · simp [register, hn, Isa.State.setReg, h0]

theorem setReg_fields (s : Isa.State) (rd : Fin 32) (v : Isa.W) :
    (s.setReg rd v).pc = s.pc ∧ (s.setReg rd v).nextPc = s.nextPc ∧
      (s.setReg rd v).mem = s.mem ∧ (s.setReg rd v).trapped = s.trapped := by
  unfold Isa.State.setReg
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A row with the interactions of the register frame performs the step of the instruction at
its program counter. The row theorem of the chip supplies the written value. -/
theorem register_row {p : Isa.Program} {T : List (List F)} {s s' : Isa.State}
    (ctx : Context p T s s') {op : ℕ} (hop : op ∈ registerOps)
    {fetch recv send : List F} {sends receives : List (F × List F)}
    (lookup : fetch ∈ T) (state : At s recv) (regs : ∀ m ∈ sends, Holds s m)
    {pc next o opa opb opc z sh t t' tb tc ta tb' tc' ta' : F} {b c old a : List F}
    (hf : fetch = [pc, o, opa, opb, 0, 0, 0, opc, 0, 0, 0, z, 0, 0]) (ho : o = (op : F))
    (hr : recv = [sh, t, pc, next]) (hs : send = [sh, t', next, 4 + next])
    (hms : sends = [(1, sh :: tb :: opb :: b), (1, sh :: tc :: opc :: c),
      (1, sh :: ta :: opa :: old)])
    (hmr : receives = [(1, sh :: tb' :: opb :: b), (1, sh :: tc' :: opc :: c),
      (1, sh :: ta' :: opa :: a)])
    (ha : z = 0 ∨ z = 1 →
      Encodes a (if z = 0 then Isa.alu op (toWord b) (toWord c) else 0)) :
    RegisterStep p s s' op send sends receives := by
  subst hf ho hr hs hms hmr
  obtain ⟨sh', t0, pc', next', eq, hpc, hnext⟩ := state
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨word, j, hword, enc, dec⟩ := fetch_word ctx.table ctx.small lookup hpc ctx.start
  obtain ⟨word', i, hword', hi, rfl⟩ := stepped ctx.step
  obtain rfl : word = word' := Option.some.inj (hword.symm.trans hword')
  obtain rfl := dec i hi
  obtain ⟨hopc, hA, hB, hC, -, hz, -, hfc⟩ := encode_fields enc
  have same : (Isa.toInternal i).opcode = op :=
    natCast_inj (by have := opcode_lt i; omega) (by have := registerOps_lt op hop; omega) hopc.symm
  obtain ⟨rd, rs, rt, form, exec⟩ := register_form i same (flag_zero.mp hfc.symm) hop
  have eA : (Isa.toInternal i).opA = rd.val := congrArg Isa.Internal.opA form
  have eB : (Isa.toInternal i).opB = rs.val := congrArg Isa.Internal.opB form
  have eC : (Isa.toInternal i).opC = rt.val := congrArg Isa.Internal.opC form
  have hrs := rs.isLt
  have hrt := rt.isLt
  rw [eA] at hA hz
  rw [eB, Nat.mod_eq_of_lt (by omega)] at hB
  rw [eC, Nat.mod_eq_of_lt (by omega)] at hC
  subst hA hB hC
  have rb := regs _ List.mem_cons_self rfl _ _ _ _ rfl rs.val (by omega) rfl
  have rc := regs _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl _ _ _ _ rfl rt.val (by omega) rfl
  rw [register_fin] at rb rc
  have zero : z = 0 ↔ rd ≠ 0 := by
    rw [hz]
    by_cases h0 : rd = 0
    · subst h0
      simp [flag]
    · have : rd.val ≠ 0 := fun h => h0 (Fin.ext h)
      simp [flag, this, h0]
  have val := ha (hz ▸ flag_bit _)
  rw [rb.2, rc.2] at val
  rw [exec]
  obtain ⟨epc, enext, emem, etrap⟩ := setReg_fields
    { s with pc := s.nextPc, nextPc := s.nextPc + 4 } rd (Isa.alu op (s.reg rs) (s.reg rt))
  refine ⟨⟨_, _, _, _, rfl, ?_, ?_⟩, word, i, rd, rs, rt, hword, hi, form,
    ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, ?_⟩, ?_, emem, etrap⟩
  · rw [epc]
    exact hnext
  · rw [enext]
    exact next_val hnext ctx.room
  · rw [register_fin, reg_written]
    by_cases h0 : rd = 0
    · rw [ite_eq_left h0]
      rwa [ite_eq_right (fun h => zero.mp h h0)] at val
    · rw [ite_eq_right h0]
      rwa [ite_eq_left (zero.mpr h0)] at val
  · intro n _ hn
    exact register_kept _ rd _ hn

end ZirenDet.Step
