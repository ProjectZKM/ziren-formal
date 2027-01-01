import Projects.Ziren.ZkmCoreMachine.Step.Register

/-! One row of an immediate-form ALU chip against one step of the ISA model. -/

namespace ZirenDet.Step
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes encodes_limbs toNat_word num)

/-- Executor opcodes whose immediate form writes `alu op` of a register and the immediate. -/
def immediateOps : List ℕ :=
  [Isa.Opc.ADD, Isa.Opc.SLL, Isa.Opc.SRL, Isa.Opc.SRA, Isa.Opc.ROR, Isa.Opc.SLT, Isa.Opc.SLTU,
    Isa.Opc.AND, Isa.Opc.OR, Isa.Opc.XOR]

theorem immediateOps_lt : ∀ op ∈ immediateOps, op < 64 := by decide

/-- The limbs of the table are canonical bytes of the operand. -/
theorem limbs_encodes (n : ℕ) : Encodes (limbs n) (BitVec.ofNat 32 n) := by
  have v : ∀ m : ℕ, ((m % 256 : ℕ) : F).val = m % 256 := fun m =>
    ZMod.val_natCast_of_lt (show m % 256 < 2130706433 by omega)
  have le : ∀ m : ℕ, ((m % 256 : ℕ) : F).val ≤ 255 := fun m => by rw [v]; omega
  apply encodes_limbs (le _) (le _) (le _) (le _)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_word (le _) (le _) (le _) (le _)]
  simp only [num, v, BitVec.toNat_ofNat]
  omega

theorem regIdx_lt (r : Fin 32) : Isa.regIdx r < 34 := by
  have := r.isLt
  unfold Isa.regIdx
  omega

theorem write_idx (s : Isa.State) (r : Fin 32) (v : Isa.W) :
    write s (Isa.regIdx r) v = s.setReg r v := by
  simp [write, Isa.regIdx]

theorem register_idx (s : Isa.State) (r : Fin 32) : register s (Isa.regIdx r) = s.reg r :=
  register_fin s r

theorem register_zero (s : Isa.State) : register s 0 = 0 := by
  simp [register, Isa.State.reg]

theorem register_lo (s : Isa.State) : register s 32 = s.lo := by
  simp [register]

theorem register_hi (s : Isa.State) : register s 33 = s.hi := by
  simp [register]

theorem write_zero (s : Isa.State) (v : Isa.W) : write s 0 v = s := by
  simp [write, Isa.State.setReg]

theorem write_lo (s : Isa.State) (v : Isa.W) : write s 32 v = { s with lo := v } := by
  simp [write]

theorem write_hi (s : Isa.State) (v : Isa.W) : write s 33 v = { s with hi := v } := by
  simp [write]

theorem add_zero_left (x : Isa.W) : Isa.alu Isa.Opc.ADD 0 x = x := by
  simp [Isa.alu]

/-- An instruction with one of these opcodes and an immediate third operand reads one register
and writes `alu` of it and the immediate to another. The registers may be LO or HI. -/
theorem immediate_form (i : Isa.Insn) {op : ℕ} (ho : (Isa.toInternal i).opcode = op)
    (hc : (Isa.toInternal i).immC = true) (hop : op ∈ immediateOps) :
    (Isa.toInternal i).immB = false ∧ (Isa.toInternal i).opA < 34 ∧
      (Isa.toInternal i).opB < 34 ∧
      ∀ s, Isa.exec s i = write { s with pc := s.nextPc, nextPc := s.nextPc + 4 }
        (Isa.toInternal i).opA
        (Isa.alu op (register s (Isa.toInternal i).opB) (BitVec.ofNat 32 (Isa.toInternal i).opC)) := by
  subst ho
  cases i <;> try (exfalso; revert hc; simp only [Isa.toInternal]; first | done | decide)
  all_goals try (exfalso; revert hop; simp only [Isa.toInternal]; first | done | decide)
  case lui rt imm =>
    refine ⟨rfl, regIdx_lt _, (by decide : (0 : ℕ) < 34), fun s => ?_⟩
    show Isa.State.setReg _ rt (Isa.zext16 imm <<< 16) = write _ (Isa.regIdx rt)
      (Isa.alu Isa.Opc.ADD (register s 0) (BitVec.ofNat 32 ((Isa.zext16 imm <<< 16).toNat)))
    rw [write_idx, register_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, add_zero_left]
  all_goals refine ⟨rfl, ?_, ?_, fun s => ?_⟩
  all_goals first
    | exact regIdx_lt _
    | exact (by decide : (0 : ℕ) < 34)
    | exact (by decide : (32 : ℕ) < 34)
    | exact (by decide : (33 : ℕ) < 34)
    | (simp [Isa.exec, Isa.toInternal, Isa.sextN, Isa.zext16, write_idx, register_idx,
        register_zero, register_lo, register_hi, write_zero, write_lo, write_hi]
       done)
    | simp [Isa.exec, Isa.toInternal, write_idx, register_idx, register_lo, register_hi,
        write_lo, write_hi, Isa.alu]

/-- The register that a write names holds the written value, and register zero holds zero. -/
theorem write_register (s : Isa.State) {n : ℕ} (v : Isa.W) (h : n < 34) :
    register (write s n v) n = if n = 0 then 0 else v := by
  by_cases h32 : n < 32
  · have e : write s n v = s.setReg ⟨n, h32⟩ v := by simp [write, h32]
    have z : ((⟨n, h32⟩ : Fin 32) = 0) ↔ n = 0 := by simp [Fin.ext_iff]
    rw [e, show register (s.setReg ⟨n, h32⟩ v) n = (s.setReg ⟨n, h32⟩ v).reg ⟨n, h32⟩ from
      register_fin _ ⟨n, h32⟩, reg_written]
    simp only [z]
  · have hn : n = 32 ∨ n = 33 := by omega
    rcases hn with rfl | rfl <;> simp [write, register]

/-- A write changes one register. -/
theorem write_kept (s : Isa.State) {n m : ℕ} (v : Isa.W) (h : m ≠ n) :
    register (write s n v) m = register s m := by
  by_cases h32 : n < 32
  · have e : write s n v = s.setReg ⟨n, h32⟩ v := by simp [write, h32]
    rw [e]
    exact register_kept s ⟨n, h32⟩ v h
  · by_cases h2 : n = 32
    · subst h2
      by_cases hm : m < 32 <;> simp [write, register, Isa.State.reg, hm, h]
    · by_cases h3 : n = 33
      · subst h3
        by_cases hm : m < 32 <;> by_cases hm2 : m = 32 <;>
          simp [write, register, Isa.State.reg, hm, hm2, h]
      · simp [write, h32, h2, h3]

theorem write_fields (s : Isa.State) (n : ℕ) (v : Isa.W) :
    (write s n v).pc = s.pc ∧ (write s n v).nextPc = s.nextPc ∧
      (write s n v).mem = s.mem ∧ (write s n v).trapped = s.trapped := by
  unfold write
  split
  · exact setReg_fields s _ v
  · split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A row with the interactions of the immediate frame performs the step of the instruction
at its program counter. The row theorem of the chip supplies the written value. -/
theorem immediate_row {p : Isa.Program} {T : List (List F)} {s s' : Isa.State}
    (ctx : Context p T s s') {op : ℕ} (hop : op ∈ immediateOps)
    {fetch recv send : List F} {sends receives : List (F × List F)}
    (lookup : fetch ∈ T) (state : At s recv) (regs : ∀ m ∈ sends, Holds s m)
    {pc next o opa opb c0 c1 c2 c3 z sh t t' tb ta tb' ta' : F} {b old a : List F}
    (hf : fetch = [pc, o, opa, opb, 0, 0, 0, c0, c1, c2, c3, z, 0, 1]) (ho : o = (op : F))
    (hr : recv = [sh, t, pc, next]) (hs : send = [sh, t', next, 4 + next])
    (hms : sends = [(1, sh :: tb :: opb :: b), (1, sh :: ta :: opa :: old)])
    (hmr : receives = [(1, sh :: tb' :: opb :: b), (1, sh :: ta' :: opa :: a)])
    (ha : (∀ v ∈ [c0, c1, c2, c3], v.val ≤ 255) →
      Encodes a (if z = 0 then Isa.alu op (toWord b) (toWord [c0, c1, c2, c3]) else 0)) :
    ImmediateStep p s s' op send sends receives := by
  subst hf ho hr hs hms hmr
  obtain ⟨sh', t0, pc', next', eq, hpc, hnext⟩ := state
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨word, j, hword, enc, dec⟩ := fetch_word ctx.table ctx.small lookup hpc ctx.start
  obtain ⟨word', i, hword', hi, rfl⟩ := stepped ctx.step
  obtain rfl : word = word' := Option.some.inj (hword.symm.trans hword')
  obtain rfl := dec i hi
  obtain ⟨hopc, hA, hB, -, hC, hz, -, hfc⟩ := encode_fields enc
  have same : (Isa.toInternal i).opcode = op :=
    natCast_inj (by have := opcode_lt i; omega) (by have := immediateOps_lt op hop; omega)
      hopc.symm
  have ic : (Isa.toInternal i).immC = true := flag_one.mp hfc.symm
  obtain ⟨ib, hra, hrb, exec⟩ := immediate_form i same ic hop
  rw [exec]
  generalize hj : Isa.toInternal i = j at *
  obtain ⟨jo, ja, jb, jc, jfb, jfc⟩ := j
  dsimp only at same ic ib hra hrb hA hB hC hz ⊢
  subst same ic ib
  rw [Nat.mod_eq_of_lt (show jb < 256 by omega)] at hB
  subst hA hB
  have rb := (regs _ List.mem_cons_self rfl _ _ _ _ rfl jb hrb rfl)
  have ce : Encodes [c0, c1, c2, c3] (BitVec.ofNat 32 jc) := by
    rw [hC]
    exact limbs_encodes jc
  have zero : z = 0 ↔ ja ≠ 0 := by
    rw [hz]
    by_cases h0 : ja = 0 <;> simp [flag, h0]
  have val := ha ce.1
  rw [rb.2, ce.2] at val
  obtain ⟨epc, enext, emem, etrap⟩ := write_fields
    { s with pc := s.nextPc, nextPc := s.nextPc + 4 } ja
    (Isa.alu jo (register s jb) (BitVec.ofNat 32 jc))
  refine ⟨⟨_, _, _, _, rfl, ?_, ?_⟩, word, i, ja, jb, jc, hword, hi, hj, hra, hrb,
    ⟨_, _, _, _, _, _, _, _, rfl, rfl, ?_⟩, ?_, emem, etrap⟩
  · rw [epc]
    exact hnext
  · rw [enext]
    exact next_val hnext ctx.room
  · rw [write_register _ _ hra]
    by_cases h0 : ja = 0
    · rw [ite_eq_left h0]
      rwa [ite_eq_right (fun h => zero.mp h h0)] at val
    · rw [ite_eq_right h0]
      rwa [ite_eq_left (zero.mpr h0)] at val
  · intro n _ hn
    exact write_kept _ _ hn

end ZirenDet.Step
