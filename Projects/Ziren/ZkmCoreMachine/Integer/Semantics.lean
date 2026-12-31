import Projects.Ziren.ZkmCoreMachine.Integer.BitField

/-! The row results are those of the pinned executable ISA. Each theorem names the state that
`Isa.exec` produces for the decoded instructions of one chip. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Isa (State exec alu sext16 zext16 boff)

/-- The register written by an instruction, with the convention for register zero. -/
private theorem written (s : State) (r : Fin 32) (v : Isa.W) :
    (s.setReg r v).reg r = if r = 0 then 0 else v := by
  unfold State.setReg State.reg
  split
  · rfl
  · simp [*]

/-- Immediate forms. The decoder extends arithmetic and comparison immediates by their sign and
bitwise immediates by zeros. LUI adds the shifted immediate to register zero. -/
theorem immediate_exec (s : State) (rt rs : Fin 32) (i : BitVec 16) :
    (exec s (.addi rt rs i)).reg rt = (if rt = 0 then 0 else alu Isa.Opc.ADD (s.reg rs) (sext16 i))
      ∧
    (exec s (.addiu rt rs i)).reg rt = (if rt = 0 then 0 else alu Isa.Opc.ADD (s.reg rs) (sext16
      i)) ∧
    (exec s (.andi rt rs i)).reg rt = (if rt = 0 then 0 else alu Isa.Opc.AND (s.reg rs) (zext16 i))
      ∧
    (exec s (.ori rt rs i)).reg rt = (if rt = 0 then 0 else alu Isa.Opc.OR (s.reg rs) (zext16 i)) ∧
    (exec s (.xori rt rs i)).reg rt = (if rt = 0 then 0 else alu Isa.Opc.XOR (s.reg rs) (zext16 i))
      ∧
    (exec s (.slti rt rs i)).reg rt = (if rt = 0 then 0 else alu Isa.Opc.SLT (s.reg rs) (sext16 i))
      ∧
    (exec s (.sltiu rt rs i)).reg rt = (if rt = 0 then 0 else alu Isa.Opc.SLTU (s.reg rs) (sext16
      i)) ∧
    (exec s (.lui rt i)).reg rt = (if rt = 0 then 0 else alu Isa.Opc.ADD 0 (zext16 i <<< 16)) := by
  refine ⟨written _ _ _, written _ _ _, written _ _ _, written _ _ _, written _ _ _,
    written _ _ _, written _ _ _, ?_⟩
  rw [show alu Isa.Opc.ADD 0 (zext16 i <<< 16) = zext16 i <<< 16 from BitVec.zero_add _]
  exact written _ _ _

/-- Shifts by an immediate and by a register. -/
theorem shift_exec (s : State) (rd rt rs : Fin 32) (sa : BitVec 5) :
    (exec s (.sll rd rt sa)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.SLL (s.reg rt)
      (sa.zeroExtend 32)) ∧
    (exec s (.srl rd rt sa)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.SRL (s.reg rt)
      (sa.zeroExtend 32)) ∧
    (exec s (.sra rd rt sa)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.SRA (s.reg rt)
      (sa.zeroExtend 32)) ∧
    (exec s (.rotr rd rt sa)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.ROR (s.reg rt)
      (sa.zeroExtend 32)) ∧
    (exec s (.srlv rd rt rs)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.SRL (s.reg rt) (s.reg
      rs)) ∧
    (exec s (.srav rd rt rs)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.SRA (s.reg rt) (s.reg
      rs)) ∧
    (exec s (.rotrv rd rt rs)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.ROR (s.reg rt) (s.reg
      rs)) :=
  ⟨written _ _ _, written _ _ _, written _ _ _, written _ _ _, written _ _ _, written _ _ _,
    written _ _ _⟩

/-- Shifts as integer operations. The amount is the second operand modulo 32. -/
theorem shift_values (b c : Isa.W) :
    (alu Isa.Opc.SRL b c).toNat = b.toNat / 2 ^ (c.toNat % 32) ∧
    (alu Isa.Opc.SRA b c).toInt = b.toInt / 2 ^ (c.toNat % 32) ∧
    ∀ i < 32, (alu Isa.Opc.ROR b c).getLsbD i = b.getLsbD ((i + c.toNat % 32) % 32) := by
  have amount : (c.extractLsb' 0 5).toNat = c.toNat % 32 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have lt : c.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [show alu Isa.Opc.SRL b c = b >>> (c.extractLsb' 0 5).toNat from rfl, amount,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · rw [show alu Isa.Opc.SRA b c = b.sshiftRight (c.extractLsb' 0 5).toNat from rfl, amount,
      BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    norm_cast
  · rw [show alu Isa.Opc.ROR b c = b.rotateRight (c.extractLsb' 0 5).toNat from rfl, amount,
      BitVec.getLsbD_rotateRight_of_lt lt]
    split
    · congr 1
      omega
    · simp only [hi, decide_true, Bool.true_and]
      congr 1
      omega

/-- Counting, conditional moves, byte reordering and sign extension. -/
theorem unary_exec (s : State) (rd rs rt : Fin 32) :
    (exec s (.clz rd rs)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.CLZ (s.reg rs) 0) ∧
    (exec s (.clo rd rs)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.CLO (s.reg rs) 0) ∧
    (exec s (.wsbh rd rt)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.WSBH (s.reg rt) 0) ∧
    (exec s (.seb rd rt)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.SEXT (s.reg rt) 0) ∧
    (exec s (.seh rd rt)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.SEXT (s.reg rt) 1) ∧
    (exec s (.movn rd rs rt)).reg rd =
      (if rd = 0 then 0 else if s.reg rt ≠ 0 then s.reg rs else s.reg rd) ∧
    (exec s (.movz rd rs rt)).reg rd =
      (if rd = 0 then 0 else if s.reg rt = 0 then s.reg rs else s.reg rd) := by
  refine ⟨written _ _ _, written _ _ _, written _ _ _, written _ _ _, written _ _ _, ?_, ?_⟩
  · have e : exec s (.movn rd rs rt) = if s.reg rt != 0 then
        ({ s with pc := s.nextPc, nextPc := s.nextPc + 4 } : State).setReg rd (s.reg rs)
      else { s with pc := s.nextPc, nextPc := s.nextPc + 4 } := rfl
    rw [e]
    by_cases h : s.reg rt = 0
    · rw [ite_eq_right (by simpa using h), ite_eq_right (show ¬ s.reg rt ≠ 0 from fun c => c h)]
      by_cases z : rd = 0 <;> simp [z, State.reg]
    · rw [ite_eq_left (by simpa using h), written, ite_eq_left (show s.reg rt ≠ 0 from h)]
  · have e : exec s (.movz rd rs rt) = if s.reg rt == 0 then
        ({ s with pc := s.nextPc, nextPc := s.nextPc + 4 } : State).setReg rd (s.reg rs)
      else { s with pc := s.nextPc, nextPc := s.nextPc + 4 } := rfl
    rw [e]
    by_cases h : s.reg rt = 0
    · rw [ite_eq_left (by simpa using h), written, ite_eq_left h]
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]
      by_cases z : rd = 0 <;> simp [z, State.reg]

/-- A leading zero count of 32 for zero, and otherwise the distance of the highest set bit from
the top. CLO counts the zeros of the complement. -/
theorem count_values (x : Isa.W) :
    alu Isa.Opc.CLZ 0 0 = 32 ∧
    (x ≠ 0 → (alu Isa.Opc.CLZ x 0).toNat = 31 - Nat.log2 x.toNat ∧
      2 ^ Nat.log2 x.toNat ≤ x.toNat ∧ x.toNat < 2 ^ (Nat.log2 x.toNat + 1)) ∧
    alu Isa.Opc.CLO x 0 = alu Isa.Opc.CLZ (~~~x) 0 := by
  have clz (y : Isa.W) : alu Isa.Opc.CLZ y 0 = Isa.clz32 y := rfl
  have clo : alu Isa.Opc.CLO x 0 = Isa.clo32 x := rfl
  rw [clz, clz, clz, clo]
  refine ⟨by decide, fun h => ?_, rfl⟩
  have pos : x.toNat ≠ 0 := fun z => h (BitVec.eq_of_toNat_eq z)
  obtain ⟨low, high⟩ := (Nat.log2_eq_iff pos).mp rfl
  refine ⟨?_, low, high⟩
  rw [Isa.clz32]
  simp only [pos, ite_false, BitVec.toNat_ofNat]
  omega

/-- Products. MUL leaves HI and LO, MULT and MULTU write them. -/
theorem product_exec (s : State) (rd rs rt : Fin 32) :
    (exec s (.mul rd rs rt)).reg rd = (if rd = 0 then 0 else alu Isa.Opc.MUL (s.reg rt) (s.reg rs))
      ∧
    (exec s (.mult rs rt)).lo = (Isa.mul64s (s.reg rs) (s.reg rt)).extractLsb' 0 32 ∧
    (exec s (.mult rs rt)).hi = (Isa.mul64s (s.reg rs) (s.reg rt)).extractLsb' 32 32 ∧
    (exec s (.multu rs rt)).lo = (Isa.mul64u (s.reg rs) (s.reg rt)).extractLsb' 0 32 ∧
    (exec s (.multu rs rt)).hi = (Isa.mul64u (s.reg rs) (s.reg rt)).extractLsb' 32 32 :=
  ⟨written _ _ _, rfl, rfl, rfl, rfl⟩

/-- The decoder exchanges the factors of a product. -/
theorem product_comm (b c : Isa.W) :
    Isa.mul64s b c = Isa.mul64s c b ∧ Isa.mul64u b c = Isa.mul64u c b :=
  ⟨BitVec.mul_comm _ _, BitVec.mul_comm _ _⟩

/-- Quotients go to LO and remainders to HI. -/
theorem division_exec (s : State) (rs rt : Fin 32) :
    (exec s (.div rs rt)).lo = (s.reg rs).sdiv (s.reg rt) ∧
    (exec s (.div rs rt)).hi = (s.reg rs).srem (s.reg rt) ∧
    (exec s (.divu rs rt)).lo = (s.reg rs).udiv (s.reg rt) ∧
    (exec s (.divu rs rt)).hi = (s.reg rs).umod (s.reg rt) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Signed division truncates toward zero, the remainder takes the sign of the dividend, and the
quotient of the least word by minus one wraps to the least word with remainder zero. -/
theorem division_values (b c : Isa.W) :
    (b.sdiv c).toInt = (b.toInt.tdiv c.toInt).bmod (2 ^ 32) ∧
    (b.srem c).toInt = b.toInt.tmod c.toInt ∧
    (b.udiv c).toNat = b.toNat / c.toNat ∧ (b.umod c).toNat = b.toNat % c.toNat ∧
    BitVec.sdiv 2147483648#32 4294967295#32 = 2147483648#32 ∧
    BitVec.srem 2147483648#32 4294967295#32 = 0#32 :=
  ⟨BitVec.toInt_sdiv _ _, BitVec.toInt_srem _ _, BitVec.toNat_udiv, BitVec.toNat_umod,
    by decide, by decide⟩

/-- The multiply-accumulate instructions update HI and LO as one 64-bit word. -/
theorem accumulate_exec (s : State) (rs rt : Fin 32) :
    ((exec s (.madd rs rt)).hi ++ (exec s (.madd rs rt)).lo =
      accumulator s.hi s.lo + Isa.mul64s (s.reg rs) (s.reg rt)) ∧
    ((exec s (.maddu rs rt)).hi ++ (exec s (.maddu rs rt)).lo =
      accumulator s.hi s.lo + Isa.mul64u (s.reg rs) (s.reg rt)) ∧
    ((exec s (.msub rs rt)).hi ++ (exec s (.msub rs rt)).lo =
      accumulator s.hi s.lo - Isa.mul64s (s.reg rs) (s.reg rt)) ∧
    ((exec s (.msubu rs rt)).hi ++ (exec s (.msubu rs rt)).lo =
      accumulator s.hi s.lo - Isa.mul64u (s.reg rs) (s.reg rt)) := by
  have join (v : BitVec 64) : v.extractLsb' 32 32 ++ v.extractLsb' 0 32 = v := by
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq,
      BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.shiftRight_eq_div_pow]
    omega
  exact ⟨join _, join _, join _, join _⟩

/-- Field extraction and insertion with the decoded positions. -/
theorem field_exec (s : State) (rt rs : Fin 32) (m l : BitVec 5) :
    (exec s (.ext rt rs m l)).reg rt =
      (if rt = 0 then 0 else extField (s.reg rs) m.toNat l.toNat) ∧
    (exec s (.ins rt rs m l)).reg rt =
      (if rt = 0 then 0 else insField (s.reg rt) (s.reg rs) m.toNat l.toNat) :=
  ⟨written _ _ _, written _ _ _⟩

private theorem branch_next (s : State) {c : Bool} {p : Prop} [Decidable p] (h : c = true ↔ p)
    (t : Isa.W) : (if c then ({ s with pc := s.nextPc, nextPc := t } : State)
      else { s with pc := s.nextPc, nextPc := s.nextPc + 4 }).nextPc =
      if p then t else s.nextPc + 4 := by
  by_cases q : p
  · rw [ite_eq_left (h.mpr q), ite_eq_left q]
  · rw [ite_eq_right (fun x => q (h.mp x)), ite_eq_right q]

/-- Branches replace the address after the delay slot. TEQ traps on equal operands. -/
theorem branch_exec (s : State) (rs rt : Fin 32) (o : BitVec 16) :
    ((exec s (.beq rs rt o)).nextPc = if s.reg rs = s.reg rt then s.pc + 4 + boff o else s.nextPc +
      4) ∧
    ((exec s (.bne rs rt o)).nextPc = if s.reg rs ≠ s.reg rt then s.pc + 4 + boff o else s.nextPc +
      4) ∧
    ((exec s (.bltz rs o)).nextPc = if (s.reg rs).toInt < 0 then s.pc + 4 + boff o else s.nextPc +
      4) ∧
    ((exec s (.bgez rs o)).nextPc = if 0 ≤ (s.reg rs).toInt then s.pc + 4 + boff o else s.nextPc +
      4) ∧
    ((exec s (.blez rs o)).nextPc = if (s.reg rs).toInt ≤ 0 then s.pc + 4 + boff o else s.nextPc +
      4) ∧
    ((exec s (.bgtz rs o)).nextPc = if 0 < (s.reg rs).toInt then s.pc + 4 + boff o else s.nextPc +
      4) ∧
    ((exec s (.teq rs rt)).trapped = if s.reg rs = s.reg rt then true else s.trapped) := by
  have sign (x : Isa.W) : x.msb = true ↔ x.toInt < 0 := by
    have := (signed_split x).2.2.2.2.2
    unfold negative at this
    cases h : x.msb <;> simp [h] at this ⊢ <;> exact this
  have zero (x : Isa.W) : x = 0 ↔ x.toInt = 0 := toInt_zero_iff x
  refine ⟨branch_next s beq_iff_eq _, branch_next s bne_iff_ne _, branch_next s (sign _) _,
    branch_next s ?_ _, branch_next s ?_ _, branch_next s ?_ _, ?_⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, sign, not_lt]
  · rw [Bool.or_eq_true, sign, beq_iff_eq, zero]
    omega
  · rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, sign, bne_iff_ne, ne_eq, zero]
    omega
  · by_cases h : s.reg rs = s.reg rt <;> simp [exec, h]

end ZirenDet.Bridge.Integer
