import Projects.Ziren.ZkmCoreMachine.Step.Immediate
import Projects.Ziren.ZkmCoreMachine.Integer.Semantics

/-! One row of a multiply, divide, count, move, extend, bit-field, accumulate or trap chip against
one step of the ISA model. Such a row reads one or two registers, writes one register, and some
rows also read and write HI. -/

namespace ZirenDet.Step
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes)
open ZirenDet.Bridge.Integer (extField insField accumulator product_comm)

variable {p : Isa.Program} {T : List (List F)} {s s' : Isa.State}

/-- The state after a sequential instruction that leaves `v` in the register `a`, and `hv` in HI
when `hi` holds. Register zero stays zero. Memory, the trap flag and the other registers are
unchanged. -/
def Effect (s s' : Isa.State) (a : ℕ) (v : Isa.W) (hi : Bool) (hv : Isa.W) : Prop :=
  s'.pc = s.nextPc ∧ s'.nextPc = s.nextPc + 4 ∧ s'.mem = s.mem ∧ s'.trapped = s.trapped ∧
    register s' a = (if a = 0 then 0 else v) ∧ (hi = true → register s' 33 = hv) ∧
    ∀ n : ℕ, n < 34 → n ≠ a → (hi = true → n ≠ 33) → register s' n = register s n

/-- A write to a general register. -/
theorem effect_set (s : Isa.State) (rd : Fin 32) (v hv : Isa.W) :
    Effect s (Isa.State.setReg { s with pc := s.nextPc, nextPc := s.nextPc + 4 } rd v)
      (Isa.regIdx rd) v false hv := by
  obtain ⟨epc, enext, emem, etrap⟩ := setReg_fields
    { s with pc := s.nextPc, nextPc := s.nextPc + 4 } rd v
  refine ⟨epc, enext, emem, etrap, ?_, fun h => absurd h (by decide), fun n _ hn _ => ?_⟩
  · have z : (rd = 0) ↔ Isa.regIdx rd = 0 := ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
    rw [register_idx, reg_written]
    simp only [z]
  · exact register_kept _ rd v hn

/-- No write. The register `rd` keeps its value. -/
theorem effect_keep (s : Isa.State) (rd : Fin 32) (hv : Isa.W) :
    Effect s { s with pc := s.nextPc, nextPc := s.nextPc + 4 } (Isa.regIdx rd) (s.reg rd) false
      hv := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun h => absurd h (by decide), fun _ _ _ _ => rfl⟩
  show register s (Isa.regIdx rd) = _
  rw [register_idx]
  by_cases h0 : rd = 0
  · subst h0
    rfl
  · have : Isa.regIdx rd ≠ 0 := fun h => h0 (Fin.ext h)
    rw [ite_eq_right this]

/-- The state after a sequential instruction that writes LO and HI. -/
def both (s : Isa.State) (lo hi : Isa.W) : Isa.State :=
  { s with pc := s.nextPc, nextPc := s.nextPc + 4, lo := lo, hi := hi }

theorem effect_both (s : Isa.State) (lo hi : Isa.W) : Effect s (both s lo hi) 32 lo true hi := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [register, both], fun _ => by simp [register, both],
    fun n hn h32 h33 => ?_⟩
  have lt : n < 32 := by
    have := h33 rfl
    omega
  simp [register, both, lt, Isa.State.reg]

/-- Every instruction with the executor opcode `op` reads the register `opB` and, unless `imm`
holds, the register `opC`. With `imm` the third operand is an immediate that satisfies `pre`.
Where `ok` holds of the second operand, the third and the old value of `opA`, the ISA model
leaves `val` of them and of HI in `opA`, and `hval` in HI when `hi` holds. -/
def AluForm (op : ℕ) (hi imm : Bool) (pre : Isa.W → Prop) (ok : Isa.W → Isa.W → Isa.W → Prop)
    (val hval : Isa.W → Isa.W → Isa.W → Isa.W → Isa.W) : Prop :=
  ∀ i : Isa.Insn, (Isa.toInternal i).opcode = op →
    (Isa.toInternal i).opA < 34 ∧ (Isa.toInternal i).opB < 34 ∧
    (Isa.toInternal i).immB = false ∧ (Isa.toInternal i).immC = imm ∧
    (imm = false → (Isa.toInternal i).opC < 34) ∧
    (imm = true → pre (BitVec.ofNat 32 (Isa.toInternal i).opC)) ∧
    ∀ s : Isa.State,
      ok (register s (Isa.toInternal i).opB)
        (bif imm then BitVec.ofNat 32 (Isa.toInternal i).opC
          else register s (Isa.toInternal i).opC) (register s (Isa.toInternal i).opA) →
      Effect s (Isa.exec s i) (Isa.toInternal i).opA
        (val (register s (Isa.toInternal i).opB)
          (bif imm then BitVec.ofNat 32 (Isa.toInternal i).opC
            else register s (Isa.toInternal i).opC) (register s (Isa.toInternal i).opA) s.hi)
        hi
        (hval (register s (Isa.toInternal i).opB)
          (bif imm then BitVec.ofNat 32 (Isa.toInternal i).opC
            else register s (Isa.toInternal i).opC) (register s (Isa.toInternal i).opA) s.hi)

/-- No condition on the immediate. -/
abbrev free : Isa.W → Prop := fun _ => True

/-- No condition on the operands. -/
abbrev always : Isa.W → Isa.W → Isa.W → Prop := fun _ _ _ => True

/-- The HI value of an instruction that does not write HI. -/
abbrev unused : Isa.W → Isa.W → Isa.W → Isa.W → Isa.W := fun _ _ _ _ => 0

theorem mul_form :
    AluForm Isa.Opc.MUL false false free always (fun b c _ _ => Isa.alu Isa.Opc.MUL b c)
      unused := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case mul rd rs rt =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (Isa.State.setReg _ rd _) (Isa.regIdx rd)
      (Isa.alu Isa.Opc.MUL (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))) false _
    rw [register_idx, register_idx]
    exact effect_set s rd _ _

theorem mult_form :
    AluForm Isa.Opc.MULT true false free always
      (fun b c _ _ => (Isa.mul64s b c).extractLsb' 0 32)
      (fun b c _ _ => (Isa.mul64s b c).extractLsb' 32 32) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case mult rs rt =>
    refine ⟨(by decide : (32 : ℕ) < 34), regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (both s _ _) 32
      ((Isa.mul64s (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 0 32)
      true
      ((Isa.mul64s (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 32 32)
    rw [register_idx, register_idx, (product_comm (s.reg rt) (s.reg rs)).1]
    exact effect_both s _ _

theorem multu_form :
    AluForm Isa.Opc.MULTU true false free always
      (fun b c _ _ => (Isa.mul64u b c).extractLsb' 0 32)
      (fun b c _ _ => (Isa.mul64u b c).extractLsb' 32 32) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case multu rs rt =>
    refine ⟨(by decide : (32 : ℕ) < 34), regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (both s _ _) 32
      ((Isa.mul64u (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 0 32)
      true
      ((Isa.mul64u (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 32 32)
    rw [register_idx, register_idx, (product_comm (s.reg rt) (s.reg rs)).2]
    exact effect_both s _ _

theorem div_form :
    AluForm Isa.Opc.DIV true false free always (fun b c _ _ => b.sdiv c)
      (fun b c _ _ => b.srem c) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case div rs rt =>
    refine ⟨(by decide : (32 : ℕ) < 34), regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (both s _ _) 32
      ((register s (Isa.regIdx rs)).sdiv (register s (Isa.regIdx rt))) true
      ((register s (Isa.regIdx rs)).srem (register s (Isa.regIdx rt)))
    rw [register_idx, register_idx]
    exact effect_both s _ _

theorem divu_form :
    AluForm Isa.Opc.DIVU true false free always (fun b c _ _ => b.udiv c)
      (fun b c _ _ => b.umod c) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case divu rs rt =>
    refine ⟨(by decide : (32 : ℕ) < 34), regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (both s _ _) 32
      ((register s (Isa.regIdx rs)).udiv (register s (Isa.regIdx rt))) true
      ((register s (Isa.regIdx rs)).umod (register s (Isa.regIdx rt)))
    rw [register_idx, register_idx]
    exact effect_both s _ _

theorem madd_form :
    AluForm Isa.Opc.MADD true false free always
      (fun b c a h => (accumulator h a + Isa.mul64s b c).extractLsb' 0 32)
      (fun b c a h => (accumulator h a + Isa.mul64s b c).extractLsb' 32 32) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case madd rs rt =>
    refine ⟨(by decide : (32 : ℕ) < 34), regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (both s _ _) 32
      ((accumulator s.hi (register s 32) +
        Isa.mul64s (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 0 32)
      true
      ((accumulator s.hi (register s 32) +
        Isa.mul64s (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 32 32)
    rw [register_idx, register_idx, register_lo, (product_comm (s.reg rt) (s.reg rs)).1]
    exact effect_both s _ _

theorem maddu_form :
    AluForm Isa.Opc.MADDU true false free always
      (fun b c a h => (accumulator h a + Isa.mul64u b c).extractLsb' 0 32)
      (fun b c a h => (accumulator h a + Isa.mul64u b c).extractLsb' 32 32) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case maddu rs rt =>
    refine ⟨(by decide : (32 : ℕ) < 34), regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (both s _ _) 32
      ((accumulator s.hi (register s 32) +
        Isa.mul64u (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 0 32)
      true
      ((accumulator s.hi (register s 32) +
        Isa.mul64u (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 32 32)
    rw [register_idx, register_idx, register_lo, (product_comm (s.reg rt) (s.reg rs)).2]
    exact effect_both s _ _

theorem msub_form :
    AluForm Isa.Opc.MSUB true false free always
      (fun b c a h => (accumulator h a - Isa.mul64s b c).extractLsb' 0 32)
      (fun b c a h => (accumulator h a - Isa.mul64s b c).extractLsb' 32 32) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case msub rs rt =>
    refine ⟨(by decide : (32 : ℕ) < 34), regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (both s _ _) 32
      ((accumulator s.hi (register s 32) -
        Isa.mul64s (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 0 32)
      true
      ((accumulator s.hi (register s 32) -
        Isa.mul64s (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 32 32)
    rw [register_idx, register_idx, register_lo, (product_comm (s.reg rt) (s.reg rs)).1]
    exact effect_both s _ _

theorem msubu_form :
    AluForm Isa.Opc.MSUBU true false free always
      (fun b c a h => (accumulator h a - Isa.mul64u b c).extractLsb' 0 32)
      (fun b c a h => (accumulator h a - Isa.mul64u b c).extractLsb' 32 32) := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case msubu rs rt =>
    refine ⟨(by decide : (32 : ℕ) < 34), regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (both s _ _) 32
      ((accumulator s.hi (register s 32) -
        Isa.mul64u (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 0 32)
      true
      ((accumulator s.hi (register s 32) -
        Isa.mul64u (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))).extractLsb' 32 32)
    rw [register_idx, register_idx, register_lo, (product_comm (s.reg rt) (s.reg rs)).2]
    exact effect_both s _ _

theorem clz_form :
    AluForm Isa.Opc.CLZ false true free always (fun b _ _ _ => Isa.alu Isa.Opc.CLZ b 0) unused := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case clz rd rs =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun h => absurd h (by decide),
      fun _ => trivial, fun s _ => ?_⟩
    show Effect s (Isa.State.setReg _ rd _) (Isa.regIdx rd)
      (Isa.alu Isa.Opc.CLZ (register s (Isa.regIdx rs)) 0) false _
    rw [register_idx]
    exact effect_set s rd _ _

theorem clo_form :
    AluForm Isa.Opc.CLO false true free always (fun b _ _ _ => Isa.alu Isa.Opc.CLO b 0) unused := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case clo rd rs =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun h => absurd h (by decide),
      fun _ => trivial, fun s _ => ?_⟩
    show Effect s (Isa.State.setReg _ rd _) (Isa.regIdx rd)
      (Isa.alu Isa.Opc.CLO (register s (Isa.regIdx rs)) 0) false _
    rw [register_idx]
    exact effect_set s rd _ _

theorem wsbh_form :
    AluForm Isa.Opc.WSBH false true free always (fun b _ _ _ => Isa.alu Isa.Opc.WSBH b 0)
      unused := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case wsbh rd rt =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun h => absurd h (by decide),
      fun _ => trivial, fun s _ => ?_⟩
    show Effect s (Isa.State.setReg _ rd _) (Isa.regIdx rd)
      (Isa.alu Isa.Opc.WSBH (register s (Isa.regIdx rt)) 0) false _
    rw [register_idx]
    exact effect_set s rd _ _

/-- SEB has the immediate zero and SEH the immediate one. -/
theorem sext_form :
    AluForm Isa.Opc.SEXT false true (fun c => c = 0 ∨ c = 1) always
      (fun b c _ _ => Isa.alu Isa.Opc.SEXT b c) unused := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case seb rd rt =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun h => absurd h (by decide),
      fun _ => Or.inl rfl, fun s _ => ?_⟩
    show Effect s (Isa.State.setReg _ rd _) (Isa.regIdx rd)
      (Isa.alu Isa.Opc.SEXT (register s (Isa.regIdx rt)) 0) false _
    rw [register_idx]
    exact effect_set s rd _ _
  case seh rd rt =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun h => absurd h (by decide),
      fun _ => Or.inr rfl, fun s _ => ?_⟩
    show Effect s (Isa.State.setReg _ rd _) (Isa.regIdx rd)
      (Isa.alu Isa.Opc.SEXT (register s (Isa.regIdx rt)) 1) false _
    rw [register_idx]
    exact effect_set s rd _ _

/-- The immediate of a bit-field instruction holds two positions below 32. -/
theorem positions (m l : BitVec 5) :
    (BitVec.ofNat 32 (m.toNat * 32 + l.toNat)).toNat / 32 = m.toNat ∧
      (BitVec.ofNat 32 (m.toNat * 32 + l.toNat)).toNat % 32 = l.toNat := by
  have hm := m.isLt
  have hl := l.isLt
  rw [BitVec.toNat_ofNat]
  omega

theorem ext_form :
    AluForm Isa.Opc.EXT false true free always
      (fun b c _ _ => extField b (c.toNat / 32) (c.toNat % 32)) unused := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case ext rt rs m l =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun h => absurd h (by decide),
      fun _ => trivial, fun s _ => ?_⟩
    show Effect s (Isa.State.setReg _ rt _) (Isa.regIdx rt)
      (extField (register s (Isa.regIdx rs))
        ((BitVec.ofNat 32 (m.toNat * 32 + l.toNat)).toNat / 32)
        ((BitVec.ofNat 32 (m.toNat * 32 + l.toNat)).toNat % 32)) false _
    rw [register_idx, (positions m l).1, (positions m l).2]
    exact effect_set s rt _ _

theorem ins_form :
    AluForm Isa.Opc.INS false true free always
      (fun b c a _ => insField a b (c.toNat / 32) (c.toNat % 32)) unused := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case ins rt rs m l =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun h => absurd h (by decide),
      fun _ => trivial, fun s _ => ?_⟩
    show Effect s (Isa.State.setReg _ rt _) (Isa.regIdx rt)
      (insField (register s (Isa.regIdx rt)) (register s (Isa.regIdx rs))
        ((BitVec.ofNat 32 (m.toNat * 32 + l.toNat)).toNat / 32)
        ((BitVec.ofNat 32 (m.toNat * 32 + l.toNat)).toNat % 32)) false _
    rw [register_idx, register_idx, (positions m l).1, (positions m l).2]
    exact effect_set s rt _ _

theorem movn_form :
    AluForm Isa.Opc.MNE false false free always (fun b c a _ => if c ≠ 0 then b else a) unused := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case movn rd rs rt =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (if s.reg rt != 0 then
        Isa.State.setReg { s with pc := s.nextPc, nextPc := s.nextPc + 4 } rd (s.reg rs)
        else { s with pc := s.nextPc, nextPc := s.nextPc + 4 }) (Isa.regIdx rd)
      (if register s (Isa.regIdx rt) ≠ 0 then register s (Isa.regIdx rs)
        else register s (Isa.regIdx rd)) false _
    rw [register_idx, register_idx, register_idx]
    by_cases h : s.reg rt = 0
    · rw [ite_eq_right (by simpa using h), ite_eq_right (show ¬ s.reg rt ≠ 0 from fun c => c h)]
      exact effect_keep s rd _
    · rw [ite_eq_left (by simpa using h), ite_eq_left (show s.reg rt ≠ 0 from h)]
      exact effect_set s rd _ _

theorem movz_form :
    AluForm Isa.Opc.MEQ false false free always (fun b c a _ => if c = 0 then b else a) unused := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case movz rd rs rt =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun _ => regIdx_lt _,
      fun h => absurd h (by decide), fun s _ => ?_⟩
    show Effect s (if s.reg rt == 0 then
        Isa.State.setReg { s with pc := s.nextPc, nextPc := s.nextPc + 4 } rd (s.reg rs)
        else { s with pc := s.nextPc, nextPc := s.nextPc + 4 }) (Isa.regIdx rd)
      (if register s (Isa.regIdx rt) = 0 then register s (Isa.regIdx rs)
        else register s (Isa.regIdx rd)) false _
    rw [register_idx, register_idx, register_idx]
    by_cases h : s.reg rt = 0
    · rw [ite_eq_left (by simpa using h), ite_eq_left h]
      exact effect_set s rd _ _
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]
      exact effect_keep s rd _

/-- TEQ with different operands does not trap and writes nothing. -/
theorem teq_form :
    AluForm Isa.Opc.TEQ false true free (fun b _ a => a ≠ b) (fun _ _ a _ => a) unused := by
  intro i ho
  cases i <;> try (exfalso; revert ho; simp only [Isa.toInternal]; first | done | decide)
  case teq rs rt =>
    refine ⟨regIdx_lt _, regIdx_lt _, rfl, rfl, fun h => absurd h (by decide),
      fun _ => trivial, fun s ok => ?_⟩
    have ne : s.reg rs ≠ s.reg rt := by
      have h : register s (Isa.regIdx rs) ≠ register s (Isa.regIdx rt) := ok
      rwa [register_idx, register_idx] at h
    show Effect s (if s.reg rs == s.reg rt then { s with trapped := true }
        else { s with pc := s.nextPc, nextPc := s.nextPc + 4 }) (Isa.regIdx rs)
      (register s (Isa.regIdx rs)) false _
    rw [register_idx, ite_eq_right (by simpa using ne)]
    exact effect_keep s rs _

/-- A register operand of a row. The row returns the tuple that it consumed. The tuple is idle
when the operand is an immediate, and it names the register `r` otherwise. -/
def Operand (r : ℕ) (imm : Bool) (x y : F × List F) : Prop :=
  ∃ sh t t' a : F, ∃ v : List F, x = (1 - flag imm, sh :: t :: a :: v) ∧
    y = (1 - flag imm, sh :: t' :: a :: v) ∧ (imm = false → a = (r : F))

/-- The HI access of a row. A row that writes HI leaves the value that HI has in `s'`. The
tuples of any other row are idle. -/
def High (s' : Isa.State) (hi : Bool) (high high' : List (F × List F)) : Prop :=
  (hi = true → ∃ psh pt sh t : F, ∃ old new : List F, high = [(1, psh :: pt :: 33 :: old)] ∧
    high' = [(1, sh :: t :: 33 :: new)] ∧ Encodes new (register s' 33)) ∧
  (hi = false → (∀ x ∈ high, x.1 = 0) ∧ ∀ x ∈ high', x.1 = 0)

/-- The register accesses of a row of the instruction `j`. The row returns its operands
unchanged and leaves in `opA` the value that the register has in `s'`. -/
def AluAccesses (s' : Isa.State) (j : Isa.Internal) (hi : Bool)
    (sends receives : List (F × List F)) : Prop :=
  ∃ xb yb : F × List F, ∃ cs cs' high high' : List (F × List F), ∃ sh ta ta' : F,
    ∃ old a : List F,
    sends = xb :: cs ++ (1, sh :: ta :: (j.opA : F) :: old) :: high ∧
    receives = yb :: cs' ++ (1, sh :: ta' :: (j.opA : F) :: a) :: high' ∧
    Operand j.opB false xb yb ∧ List.Forall₂ (Operand j.opC j.immC) cs cs' ∧
    Encodes a (register s' j.opA) ∧ High s' hi high high'

/-- One row performs the step from `s` to `s'` of an instruction with the executor opcode `op`.
The word at `s.pc` decodes to an instruction with that opcode, the row reads and writes the
registers that the instruction names, it sends the program counters of `s'`, and `s'` differs
from `s` in the program counters, the register `opA` and, when `hi` holds, HI only. The ISA
model does not trap in this step. -/
def AluStep (p : Isa.Program) (s s' : Isa.State) (op : ℕ) (hi : Bool) (state : List F)
    (sends receives : List (F × List F)) : Prop :=
  At s' state ∧ ∃ word i, p.fetch s.pc = some word ∧ Isa.decode word = some i ∧
    (Isa.toInternal i).opcode = op ∧ (Isa.toInternal i).opA < 34 ∧
    (Isa.toInternal i).opB < 34 ∧
    ((Isa.toInternal i).immC = false → (Isa.toInternal i).opC < 34) ∧
    AluAccesses s' (Isa.toInternal i) hi sends receives ∧
    (∀ n : ℕ, n < 34 → n ≠ (Isa.toInternal i).opA → (hi = true → n ≠ 33) →
      register s' n = register s n) ∧
    s'.mem = s.mem ∧ s'.trapped = s.trapped

/-- The facts that a row with a fetched instruction, the program counters of `s` and the values
of its operands yields, before the shape of its Memory tuples is used. -/
theorem alu_core (ctx : Context p T s s') {op : ℕ} (lt : op < 64) {hi imm kept : Bool}
    {pre : Isa.W → Prop} {ok : Isa.W → Isa.W → Isa.W → Prop}
    {val hval : Isa.W → Isa.W → Isa.W → Isa.W → Isa.W} (form : AluForm op hi imm pre ok val hval)
    (hk : kept = true → ∀ b c a h, val b c a h = a)
    {fetch recv send : List F} (lookup : fetch ∈ T) (state : At s recv)
    {pc next o opa b0 b1 b2 b3 c0 c1 c2 c3 z fb fc sh t t' : F} {b c old a hold hnew : List F}
    (hf : fetch = [pc, o, opa, b0, b1, b2, b3, c0, c1, c2, c3, z, fb, fc]) (ho : o = (op : F))
    (hr : recv = [sh, t, pc, next]) (hs : send = [sh, t', next, 4 + next])
    (rb : fb = 0 → ∀ n : ℕ, n < 34 → b0 = (n : F) → Encodes b (register s n))
    (rc : imm = false → fc = 0 → ∀ n : ℕ, n < 34 → c0 = (n : F) → Encodes c (register s n))
    (ra : ∀ n : ℕ, n < 34 → opa = (n : F) → Encodes old (register s n))
    (rh : hi = true → Encodes hold (register s 33))
    (hrow : (z = 0 ∨ z = 1) → fb = 0 → fc = flag imm →
      (imm = true → (∀ v ∈ [c0, c1, c2, c3], v.val ≤ 255) ∧ pre (toWord [c0, c1, c2, c3])) →
      ok (toWord b) (bif imm then toWord [c0, c1, c2, c3] else toWord c) (toWord old) ∧
      (bif kept then a = old else ∀ h : Isa.W, (hi = true → toWord hold = h) →
        Encodes a (if z = 0 then
          val (toWord b) (bif imm then toWord [c0, c1, c2, c3] else toWord c) (toWord old) h
          else 0)) ∧
      (hi = true → Encodes hnew
        (hval (toWord b) (bif imm then toWord [c0, c1, c2, c3] else toWord c) (toWord old)
          (toWord hold)))) :
    At s' send ∧ ∃ word i, p.fetch s.pc = some word ∧ Isa.decode word = some i ∧
      (Isa.toInternal i).opcode = op ∧ (Isa.toInternal i).opA < 34 ∧
      (Isa.toInternal i).opB < 34 ∧
      ((Isa.toInternal i).immC = false → (Isa.toInternal i).opC < 34) ∧
      opa = ((Isa.toInternal i).opA : F) ∧ b0 = ((Isa.toInternal i).opB : F) ∧ fb = 0 ∧
      (Isa.toInternal i).immC = imm ∧ fc = flag imm ∧
      (imm = false → c0 = ((Isa.toInternal i).opC : F)) ∧
      Encodes a (register s' (Isa.toInternal i).opA) ∧
      (hi = true → Encodes hnew (register s' 33)) ∧
      (∀ n : ℕ, n < 34 → n ≠ (Isa.toInternal i).opA → (hi = true → n ≠ 33) →
        register s' n = register s n) ∧
      s'.mem = s.mem ∧ s'.trapped = s.trapped := by
  subst hf ho hr hs
  obtain ⟨sh', t0, pc', next', eq, hpc, hnext⟩ := state
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨word, j, hword, enc, dec⟩ := fetch_word ctx.table ctx.small lookup hpc ctx.start
  obtain ⟨word', i, hword', hi', rfl⟩ := stepped ctx.step
  obtain rfl : word = word' := Option.some.inj (hword.symm.trans hword')
  obtain rfl := dec i hi'
  obtain ⟨hopc, hA, hB, hC0, hC, hz, hfb, hfc⟩ := encode_fields enc
  have same : (Isa.toInternal i).opcode = op :=
    natCast_inj (by have := opcode_lt i; omega) (by omega) hopc.symm
  obtain ⟨la, lb, ib, ic, lc, hpre, eff⟩ := form i same
  generalize hj : Isa.toInternal i = j at *
  obtain ⟨jo, ja, jb, jc, jfb, jfc⟩ := j
  dsimp only at same ic ib la lb lc hpre eff hA hB hC0 hC hz hfb hfc ⊢
  have eff := eff s
  subst ib ic
  have fb0 : fb = 0 := hfb.trans (flag_zero.mpr rfl)
  rw [Nat.mod_eq_of_lt (show jb < 256 by omega)] at hB
  have rbv := rb fb0 jb lb hB
  have rav := ra ja la hA
  have ce : Encodes [c0, c1, c2, c3] (BitVec.ofNat 32 jc) := by
    rw [hC]
    exact limbs_encodes jc
  have third : (bif jfc then toWord [c0, c1, c2, c3] else toWord c) =
      (bif jfc then BitVec.ofNat 32 jc else register s jc) := by
    cases jfc
    · have small := lc rfl
      exact (rc rfl (hfc.trans (flag_zero.mpr rfl)) jc small
        (by rw [hC0, Nat.mod_eq_of_lt (by omega)])).2
    · exact ce.2
  have res := hrow (hz ▸ flag_bit _) fb0 hfc (fun h => ⟨ce.1, ce.2 ▸ hpre h⟩)
  rw [rbv.2, third, rav.2] at res
  obtain ⟨hok, hv, hh⟩ := res
  obtain ⟨epc, enext, emem, etrap, ereg, ehi, ekeep⟩ := eff hok
  have zero : z = 0 ↔ ja ≠ 0 := by
    rw [hz]
    by_cases h0 : ja = 0 <;> simp [flag, h0]
  refine ⟨⟨_, _, _, _, rfl, epc ▸ hnext, enext ▸ next_val hnext ctx.room⟩, word, i, hword, hi',
    ?_⟩
  rw [hj]
  refine ⟨same, la, lb, lc, hA, hB, fb0, rfl, hfc, fun h => ?_, ?_, fun h => ?_, ekeep, emem,
    etrap⟩
  · rw [hC0, Nat.mod_eq_of_lt (by have := lc h; omega)]
  · rw [ereg]
    cases kept
    · have out := hv s.hi (fun h => (rh h).2.trans (register_hi s))
      by_cases h0 : ja = 0
      · rw [ite_eq_left h0]
        rwa [ite_eq_right (fun h => zero.mp h h0)] at out
      · rw [ite_eq_right h0]
        rwa [ite_eq_left (zero.mpr h0)] at out
    · obtain rfl : a = old := hv
      by_cases h0 : ja = 0
      · subst h0
        rwa [ite_eq_left rfl, ← register_zero s]
      · rw [ite_eq_right h0, hk rfl]
        exact rav
  · have out := hh h
    rwa [(rh h).2, register_hi, ← ehi h] at out

/-- A row with the interactions of a frame with two operand tuples performs the step of the
instruction at its program counter. The row theorem of the chip supplies the written values. -/
theorem alu_row (ctx : Context p T s s') {op : ℕ} (lt : op < 64) {hi imm kept : Bool}
    {pre : Isa.W → Prop} {ok : Isa.W → Isa.W → Isa.W → Prop}
    {val hval : Isa.W → Isa.W → Isa.W → Isa.W → Isa.W} (form : AluForm op hi imm pre ok val hval)
    (hk : kept = true → ∀ b c a h, val b c a h = a)
    {fetch recv send : List F} {sends receives high high' : List (F × List F)}
    (lookup : fetch ∈ T) (state : At s recv) (regs : ∀ m ∈ sends, Holds s m)
    {pc next o opa b0 b1 b2 b3 c0 c1 c2 c3 z fb fc sh t t' mb mc tb tc ta tb' tc' ta' : F}
    {b c old a hold hnew : List F}
    (hf : fetch = [pc, o, opa, b0, b1, b2, b3, c0, c1, c2, c3, z, fb, fc]) (ho : o = (op : F))
    (hr : recv = [sh, t, pc, next]) (hs : send = [sh, t', next, 4 + next])
    (hms : sends = (mb, sh :: tb :: b0 :: b) :: [(mc, sh :: tc :: c0 :: c)] ++
      (1, sh :: ta :: opa :: old) :: high)
    (hmr : receives = (mb, sh :: tb' :: b0 :: b) :: [(mc, sh :: tc' :: c0 :: c)] ++
      (1, sh :: ta' :: opa :: a) :: high')
    (hmb : mb = 1 - fb) (hmc : mc = 1 - fc)
    (high1 : hi = true → ∃ psh pt hsh ht : F, high = [(1, psh :: pt :: 33 :: hold)] ∧
      high' = [(1, hsh :: ht :: 33 :: hnew)])
    (high0 : hi = false → (∀ x ∈ high, x.1 = 0) ∧ ∀ x ∈ high', x.1 = 0)
    (hrow : (z = 0 ∨ z = 1) → fb = 0 → fc = flag imm →
      (imm = true → (∀ v ∈ [c0, c1, c2, c3], v.val ≤ 255) ∧ pre (toWord [c0, c1, c2, c3])) →
      ok (toWord b) (bif imm then toWord [c0, c1, c2, c3] else toWord c) (toWord old) ∧
      (bif kept then a = old else ∀ h : Isa.W, (hi = true → toWord hold = h) →
        Encodes a (if z = 0 then
          val (toWord b) (bif imm then toWord [c0, c1, c2, c3] else toWord c) (toWord old) h
          else 0)) ∧
      (hi = true → Encodes hnew
        (hval (toWord b) (bif imm then toWord [c0, c1, c2, c3] else toWord c) (toWord old)
          (toWord hold)))) :
    AluStep p s s' op hi send sends receives := by
  have rb : fb = 0 → ∀ n : ℕ, n < 34 → b0 = (n : F) → Encodes b (register s n) :=
    fun f0 n hn e => regs _ (by rw [hms]; exact List.mem_cons_self)
      (by rw [hmb, f0, sub_zero]) _ _ _ _ rfl n hn e
  have rc : imm = false → fc = 0 → ∀ n : ℕ, n < 34 → c0 = (n : F) → Encodes c (register s n) :=
    fun _ f0 n hn e => regs _ (by rw [hms]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (by rw [hmc, f0, sub_zero]) _ _ _ _ rfl n hn e
  have ra : ∀ n : ℕ, n < 34 → opa = (n : F) → Encodes old (register s n) :=
    fun n hn e => regs _ (by
      rw [hms]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rfl _ _ _ _ rfl n hn e
  have rh : hi = true → Encodes hold (register s 33) := fun h => by
    obtain ⟨psh, pt, hsh, ht, e, -⟩ := high1 h
    exact regs _ (by
      rw [hms, e]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))) rfl _ _ _ _ rfl 33 (by decide) (by decide)
  obtain ⟨at', word, i, hword, hi', same, la, lb, lc, hA, hB, fb0, ic, hfc, hC, enc, ench, keep,
    emem, etrap⟩ := alu_core ctx lt form hk lookup state hf ho hr hs rb rc ra rh hrow
  subst hA
  refine ⟨at', word, i, hword, hi', same, la, lb, lc, ⟨_, _, _, _, high, high', _, _, _, _, _,
    hms, hmr, ⟨sh, tb, tb', b0, b, ?_, ?_, fun _ => hB⟩,
    List.Forall₂.cons ⟨sh, tc, tc', c0, c, ?_, ?_, fun h => hC (ic ▸ h)⟩ List.Forall₂.nil, ?_,
    fun h => ?_, high0⟩, keep, emem, etrap⟩
  · rw [hmb, fb0, flag_zero.mpr rfl]
  · rw [hmb, fb0, flag_zero.mpr rfl]
  · rw [hmc, hfc, ic]
  · rw [hmc, hfc, ic]
  · exact enc
  · obtain ⟨psh, pt, hsh, ht, e, e'⟩ := high1 h
    exact ⟨_, _, _, _, _, _, e, e', ench h⟩

/-- A row with the interactions of a frame with one operand tuple performs the step of the
instruction at its program counter. The third operand is an immediate. -/
theorem alu_row_short (ctx : Context p T s s') {op : ℕ} (lt : op < 64)
    {pre : Isa.W → Prop} {ok : Isa.W → Isa.W → Isa.W → Prop}
    {val hval : Isa.W → Isa.W → Isa.W → Isa.W → Isa.W}
    (form : AluForm op false true pre ok val hval)
    {fetch recv send : List F} {sends receives : List (F × List F)}
    (lookup : fetch ∈ T) (state : At s recv) (regs : ∀ m ∈ sends, Holds s m)
    {pc next o opa b0 b1 b2 b3 c0 c1 c2 c3 z fb fc sh t t' tb ta tb' ta' : F}
    {b old a : List F}
    (hf : fetch = [pc, o, opa, b0, b1, b2, b3, c0, c1, c2, c3, z, fb, fc]) (ho : o = (op : F))
    (hr : recv = [sh, t, pc, next]) (hs : send = [sh, t', next, 4 + next])
    (hms : sends = [(1, sh :: tb :: b0 :: b), (1, sh :: ta :: opa :: old)])
    (hmr : receives = [(1, sh :: tb' :: b0 :: b), (1, sh :: ta' :: opa :: a)])
    (hrow : (z = 0 ∨ z = 1) →
      (∀ v ∈ [c0, c1, c2, c3], v.val ≤ 255) ∧ pre (toWord [c0, c1, c2, c3]) →
      ok (toWord b) (toWord [c0, c1, c2, c3]) (toWord old) ∧
      ∀ h : Isa.W,
        Encodes a (if z = 0 then val (toWord b) (toWord [c0, c1, c2, c3]) (toWord old) h else 0)) :
    AluStep p s s' op false send sends receives := by
  have rb : fb = 0 → ∀ n : ℕ, n < 34 → b0 = (n : F) → Encodes b (register s n) :=
    fun _ n hn e => regs _ (by rw [hms]; exact List.mem_cons_self) rfl _ _ _ _ rfl n hn e
  have ra : ∀ n : ℕ, n < 34 → opa = (n : F) → Encodes old (register s n) :=
    fun n hn e => regs _ (by rw [hms]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      rfl _ _ _ _ rfl n hn e
  obtain ⟨at', word, i, hword, hi', same, la, lb, lc, hA, hB, fb0, ic, hfc, hC, enc, -, keep,
    emem, etrap⟩ := alu_core (kept := false) (c := []) (hold := []) (hnew := []) ctx lt form
      (fun h => absurd h (by decide)) lookup state hf ho hr hs rb
      (fun h => absurd h (by decide)) ra (fun h => absurd h (by decide))
      (fun hz _ _ hc => ⟨(hrow hz (hc rfl)).1, fun h _ => (hrow hz (hc rfl)).2 h,
        fun h => absurd h (by decide)⟩)
  subst hA
  refine ⟨at', word, i, hword, hi', same, la, lb, lc, ⟨_, _, [], [], [], [], _, _, _, _, _,
    hms, hmr, ⟨sh, tb, tb', b0, b, ?_, ?_, fun _ => hB⟩, List.Forall₂.nil, ?_,
    fun h => absurd h (by decide), fun _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩⟩,
    keep, emem, etrap⟩
  · rw [flag_zero.mpr rfl, sub_zero]
  · rw [flag_zero.mpr rfl, sub_zero]
  · exact enc

end ZirenDet.Step
