import Projects.Ziren.ZkmCoreMachine.Step.Model

/-! Program fetch. A tuple of the table whose address is the program counter of the ISA state
encodes the executor form of the instruction that the ISA model executes. -/

namespace ZirenDet.Step
open ZirenDet

theorem natCast_inj {a b : ℕ} (ha : a < 2130706433) (hb : b < 2130706433)
    (h : (a : F) = (b : F)) : a = b := by
  have e := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at e

theorem flag_zero {b : Bool} : flag b = 0 ↔ b = false := by
  cases b <;> simp [flag]

theorem flag_one {b : Bool} : flag b = 1 ↔ b = true := by
  cases b <;> simp [flag]

theorem flag_bit (b : Bool) : flag b = 0 ∨ flag b = 1 := by
  cases b <;> simp [flag]

/-- Every executor opcode of the ISA model is below 64. -/
theorem opcode_lt (i : Isa.Insn) : (Isa.toInternal i).opcode < 64 := by
  cases i <;> (simp only [Isa.toInternal]; decide)

/-- The table tuple at the program counter of `s` encodes the word that the ISA model fetches. -/
theorem fetch_word {p : Isa.Program} {T : List (List F)} (table : Table p T)
    (small : p.code.toNat + 4 * p.words.length ≤ 2130706433) {s : Isa.State} {pc : F}
    {rest : List F} (lookup : pc :: rest ∈ T) (hpc : pc.val = s.pc.toNat) (nz : s.pc ≠ 0) :
    ∃ w j, p.fetch s.pc = some w ∧ pc :: rest = encode s.pc.toNat j ∧
      ∀ i, Isa.decode w = some i → j = Isa.toInternal i := by
  rcases table _ lookup with pad | ⟨k, w, j, hk, enc, dec⟩
  · exfalso
    apply nz
    have h0 : pc = 0 := (List.cons.inj (show pc :: rest = 0 :: List.replicate 13 0 from pad)).1
    apply BitVec.eq_of_toNat_eq
    rw [← hpc, h0, ZMod.val_zero]
    rfl
  · obtain ⟨klt, _⟩ := List.getElem?_eq_some_iff.mp hk
    have head : pc = ((p.code.toNat + 4 * k : ℕ) : F) :=
      (List.cons.inj (show pc :: rest = ((p.code.toNat + 4 * k : ℕ) : F) :: _ from enc)).1
    have at_k : s.pc.toNat = p.code.toNat + 4 * k := by
      rw [← hpc, head, ZMod.val_natCast_of_lt (show p.code.toNat + 4 * k < 2130706433 by omega)]
    have hs := s.pc.isLt
    have hcode := p.code.isLt
    have above : ¬ s.pc < p.code := by
      rw [BitVec.lt_def]
      omega
    have index : ((s.pc - p.code) >>> 2).toNat = k := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]
      omega
    refine ⟨w, j, ?_, by rw [at_k]; exact enc, dec⟩
    show (if s.pc < p.code then none else p.words[((s.pc - p.code) >>> 2).toNat]?) = some w
    rw [ite_eq_right above, index, hk]

/-- A step of the ISA model fetches a word, decodes it and executes the instruction. -/
theorem stepped {p : Isa.Program} {s s' : Isa.State} (step : Isa.step p s = some s') :
    ∃ w i, p.fetch s.pc = some w ∧ Isa.decode w = some i ∧ Isa.exec s i = s' := by
  unfold Isa.step at step
  cases hw : p.fetch s.pc with
  | none => simp [hw] at step
  | some w =>
    cases hi : Isa.decode w with
    | none => simp [hw, hi] at step
    | some i => exact ⟨w, i, rfl, hi, by simpa [hw, hi] using step⟩

/-- The fields of a Program tuple. -/
theorem encode_fields {n : ℕ} {j : Isa.Internal} {pc o a b0 b1 b2 b3 c0 c1 c2 c3 z fb fc : F}
    (h : [pc, o, a, b0, b1, b2, b3, c0, c1, c2, c3, z, fb, fc] = encode n j) :
    o = (j.opcode : F) ∧ a = (j.opA : F) ∧ b0 = ((j.opB % 256 : ℕ) : F) ∧
      c0 = ((j.opC % 256 : ℕ) : F) ∧ [c0, c1, c2, c3] = limbs j.opC ∧
      z = flag (j.opA == 0) ∧ fb = flag j.immB ∧ fc = flag j.immC := by
  simp only [encode, limbs, List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
  obtain ⟨-, ho, ha, hb0, -, -, -, hc0, hc1, hc2, hc3, hz, hfb, hfc⟩ := h
  exact ⟨ho, ha, hb0, hc0, by simp only [limbs, hc0, hc1, hc2, hc3], hz, hfb, hfc⟩

/-- The sequential program counters in the field and in the ISA model. -/
theorem next_val {x : F} {v : Isa.W} (h : x.val = v.toNat) (room : v.toNat + 4 < 2130706433) :
    (4 + x).val = (v + 4).toNat := by
  have h4 : (4 : F).val = 4 := by decide
  have e : (4 + x).val = 4 + v.toNat := by
    rw [ZMod.val_add, h4, h]
    exact Nat.mod_eq_of_lt (show 4 + v.toNat < 2130706433 by omega)
  have w4 : (4 : Isa.W).toNat = 4 := by decide
  rw [e, BitVec.toNat_add, w4]
  omega

end ZirenDet.Step
