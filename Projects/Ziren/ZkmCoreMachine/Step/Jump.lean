import Projects.Ziren.ZkmCoreMachine.Step.Branch

/-! The rows of the Jump chip against one step of the ISA model. A jump row moves to its delay
slot, sends the target after it and writes the address after the delay slot to its link
register. The register form reads the target from a register, the immediate form takes it from
the instruction and the direct form adds the offset of the instruction to the delay slot. -/

namespace ZirenDet.Step
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord carries)
open ZirenDet.Bridge.Alu (Encodes encodes_limbs encodes_zero toNat_word num bit)

variable {p : Isa.Program} {T : List (List F)} {s s' : Isa.State}

/-- Executor opcodes of the jumps. -/
def jumpOps : List ℕ := [Isa.Opc.Jump, Isa.Opc.Jumpi, Isa.Opc.JumpDirect]

theorem jumpOps_lt : ∀ op ∈ jumpOps, op < 64 := by decide

/-- The address at which the ISA model continues after the delay slot of the jump with the
executor opcode `op` and second operand `b`. -/
def jumpTarget (op b : ℕ) (s : Isa.State) : Isa.W :=
  if op = Isa.Opc.Jump then register s b
  else if op = Isa.Opc.Jumpi then ((s.pc + 4) &&& 0xf0000000) ||| BitVec.ofNat 32 b
  else s.pc + 4 + BitVec.ofNat 32 b

/-- An instruction with a jump opcode names a link register and a second operand, which is a
register exactly for the register form. The ISA model moves to the delay slot, continues at
`jumpTarget` and writes `pc + 8` to the link register. -/
theorem jump_form (i : Isa.Insn) {op : ℕ} (ho : (Isa.toInternal i).opcode = op)
    (hop : op ∈ jumpOps) :
    ∃ rd : Fin 32, ∃ b : ℕ, ∃ ib : Bool,
      Isa.toInternal i = ⟨op, rd.val, b, 0, ib, true⟩ ∧ (ib = false ↔ op = Isa.Opc.Jump) ∧
      (op = Isa.Opc.Jump → b < 32) ∧
      ∀ s : Isa.State, Isa.exec s i =
        Isa.State.setReg { s with pc := s.nextPc, nextPc := jumpTarget op b s } rd (s.pc + 8) := by
  subst ho
  cases i <;> try (exfalso; revert hop; simp only [Isa.toInternal]; decide)
  case j t =>
    refine ⟨0, _, true, rfl, by simp [Isa.toInternal, Isa.Opc.Jump, Isa.Opc.Jumpi],
      by simp [Isa.toInternal, Isa.Opc.Jump, Isa.Opc.Jumpi], fun s => ?_⟩
    simp only [Isa.toInternal, jumpTarget, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp [Isa.exec, Isa.Opc.Jump, Isa.Opc.Jumpi, Isa.State.setReg]
  case jal t =>
    refine ⟨31, _, true, rfl, by simp [Isa.toInternal, Isa.Opc.Jump, Isa.Opc.Jumpi],
      by simp [Isa.toInternal, Isa.Opc.Jump, Isa.Opc.Jumpi], fun s => ?_⟩
    simp only [Isa.toInternal, jumpTarget, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp [Isa.exec, Isa.Opc.Jump, Isa.Opc.Jumpi]
  case jr rs =>
    refine ⟨0, rs.val, false, rfl, by simp [Isa.toInternal], fun _ => rs.isLt, fun s => ?_⟩
    simp [Isa.exec, jumpTarget, Isa.toInternal, Isa.State.setReg, register_fin]
  case jalr rd rs =>
    refine ⟨rd, rs.val, false, rfl, by simp [Isa.toInternal], fun _ => rs.isLt, fun s => ?_⟩
    simp [Isa.exec, jumpTarget, Isa.toInternal, register_fin]
  case bal off =>
    refine ⟨31, _, true, rfl, by simp [Isa.toInternal, Isa.Opc.Jump, Isa.Opc.JumpDirect],
      by simp [Isa.toInternal, Isa.Opc.Jump, Isa.Opc.JumpDirect], fun s => ?_⟩
    simp [Isa.exec, jumpTarget, Isa.toInternal, Isa.Opc.Jump, Isa.Opc.Jumpi, Isa.Opc.JumpDirect,
      boff_limbs]

/-- The register accesses of a jump row. The row writes `rd` and leaves in it the value that
the register has in `s'`. The access of the third operand is inactive. The access of the
second operand is inactive when the second operand is an immediate, and otherwise reads the
register `rs` and returns it unchanged. -/
def JumpAccesses (s' : Isa.State) (rd : ℕ) (rs : Option ℕ) (sends receives : List (F × List F)) :
    Prop :=
  ∃ sh tb tc ta tb' tc' ta' mb mc opb opc : F, ∃ b c old a : List F,
    sends = [(mb, sh :: tb :: opb :: b), (mc, sh :: tc :: opc :: c),
      (1, sh :: ta :: (rd : F) :: old)] ∧
    receives = [(mb, sh :: tb' :: opb :: b), (mc, sh :: tc' :: opc :: c),
      (1, sh :: ta' :: (rd : F) :: a)] ∧
    mc = 0 ∧ (rs = none → mb = 0) ∧ (∀ r, rs = some r → mb = 1 ∧ opb = (r : F)) ∧
    Encodes a (register s' rd)

/-- One row performs the step from `s` to `s'` of a jump with the executor opcode `op`. The
word at `s.pc` decodes to a jump with that opcode, the row sends the program counters of `s'`,
the next program counter of `s'` is `jumpTarget`, the row accesses the registers that the
instruction names, and `s'` differs from `s` in the program counters and the link register
only. -/
def JumpStep (p : Isa.Program) (s s' : Isa.State) (op : ℕ) (state : List F)
    (sends receives : List (F × List F)) : Prop :=
  At s' state ∧ ∃ word i, ∃ rd : Fin 32, ∃ b : ℕ, ∃ ib : Bool, p.fetch s.pc = some word ∧
    Isa.decode word = some i ∧ Isa.toInternal i = ⟨op, rd.val, b, 0, ib, true⟩ ∧
    s'.nextPc = jumpTarget op b s ∧
    JumpAccesses s' rd.val (if ib then none else some b) sends receives ∧
    (∀ n : ℕ, n < 34 → n ≠ rd.val → register s' n = register s n) ∧
    s'.mem = s.mem ∧ s'.trapped = s.trapped

/-- The fields of a Program tuple, with all limbs of the second operand. -/
theorem encode_opB {n : ℕ} {j : Isa.Internal} {pc o a b0 b1 b2 b3 c0 c1 c2 c3 z fb fc : F}
    (h : [pc, o, a, b0, b1, b2, b3, c0, c1, c2, c3, z, fb, fc] = encode n j) :
    [b0, b1, b2, b3] = limbs j.opB := by
  simp only [encode, limbs, List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
  obtain ⟨-, -, -, h0, h1, h2, h3, -⟩ := h
  simp only [limbs, h0, h1, h2, h3]

/-- The chip continues at the target of the ISA model. -/
theorem jump_target_eq (seq : s.nextPc = s.pc + 4) {op b : ℕ} (hop : op ∈ jumpOps)
    (region : op = Isa.Opc.Jumpi → (s.pc + 4) &&& 0xf0000000 = 0) :
    (if op = Isa.Opc.Jump then register s b else if op = Isa.Opc.Jumpi then BitVec.ofNat 32 b
      else s.nextPc + BitVec.ofNat 32 b) = jumpTarget op b s := by
  unfold jumpTarget
  by_cases h1 : op = Isa.Opc.Jump
  · simp only [h1, ite_true]
  · by_cases h2 : op = Isa.Opc.Jumpi
    · have n : Isa.Opc.Jumpi ≠ Isa.Opc.Jump := by decide
      subst h2
      simp only [n, ite_true, ite_false, region rfl]
      simp
    · simp only [h1, h2, ite_false, seq]

/-- A row with the interactions of the jump frame performs the step of the jump at its program
counter, provided the delay slot follows the jump and, for the immediate form, the delay slot
lies in the first 256 MiB. The row theorems of the chip supply the link value and the target. -/
theorem jump_row (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4) {op : ℕ}
    (hop : op ∈ jumpOps) (region : op = Isa.Opc.Jumpi → (s.pc + 4) &&& 0xf0000000 = 0)
    {fetch recv send : List F} {sends receives : List (F × List F)}
    (lookup : fetch ∈ T) (state : At s recv) (regs : ∀ m ∈ sends, Holds s m)
    {pc next g o opa b0 b1 b2 b3 c0 c1 c2 c3 z fb fc sh t t' tb tc ta tb' tc' ta' : F}
    {bv cv old a : List F}
    (hf : fetch = [pc, o, opa, b0, b1, b2, b3, c0, c1, c2, c3, z, fb, fc]) (ho : o = (op : F))
    (hr : recv = [sh, t, pc, next]) (hs : send = [sh, t', next, g])
    (hms : sends = [(1 - fb, sh :: tb :: b0 :: bv), (1 - fc, sh :: tc :: c0 :: cv),
      (1, sh :: ta :: opa :: old)])
    (hmr : receives = [(1 - fb, sh :: tb' :: b0 :: bv), (1 - fc, sh :: tc' :: c0 :: cv),
      (1, sh :: ta' :: opa :: a)])
    (hlink : ∀ N : Isa.W, next.val = N.toNat → N.toNat + 4 < 2130706433 → (z = 0 ∨ z = 1) →
      Encodes a (if z = 0 then N + 4 else 0))
    (htarget : ∀ V B N : Isa.W, next.val = N.toNat → (fb = 0 → Encodes bv V) →
      Encodes [b0, b1, b2, b3] B → (fb = 0 ↔ op = Isa.Opc.Jump) → (fb = 0 ∨ fb = 1) →
      g.val = (if op = Isa.Opc.Jump then V else if op = Isa.Opc.Jumpi then B
        else N + B).toNat) :
    JumpStep p s s' op send sends receives := by
  subst hf ho hr hs hms hmr
  obtain ⟨sh', t0, pc', next', eq, hpc, hnext⟩ := state
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨word, j, hword, enc, dec⟩ := fetch_word ctx.table ctx.small lookup hpc ctx.start
  obtain ⟨word', i, hword', hi, rfl⟩ := stepped ctx.step
  obtain rfl : word = word' := Option.some.inj (hword.symm.trans hword')
  obtain rfl := dec i hi
  have hbl := encode_opB enc
  obtain ⟨hopc, hA, hB, -, hC, hz, hfb, hfc⟩ := encode_fields enc
  have same : (Isa.toInternal i).opcode = op :=
    natCast_inj (by have := opcode_lt i; omega) (by have := jumpOps_lt op hop; omega) hopc.symm
  obtain ⟨rd, b, ib, form, immb, small, exec⟩ := jump_form i same hop
  rw [form] at hA hB hC hz hfb hfc hbl
  dsimp only at hA hB hC hz hfb hfc hbl
  subst hA hfb hfc
  have hrd := rd.isLt
  have fc0 : (1 : F) - flag true = 0 := by simp [flag]
  rw [fc0]
  have benc : Encodes [b0, b1, b2, b3] (BitVec.ofNat 32 b) := by
    rw [hbl]
    exact limbs_encodes b
  -- The value of the second operand when it is a register.
  obtain ⟨V, hV⟩ : ∃ V : Isa.W, (flag ib = 0 → Encodes bv V) ∧
      (ib = false → V = register s b ∧ 1 - flag ib = 1 ∧ b0 = (b : F)) := by
    cases ib with
    | true => exact ⟨0, fun h => absurd h (by simp [flag]), fun h => absurd h (by simp)⟩
    | false =>
      have hb := small (immb.mp rfl)
      have e0 : b0 = (b : F) := by rw [hB, Nat.mod_eq_of_lt (by omega)]
      have one : (1 : F) - flag false = 1 := by simp [flag]
      have rb := regs _ List.mem_cons_self one _ _ _ _ rfl b (by omega) e0
      exact ⟨register s b, fun _ => rb, fun _ => ⟨rfl, one, e0⟩⟩
  have tg := htarget V (BitVec.ofNat 32 b) s.nextPc hnext hV.1 benc
    (by rw [← immb]; cases ib <;> simp [flag]) (flag_bit ib)
  have target : V = register s b ∨ op ≠ Isa.Opc.Jump := by
    by_cases h : op = Isa.Opc.Jump
    · exact Or.inl (hV.2 (immb.mpr h)).1
    · exact Or.inr h
  have tgt : g.val = (jumpTarget op b s).toNat := by
    rw [tg, ← jump_target_eq seq hop region]
    rcases target with e | e
    · by_cases h : op = Isa.Opc.Jump
      · simp only [h, ite_true, e]
      · simp only [h, ite_false]
    · simp only [e, ite_false]
  have room := ctx.room
  have link := hlink s.nextPc hnext room (hz ▸ flag_bit _)
  have zero : z = 0 ↔ rd ≠ 0 := by
    rw [hz]
    by_cases h0 : rd = 0
    · subst h0
      simp [flag]
    · have : rd.val ≠ 0 := fun h => h0 (Fin.ext h)
      simp [flag, this, h0]
  rw [exec]
  obtain ⟨epc, enext, emem, etrap⟩ := setReg_fields
    { s with pc := s.nextPc, nextPc := jumpTarget op b s } rd (s.pc + 8)
  refine ⟨⟨_, _, _, _, rfl, ?_, ?_⟩, word, i, rd, b, ib, hword, hi, form, enext,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, ?_, ?_, ?_⟩,
    fun n _ hn => register_kept _ rd _ hn, emem, etrap⟩
  · rw [epc]
    exact hnext
  · rw [enext]
    exact tgt
  · intro h
    cases ib <;> simp_all [flag]
  · intro r h
    have f : ib = false := by cases ib <;> simp_all
    have e := hV.2 f
    simp only [f] at h
    obtain rfl := Option.some.inj h
    exact ⟨e.2.1, e.2.2⟩
  · rw [register_fin, reg_written]
    have e8 : s.pc + 8 = s.nextPc + 4 := by rw [seq, BitVec.add_assoc]; rfl
    by_cases h0 : rd = 0
    · rw [ite_eq_left h0]
      rwa [ite_eq_right (fun h => zero.mp h h0)] at link
    · rw [ite_eq_right h0, e8]
      rwa [ite_eq_left (zero.mpr h0)] at link

/-- Four canonical limbs that pass the range checker are below the modulus. -/
theorem word_canonical {n0 n1 n2 n3 m : F} (h0 : n0.val ≤ 255) (h1 : n1.val ≤ 255)
    (h2 : n2.val ≤ 255) (h3 : n3.val ≤ 255) (hm : m * (m - 1) = 0) (top : m * (n3 - 127) = 0)
    (rest : m * (n0 + n1 + n2) = 0) (lt : (n3 * (1 - m)).val < 127) :
    num n0 n1 n2 n3 < 2130706433 := by
  unfold num
  rcases bit hm with rfl | rfl
  · rw [sub_zero, mul_one] at lt
    omega
  · rw [one_mul] at top rest
    have t : n3.val = 127 := by rw [sub_eq_zero.mp top]; rfl
    have : (n0.val + n1.val + n2.val : ℤ) = 0 := by
      refine Bridge.Integer.exact ?_ (by omega) (by omega)
      push_cast [ZMod.natCast_zmod_val]
      exact rest
    omega

/-- Four limbs reduce to their natural value. -/
theorem reduce_num (n0 n1 n2 n3 : F) :
    n0 + n1 * 256 + n2 * 65536 + n3 * 16777216 = ((num n0 n1 n2 n3 : ℕ) : F) := by
  rw [num]
  push_cast [ZMod.natCast_zmod_val]
  ring

/-- The field value of four canonical limbs below the modulus is the value of their word. -/
theorem reduce_val {n0 n1 n2 n3 : F} (h0 : n0.val ≤ 255) (h1 : n1.val ≤ 255)
    (h2 : n2.val ≤ 255) (h3 : n3.val ≤ 255) (lt : num n0 n1 n2 n3 < 2130706433) :
    (n0 + n1 * 256 + n2 * 65536 + n3 * 16777216).val = (toWord [n0, n1, n2, n3]).toNat := by
  rw [reduce_num, ZMod.val_natCast_of_lt lt, toNat_word h0 h1 h2 h3]

/-- The link register of a jump row holds the address after the delay slot, or zero when it
is register zero. -/
theorem jump_link {a0 a1 a2 a3 n0 n1 n2 n3 m z : F} {N : Isa.W}
    (hn : (n0 + n1 * 256 + n2 * 65536 + n3 * 16777216).val = N.toNat)
    (room : N.toNat + 4 < 2130706433) (hz : z = 0 ∨ z = 1)
    (h0 : a0.val ≤ 255) (h1 : a1.val ≤ 255) (h2 : a2.val ≤ 255) (h3 : a3.val ≤ 255)
    (z0 : z * a0 = 0) (z1 : z * a1 = 0) (z2 : z * a2 = 0) (z3 : z * a3 = 0)
    (sum : (z - 1) * (a0 + a1 * 256 + a2 * 65536 + a3 * 16777216 -
      (n0 + n1 * 256 + n2 * 65536 + n3 * 16777216 + 4)) = 0)
    (top : m * (a3 - 127) = 0) (hm : m * (m - 1) = 0) (rest : m * (a0 + a1 + a2) = 0)
    (lt : (a3 * (1 - m)).val < 127) :
    Encodes [a0, a1, a2, a3] (if z = 0 then N + 4 else 0) := by
  rcases hz with rfl | rfl
  · rw [ite_eq_left rfl]
    refine encodes_limbs h0 h1 h2 h3 ?_
    have c := word_canonical h0 h1 h2 h3 hm top rest lt
    have e : a0 + a1 * 256 + a2 * 65536 + a3 * 16777216 =
        n0 + n1 * 256 + n2 * 65536 + n3 * 16777216 + 4 := by
      linear_combination -sum
    have v := congrArg ZMod.val e
    have h4 : (4 : F).val = 4 := rfl
    rw [reduce_val h0 h1 h2 h3 c, ZMod.val_add_of_lt (by rw [hn, h4]; exact room), hn, h4] at v
    apply BitVec.eq_of_toNat_eq
    rw [v, BitVec.toNat_add]
    have := N.isLt
    simp only [show (4 : Isa.W).toNat = 4 from rfl]
    omega
  · rw [ite_eq_right one_ne_zero, one_mul] at *
    rw [z0, z1, z2, z3]
    exact encodes_zero

/-- The target of a row that copies a word: the limbs it sends are those of `V`. -/
theorem target_copy {t0 t1 t2 t3 v0 v1 v2 v3 m : F} {V : Isa.W} (hv : Encodes [v0, v1, v2, v3] V)
    (e0 : t0 = v0) (e1 : t1 = v1) (e2 : t2 = v2) (e3 : t3 = v3) (hm : m * (m - 1) = 0)
    (top : m * (t3 - 127) = 0) (rest : m * (t0 + t1 + t2) = 0) (lt : (t3 * (1 - m)).val < 127) :
    (t0 + t1 * 256 + t2 * 65536 + t3 * 16777216).val = V.toNat := by
  subst e0 e1 e2 e3
  obtain ⟨hb, hw⟩ := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
  obtain ⟨h0, h1, h2, h3⟩ := hb
  rw [reduce_val h0 h1 h2 h3 (word_canonical h0 h1 h2 h3 hm top rest lt), hw]

/-- The target of a row that adds an offset to the delay slot. -/
theorem target_add {n0 n1 n2 n3 c0 c1 c2 c3 t0 t1 t2 t3 m k : F} {N B : Isa.W}
    (hc : Encodes [c0, c1, c2, c3] B) (hN : (n0 + n1 * 256 + n2 * 65536 + n3 * 16777216).val = N.toNat)
    (hn0 : n0.val ≤ 255) (hn1 : n1.val ≤ 255) (hn2 : n2.val ≤ 255) (hn3 : n3.val ≤ 255)
    (ht0 : t0.val ≤ 255) (ht1 : t1.val ≤ 255) (ht2 : t2.val ≤ 255) (ht3 : t3.val ≤ 255)
    (mtop : m * (n3 - 127) = 0) (hm : m * (m - 1) = 0) (mrest : m * (n0 + n1 + n2) = 0)
    (mlt : (n3 * (1 - m)).val < 127)
    (ktop : k * (t3 - 127) = 0) (hk : k * (k - 1) = 0) (krest : k * (t0 + t1 + t2) = 0)
    (klt : (t3 * (1 - k)).val < 127)
    (s0 : (n0 + c0 - t0) * (256 : F)⁻¹ * ((n0 + c0 - t0) * (256 : F)⁻¹ - 1) = 0)
    (s1 : (n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) * (256 : F)⁻¹ *
      ((n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) * (256 : F)⁻¹ - 1) = 0)
    (s2 : (n2 + c2 - t2 + (n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) * (256 : F)⁻¹) *
      (256 : F)⁻¹ * ((n2 + c2 - t2 + (n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) *
      (256 : F)⁻¹) * (256 : F)⁻¹ - 1) = 0)
    (s3 : (n3 + c3 - t3 + (n2 + c2 - t2 + (n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) *
      (256 : F)⁻¹) * (256 : F)⁻¹) * (256 : F)⁻¹ * ((n3 + c3 - t3 + (n2 + c2 - t2 +
      (n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) * (256 : F)⁻¹) * (256 : F)⁻¹) *
      (256 : F)⁻¹ - 1) = 0) :
    (t0 + t1 * 256 + t2 * 65536 + t3 * 16777216).val = (N + B).toNat := by
  obtain ⟨hb, hw⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hb
  have cn := word_canonical hn0 hn1 hn2 hn3 hm mtop mrest mlt
  have ct := word_canonical ht0 ht1 ht2 ht3 hk ktop krest klt
  have eN : toWord [n0, n1, n2, n3] = N :=
    BitVec.eq_of_toNat_eq (by rw [← reduce_val hn0 hn1 hn2 hn3 cn, hN])
  have sum := carries hn0 hn1 hn2 hn3 hc0 hc1 hc2 hc3 ht0 ht1 ht2 ht3 s0 s1 s2 s3 rfl rfl rfl rfl
  rw [reduce_val ht0 ht1 ht2 ht3 ct, ← sum, eN, hw]

open Chips.Jump.Jump_is_jump in
/-- A satisfying `Jump_is_jump` row performs the step of the JR and JALR at its program
counter. -/
theorem jump_step (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4) (w : W)
    (hw : constraints w) (lookup : Jump_is_jump_fetch w ∈ T)
    (state : At s (Jump_is_jump_state_receive w))
    (regs : ∀ m ∈ Jump_is_jump_memory_sends w, Holds s m) :
    JumpStep p s s' Isa.Opc.Jump (Jump_is_jump_state_send w) (Jump_is_jump_memory_sends w)
      (Jump_is_jump_memory_receives w) := by
  have h := hw
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  refine jump_row ctx seq (by decide) (fun e => absurd e (by decide)) lookup state regs rfl
    (by decide) rfl rfl rfl rfl (fun N hn room hz => ?_) (fun V B N _ hV _ op _ => ?_)
  · exact jump_link (m := w.v49) hn room hz (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  · rw [ite_eq_left rfl]
    exact target_copy (m := w.v44) (hV (op.mpr rfl)) (sub_eq_zero.mp (by assumption))
      (sub_eq_zero.mp (by assumption)) (sub_eq_zero.mp (by assumption))
      (sub_eq_zero.mp (by assumption)) (by assumption) (by assumption) (by assumption)
      (by assumption)

open Chips.Jump.Jump_is_jumpi in
/-- A satisfying `Jump_is_jumpi` row performs the step of the J and JAL at its program
counter, provided the delay slot lies in the first 256 MiB. -/
theorem jumpi_step (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4)
    (region : (s.pc + 4) &&& 0xf0000000 = 0) (w : W)
    (hw : constraints w) (lookup : Jump_is_jumpi_fetch w ∈ T)
    (state : At s (Jump_is_jumpi_state_receive w))
    (regs : ∀ m ∈ Jump_is_jumpi_memory_sends w, Holds s m) :
    JumpStep p s s' Isa.Opc.Jumpi (Jump_is_jumpi_state_send w) (Jump_is_jumpi_memory_sends w)
      (Jump_is_jumpi_memory_receives w) := by
  have h := hw
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  refine jump_row ctx seq (by decide) (fun _ => region) lookup state regs rfl
    (by decide) rfl rfl rfl rfl (fun N hn room hz => ?_) (fun V B N _ _ hB op hb => ?_)
  · exact jump_link (m := w.v49) hn room hz (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  · have f1 : w.v13 = 1 := hb.resolve_left (fun e => absurd (op.mp e) (by decide))
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    have c0 : w.v13 * (w.v24 - w.v4) = 0 := by assumption
    have c1 : w.v13 * (w.v25 - w.v5) = 0 := by assumption
    have c2 : w.v13 * (w.v26 - w.v6) = 0 := by assumption
    have c3 : w.v13 * (w.v27 - w.v7) = 0 := by assumption
    have d0 : w.v40 - w.v24 = 0 := by assumption
    have d1 : w.v41 - w.v25 = 0 := by assumption
    have d2 : w.v42 - w.v26 = 0 := by assumption
    have d3 : w.v43 - w.v27 = 0 := by assumption
    rw [f1, one_mul] at c0 c1 c2 c3
    exact target_copy (m := w.v44) hB (by linear_combination d0 + c0) (by linear_combination d1 + c1)
      (by linear_combination d2 + c2) (by linear_combination d3 + c3) (by assumption)
      (by assumption) (by assumption) (by assumption)

open Chips.Jump.Jump_is_jumpdirect in
/-- A satisfying `Jump_is_jumpdirect` row performs the step of the BAL at its program
counter. -/
theorem jumpdirect_step (ctx : Context p T s s') (seq : s.nextPc = s.pc + 4) (w : W)
    (hw : constraints w) (lookup : Jump_is_jumpdirect_fetch w ∈ T)
    (state : At s (Jump_is_jumpdirect_state_receive w))
    (regs : ∀ m ∈ Jump_is_jumpdirect_memory_sends w, Holds s m) :
    JumpStep p s s' Isa.Opc.JumpDirect (Jump_is_jumpdirect_state_send w)
      (Jump_is_jumpdirect_memory_sends w) (Jump_is_jumpdirect_memory_receives w) := by
  have h := hw
  simp only [constraints, constraints_0, constraints_1] at h
  casesm* _ ∧ _
  refine jump_row ctx seq (by decide) (fun e => absurd e (by decide)) lookup state regs rfl
    (by decide) rfl rfl rfl rfl (fun N hn room hz => ?_) (fun V B N hn _ hB op hb => ?_)
  · exact jump_link (m := w.v49) hn room hz (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  · have f1 : w.v13 = 1 := hb.resolve_left (fun e => absurd (op.mp e) (by decide))
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    have c0 : w.v13 * (w.v24 - w.v4) = 0 := by assumption
    have c1 : w.v13 * (w.v25 - w.v5) = 0 := by assumption
    have c2 : w.v13 * (w.v26 - w.v6) = 0 := by assumption
    have c3 : w.v13 * (w.v27 - w.v7) = 0 := by assumption
    rw [f1, one_mul] at c0 c1 c2 c3
    rw [← sub_eq_zero.mp c0, ← sub_eq_zero.mp c1, ← sub_eq_zero.mp c2, ← sub_eq_zero.mp c3] at hB
    exact target_add (m := w.v39) (k := w.v44) hB hn (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption)

end ZirenDet.Step
