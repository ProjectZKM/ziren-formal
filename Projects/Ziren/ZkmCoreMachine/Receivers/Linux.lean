import Projects.Ziren.ZkmCoreMachine.Receivers.Tables

/-! One row of the SysLinux chip against the reviewed model of the Linux calls. In the patterns
below `cG_I` is the conjunct with the index `I`, counted from zero, of the generated relation
`constraints_G`. -/

namespace ZirenDet.Receivers
open ZirenDet
open ZirenDet.Syscall (halves halves_field zero_flag limbs_of)
open ZirenDet.Step (natCast_inj)
open ZirenDet.Bridge.AddSub (toWord carries)
open ZirenDet.Bridge.Alu (Encodes num toNat_word encodes_limbs bit)
open ZirenDet.Chips.SysLinux.SysLinux
  (constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4 constraints_5
    constraints_6 constraints_7 constraints_8)

variable {w : LinuxRow} {r : ℕ → Isa.W}

/-- The active Memory tuples that the row consumes carry the register values `r`. -/
def Registers (r : ℕ → Isa.W) (w : LinuxRow) : Prop :=
  ∀ m ∈ active (linuxSends w), ∀ sh t a : F, ∀ v : List F, m.2 = sh :: t :: a :: v →
    ∀ n ∈ [6, 7, 34, 35], a = ((n : ℕ) : F) → Encodes v (r n)

theorem on {f x : F} (h : f = 1) (e : f * x = 0) : x = 0 := by rwa [h, one_mul] at e

theorem same {f x y : F} (h : f = 1) (e : f * (x - y) = 0) : x = y := sub_eq_zero.mp (on h e)

theorem gated {f x : F} {n : ℕ} (h : f = 1) (e : (x * f).val ≤ n) : x.val ≤ n := by
  rwa [h, mul_one] at e

/-- The test of a field element against a small constant. -/
theorem flag_at {inv res x : F} (k : ℕ) (hk : k < 65536)
    (h1 : ((1 : F) - inv * (x - (k : F))) - res = 0) (h2 : res * (x - (k : F)) = 0) :
    res = if x.val = k then 1 else 0 := by
  have iff : (x - (k : F) = 0) ↔ x.val = k := by
    rw [sub_eq_zero]
    constructor
    · rintro rfl
      exact ZMod.val_natCast_of_lt (show k < 2130706433 by omega)
    · intro e
      rw [← e, ZMod.natCast_zmod_val]
  rw [zero_flag h1 h2]
  simp only [iff]

/-- The bounded encoding of an argument determines whether the word is a small constant. -/
theorem small {a b c d : F} (ha : a.val ≤ 255) (hb : b.val ≤ 255) (hc : c.val ≤ 255)
    (hd : d.val ≤ 255) (k : ℕ) (hk : k < 256) :
    (a + ((b + c) + d) * 256).val = k ↔ toWord [a, b, c, d] = BitVec.ofNat 32 k := by
  have e : a + ((b + c) + d) * 256 =
      ((a.val + (b.val + c.val + d.val) * 256 : ℕ) : F) := by
    push_cast [ZMod.natCast_zmod_val]
    ring
  rw [e, ZMod.val_natCast_of_lt (show _ < 2130706433 by omega), ← BitVec.toNat_inj,
    toNat_word ha hb hc hd, BitVec.toNat_ofNat]
  simp only [num]
  omega

/-- The field value of an encoded word. -/
theorem word_field {a b c d : F} {x : Isa.W} (h : Encodes [a, b, c, d] x) :
    a + b * 256 + c * 65536 + d * 16777216 = ((x.toNat : ℕ) : F) := by
  obtain ⟨-, -, -, -, e⟩ := limbs_of h
  rw [e]
  simp only [num]
  push_cast [ZMod.natCast_zmod_val]
  ring

theorem encodes_ones : Encodes [255, 255, 255, 255] 0xFFFFFFFF :=
  encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodes_byte (k : F) (x : Isa.W) (hk : k.val ≤ 255) (hx : x.toNat = k.val) :
    Encodes [k, 0, 0, 0] x := by
  have z : (0 : F).val = 0 := ZMod.val_zero
  refine encodes_limbs hk (by rw [z]; omega) (by rw [z]; omega) (by rw [z]; omega) ?_
  apply BitVec.eq_of_toNat_eq
  rw [toNat_word hk (by rw [z]; omega) (by rw [z]; omega) (by rw [z]; omega), num, z, hx]
  omega

/-- The identifiers of the calls that the chip handles. -/
def handled : List ℕ := [4210, 4090, 4045, 4120, 4246, 4055, 4003, 4004] ++ nops

/-- The decoded identifier of a row. It is one of the handled ones, and each flag tells whether it
is the identifier of its call. -/
theorem decoded (row : constraints w) :
    w.v2.val ∈ handled ∧
      w.v57 = (if w.v2.val = 4210 ∨ w.v2.val = 4090 then 1 else 0) ∧
      w.v50 = (if w.v2.val = 4045 then 1 else 0) ∧ w.v46 = (if w.v2.val = 4120 then 1 else 0) ∧
      w.v48 = (if w.v2.val = 4246 then 1 else 0) ∧ w.v52 = (if w.v2.val = 4055 then 1 else 0) ∧
      w.v54 = (if w.v2.val = 4003 then 1 else 0) ∧ w.v56 = (if w.v2.val = 4004 then 1 else 0) ∧
      w.v92 = (if w.v2.val ∈ nops then 1 else 0) := by
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨⟨c0_0, -, c0_2, c0_3, -, c0_5, c0_6, -, c0_8, c0_9, -, c0_11, c0_12, -, c0_14, c0_15, -,
    c0_17, c0_18, -, c0_20, c0_21, -, c0_23, c0_24, -, c0_26, c0_27, -, c0_29, c0_30, -, c0_32,
    c0_33, -, c0_35, c0_36, -, c0_38, c0_39, -, c0_41, c0_42, -, c0_44, c0_45, -, c0_47⟩, ⟨c1_0, -,
    c1_2, c1_3, -, c1_5, c1_6, -, c1_8, c1_9, -, c1_11, c1_12, -, c1_14, c1_15, -, c1_17, c1_18, -,
    c1_20, c1_21, -, c1_23, c1_24, -, c1_26, c1_27, -, c1_29, -, c1_31, -⟩, -⟩ := row
  have f42 := flag_at 4210 (by decide) (by push_cast; exact c0_0) (by push_cast; exact c0_2)
  have f44 := flag_at 4090 (by decide) (by push_cast; exact c0_3) (by push_cast; exact c0_5)
  have f46 := flag_at 4120 (by decide) (by push_cast; exact c0_6) (by push_cast; exact c0_8)
  have f48 := flag_at 4246 (by decide) (by push_cast; exact c0_9) (by push_cast; exact c0_11)
  have f50 := flag_at 4045 (by decide) (by push_cast; exact c0_12) (by push_cast; exact c0_14)
  have f52 := flag_at 4055 (by decide) (by push_cast; exact c0_15) (by push_cast; exact c0_17)
  have f54 := flag_at 4003 (by decide) (by push_cast; exact c0_18) (by push_cast; exact c0_20)
  have f56 := flag_at 4004 (by decide) (by push_cast; exact c0_21) (by push_cast; exact c0_23)
  have f59 := flag_at 4005 (by decide) (by push_cast; exact c0_24) (by push_cast; exact c0_26)
  have f61 := flag_at 4006 (by decide) (by push_cast; exact c0_27) (by push_cast; exact c0_29)
  have f63 := flag_at 4091 (by decide) (by push_cast; exact c0_30) (by push_cast; exact c0_32)
  have f65 := flag_at 4122 (by decide) (by push_cast; exact c0_33) (by push_cast; exact c0_35)
  have f67 := flag_at 4166 (by decide) (by push_cast; exact c0_36) (by push_cast; exact c0_38)
  have f69 := flag_at 4192 (by decide) (by push_cast; exact c0_39) (by push_cast; exact c0_41)
  have f71 := flag_at 4194 (by decide) (by push_cast; exact c0_42) (by push_cast; exact c0_44)
  have f73 := flag_at 4195 (by decide) (by push_cast; exact c0_45) (by push_cast; exact c0_47)
  have f75 := flag_at 4206 (by decide) (by push_cast; exact c1_0) (by push_cast; exact c1_2)
  have f77 := flag_at 4215 (by decide) (by push_cast; exact c1_3) (by push_cast; exact c1_5)
  have f79 := flag_at 4218 (by decide) (by push_cast; exact c1_6) (by push_cast; exact c1_8)
  have f81 := flag_at 4222 (by decide) (by push_cast; exact c1_9) (by push_cast; exact c1_11)
  have f83 := flag_at 4240 (by decide) (by push_cast; exact c1_12) (by push_cast; exact c1_14)
  have f85 := flag_at 4263 (by decide) (by push_cast; exact c1_15) (by push_cast; exact c1_17)
  have f87 := flag_at 4288 (by decide) (by push_cast; exact c1_18) (by push_cast; exact c1_20)
  have f89 := flag_at 4338 (by decide) (by push_cast; exact c1_21) (by push_cast; exact c1_23)
  have f91 := flag_at 4422 (by decide) (by push_cast; exact c1_24) (by push_cast; exact c1_26)
  have e57 : w.v57 = if w.v2.val = 4210 ∨ w.v2.val = 4090 then 1 else 0 := by
    rw [sub_eq_zero.mp c1_29, f42, f44]
    by_cases a : w.v2.val = 4210
    · rw [a]
      decide
    · by_cases b : w.v2.val = 4090
      · rw [b]
        decide
      · simp only [a, b, ite_false, or_self, add_zero]
  have e92 : w.v92 = if w.v2.val ∈ nops then 1 else 0 := by
    rw [sub_eq_zero.mp c1_27, f59, f61, f63, f65, f67, f69, f71, f73, f75, f77, f79, f81, f83, f85,
      f87, f89, f91]
    generalize w.v2.val = n
    by_cases m : n ∈ nops
    · rw [ite_eq_left m]
      unfold nops at m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> decide
    · rw [ite_eq_right m]
      unfold nops at m
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at m
      simp only [m, ite_false, add_zero]
  refine ⟨?_, e57, f50, f46, f48, f52, f54, f56, e92⟩
  have sum := sub_eq_zero.mp c1_31
  rw [e57, e92, f46, f48, f50, f52, f54, f56] at sum
  by_contra out
  unfold handled at out
  rw [List.mem_append, not_or] at out
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  simp only [out, ite_false, or_self, add_zero] at sum
  exact absurd sum (by decide)

/-- Every argument is a word of four bytes, and the flags of the two arguments are equality tests
with small constants. -/
theorem arguments (row : constraints w) :
    Encodes [w.v3, w.v4, w.v5, w.v6] (toWord [w.v3, w.v4, w.v5, w.v6]) ∧
      Encodes [w.v7, w.v8, w.v9, w.v10] (toWord [w.v7, w.v8, w.v9, w.v10]) ∧
      w.v94 = (if toWord [w.v3, w.v4, w.v5, w.v6] = 0 then 1 else 0) ∧
      w.v96 = (if toWord [w.v3, w.v4, w.v5, w.v6] = 1 then 1 else 0) ∧
      w.v98 = (if toWord [w.v3, w.v4, w.v5, w.v6] = 2 then 1 else 0) ∧
      w.v100 = (if toWord [w.v7, w.v8, w.v9, w.v10] = 1 then 1 else 0) ∧
      w.v102 = (if toWord [w.v7, w.v8, w.v9, w.v10] = 3 then 1 else 0) := by
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, c1_32, -, c1_34, c1_35, -, c1_37, c1_38, -, c1_40, c1_41, -, c1_43, c1_44, -, c1_46,
    -⟩, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, c5_37, c5_38, c5_39, c5_40, c5_41, c5_42, c5_43, c5_44, -⟩, -⟩ :=
    row
  have g0 := flag_at (inv := w.v93) (res := w.v94) (x := w.v3 + ((w.v4 + w.v5) + w.v6) * 256)
    0 (by decide) (by rw [Nat.cast_zero, sub_zero]; exact c1_32)
    (by rw [Nat.cast_zero, sub_zero]; exact c1_34)
  have g1 := flag_at 1 (by decide) (by push_cast; exact c1_35) (by push_cast; exact c1_37)
  have g2 := flag_at 2 (by decide) (by push_cast; exact c1_38) (by push_cast; exact c1_40)
  have g3 := flag_at 1 (by decide) (by push_cast; exact c1_41) (by push_cast; exact c1_43)
  have g4 := flag_at 3 (by decide) (by push_cast; exact c1_44) (by push_cast; exact c1_46)
  simp only [small c5_37 c5_38 c5_39 c5_40 _ (show 0 < 256 by decide)] at g0
  simp only [small c5_37 c5_38 c5_39 c5_40 _ (show 1 < 256 by decide)] at g1
  simp only [small c5_37 c5_38 c5_39 c5_40 _ (show 2 < 256 by decide)] at g2
  simp only [small c5_41 c5_42 c5_43 c5_44 _ (show 1 < 256 by decide)] at g3
  simp only [small c5_41 c5_42 c5_43 c5_44 _ (show 3 < 256 by decide)] at g4
  exact ⟨encodes_limbs c5_37 c5_38 c5_39 c5_40 rfl, encodes_limbs c5_41 c5_42 c5_43 c5_44 rfl,
    g0, g1, g2, g3, g4⟩

/-- The register accesses of a row. Besides `$a3` it accesses no register, or the one register
whose flag is set. -/
theorem accesses_row (regs : Registers r w) {e : Outcome}
    (out : Encodes [w.v32, w.v33, w.v34, w.v35] e.a3)
    (pick : (w.v50 = 0 ∧ w.v56 = 0 ∧ w.v103 = 0 ∧ e.others = []) ∨
      (∃ v, w.v50 = 1 ∧ w.v56 = 0 ∧ w.v103 = 0 ∧ e.others = [(34, v)] ∧
        Encodes [w.v19, w.v20, w.v21, w.v22] v) ∨
      (∃ v, w.v50 = 0 ∧ w.v56 = 1 ∧ w.v103 = 0 ∧ e.others = [(6, v)] ∧
        Encodes [w.v19, w.v20, w.v21, w.v22] v) ∨
      (∃ v, w.v50 = 0 ∧ w.v56 = 0 ∧ w.v103 = 1 ∧ e.others = [(35, v)] ∧
        Encodes [w.v19, w.v20, w.v21, w.v22] v)) :
    Accesses [w.v0, w.v1] r e.accesses (linuxSends w) (linuxReceives w) := by
  have n0 : ((0 : F) ≠ 0) = False := by simp
  have n1 : ((1 : F) ≠ 0) = True := by simp
  unfold Registers at regs
  unfold Accesses Outcome.accesses
  rcases pick with ⟨a, b, c, o⟩ | ⟨v, a, b, c, o, enc⟩ | ⟨v, a, b, c, o, enc⟩ |
    ⟨v, a, b, c, o, enc⟩
  all_goals
    simp only [active, linuxSends, linuxReceives, a, b, c, List.filter_cons, List.filter_nil, n0,
      n1, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] at regs ⊢
    rw [o]
  · exact ⟨.cons ⟨_, _, _, rfl, regs _ List.mem_cons_self _ _ _ _ rfl 7 (by decide) rfl⟩ .nil,
      .cons ⟨_, rfl, out⟩ .nil⟩
  · exact ⟨.cons ⟨_, _, _, rfl, regs _ List.mem_cons_self _ _ _ _ rfl 34 (by decide) rfl⟩
      (.cons ⟨_, _, _, rfl, regs _ (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ _ rfl 7
        (by decide) rfl⟩ .nil), .cons ⟨_, rfl, enc⟩ (.cons ⟨_, rfl, out⟩ .nil)⟩
  · exact ⟨.cons ⟨_, _, _, rfl, regs _ List.mem_cons_self _ _ _ _ rfl 6 (by decide) rfl⟩
      (.cons ⟨_, _, _, rfl, regs _ (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ _ rfl 7
        (by decide) rfl⟩ .nil), .cons ⟨_, rfl, enc⟩ (.cons ⟨_, rfl, out⟩ .nil)⟩
  · exact ⟨.cons ⟨_, _, _, rfl, regs _ List.mem_cons_self _ _ _ _ rfl 35 (by decide) rfl⟩
      (.cons ⟨_, _, _, rfl, regs _ (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ _ rfl 7
        (by decide) rfl⟩ .nil), .cons ⟨_, rfl, enc⟩ (.cons ⟨_, rfl, out⟩ .nil)⟩

/-- The previous value of the shared access is the value of the register whose flag is set. -/
theorem shared (regs : Registers r w) :
    (w.v50 = 1 → Encodes [w.v15, w.v16, w.v17, w.v18] (r 34)) ∧
      (w.v56 = 1 → Encodes [w.v15, w.v16, w.v17, w.v18] (r 6)) ∧
      (w.v103 = 1 → Encodes [w.v15, w.v16, w.v17, w.v18] (r 35)) := by
  have one : decide ((1 : F) ≠ 0) = true := by decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact regs (w.v50, _) (List.mem_filter.mpr ⟨List.mem_cons_self, by rw [h]; exact one⟩)
      _ _ _ _ rfl 34 (by decide) rfl
  · exact regs (w.v56, _) (List.mem_filter.mpr
      ⟨List.mem_cons_of_mem _ List.mem_cons_self, by rw [h]; exact one⟩)
      _ _ _ _ rfl 6 (by decide) rfl
  · exact regs (w.v103, _) (List.mem_filter.mpr
      ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by rw [h]; exact one⟩)
      _ _ _ _ rfl 35 (by decide) rfl

/-- The byte comparison of two words. `f3` to `f0` select the highest byte in which they differ. -/
theorem compared {a0 a1 a2 a3 b0 b1 b2 b3 f0 f1 f2 f3 x y g res : F}
    (ha0 : a0.val ≤ 255) (ha1 : a1.val ≤ 255) (ha2 : a2.val ≤ 255)
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255)
    (k0 : f0 * (f0 - 1) = 0) (k1 : f1 * (f1 - 1) = 0) (k2 : f2 * (f2 - 1) = 0)
    (k3 : f3 * (f3 - 1) = 0)
    (total : (((f0 + f1) + f2) + f3) * ((((f0 + f1) + f2) + f3) - 1) = 0)
    (hg : g = ((f0 + f1) + f2) + f3)
    (e3 : (f3 - 1) * (a3 - b3) = 0) (e2 : ((f3 + f2) - 1) * (a2 - b2) = 0)
    (e1 : (((f3 + f2) + f1) - 1) * (a1 - b1) = 0)
    (e0 : ((((f3 + f2) + f1) + f0) - 1) * (a0 - b0) = 0)
    (hx : x = (((a3 * f3) + (a2 * f2)) + (a1 * f1)) + (a0 * f0))
    (hy : y = (((b3 * f3) + (b2 * f2)) + (b1 * f1)) + (b0 * f0))
    (bool : res * (res - 1) = 0) (less : res - 1 = 0 ↔ y.val < x.val)
    (more : ((1 - res) * g) - 1 = 0 ↔ (x * g).val < (y * g).val) :
    res = if num b0 b1 b2 b3 < num a0 a1 a2 a3 then 1 else 0 := by
  have two : (1 : F) + 1 ≠ 0 := by decide
  have z : (0 : F) - 1 ≠ 0 := by decide
  have neq : ∀ p q : F, (0 - 1) * (p - q) = 0 → p = q := fun p q h =>
    sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left z)
  have finish : ∀ p q : F, p = x → q = y → g = 1 →
      (res = 1 ∧ q.val < p.val) ∨ (res = 0 ∧ p.val < q.val) := by
    rintro p q rfl rfl rfl
    rw [mul_one, mul_one, mul_one] at more
    rcases bit bool with h | h
    · exact Or.inr ⟨h, more.mp (by rw [h]; decide)⟩
    · exact Or.inl ⟨h, less.mp (by rw [h]; decide)⟩
  rcases bit k3 with rfl | rfl <;> rcases bit k2 with rfl | rfl <;>
    rcases bit k1 with rfl | rfl <;> rcases bit k0 with rfl | rfl <;>
    simp only [zero_add, add_zero, mul_zero, mul_one] at total hg e3 e2 e1 e0 hx hy
  all_goals try (exfalso; revert total; decide)
  · have q3 := neq _ _ e3
    have q2 := neq _ _ e2
    have q1 := neq _ _ e1
    have q0 := neq _ _ e0
    rw [q3, q2, q1, q0, ite_eq_right (lt_irrefl _)]
    rw [hx, hy] at less
    exact (bit bool).resolve_right fun h => lt_irrefl _ (less.mp (by rw [h]; decide))
  · have q3 := neq _ _ e3
    have q2 := neq _ _ e2
    have q1 := neq _ _ e1
    rw [q3, q2, q1]
    rcases finish a0 b0 hx.symm hy.symm hg with ⟨h, lt⟩ | ⟨h, lt⟩
    · rw [h, ite_eq_left (by simp only [num]; omega)]
    · rw [h, ite_eq_right (by simp only [num]; omega)]
  · have q3 := neq _ _ e3
    have q2 := neq _ _ e2
    rw [q3, q2]
    rcases finish a1 b1 hx.symm hy.symm hg with ⟨h, lt⟩ | ⟨h, lt⟩
    · rw [h, ite_eq_left (by simp only [num]; omega)]
    · rw [h, ite_eq_right (by simp only [num]; omega)]
  · have q3 := neq _ _ e3
    rw [q3]
    rcases finish a2 b2 hx.symm hy.symm hg with ⟨h, lt⟩ | ⟨h, lt⟩
    · rw [h, ite_eq_left (by simp only [num]; omega)]
    · rw [h, ite_eq_right (by simp only [num]; omega)]
  · rcases finish a3 b3 hx.symm hy.symm hg with ⟨h, lt⟩ | ⟨h, lt⟩
    · rw [h, ite_eq_left (by simp only [num]; omega)]
    · rw [h, ite_eq_right (by simp only [num]; omega)]

/-- The row returns the outcome of a call: the value in its result columns, the value left in `$a3`
and the register accesses. `none` has no such row. -/
def Answers (r : ℕ → Isa.W) (w : LinuxRow) (o : Option Outcome) : Prop :=
  ∃ e, o = some e ∧ Encodes [w.v11, w.v12, w.v13, w.v14] e.v0 ∧
    Encodes [w.v32, w.v33, w.v34, w.v35] e.a3 ∧
    Accesses [w.v0, w.v1] r e.accesses (linuxSends w) (linuxReceives w)

/-- A row without a shared access. -/
theorem answers_plain (regs : Registers r w) (f50 : w.v50 = 0) (f56 : w.v56 = 0)
    (f103 : w.v103 = 0) {e : Outcome} (o : e.others = [])
    (val : Encodes [w.v11, w.v12, w.v13, w.v14] e.v0)
    (out : Encodes [w.v32, w.v33, w.v34, w.v35] e.a3) : Answers r w (some e) :=
  ⟨e, rfl, val, out, accesses_row regs out (Or.inl ⟨f50, f56, f103, o⟩)⟩

theorem brk_row (row : constraints w) (regs : Registers r w) (f50 : w.v50 = 1) (f56 : w.v56 = 0)
    (f103 : w.v103 = 0) : Answers r w (brk (toWord [w.v3, w.v4, w.v5, w.v6]) r) := by
  have old := (shared regs).1 f50
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨-, -, ⟨-, -, c2_2, c2_3, c2_4, c2_5, -, -, -, -, c2_10, c2_11, c2_12, c2_13, c2_14, c2_15,
    c2_16, c2_17, c2_18, c2_19, c2_20, c2_21, c2_22, c2_23, c2_24, c2_25, c2_26, c2_27, c2_28,
    c2_29, c2_30, c2_31, c2_32, c2_33, -⟩, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c5_37, c5_38, c5_39, c5_40, -⟩, ⟨-,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c6_25, c6_26, -, -, -,
    c6_30, -, c6_32, -⟩, -⟩ := row
  have f : w.v50 + w.v56 = 1 := by rw [f50, f56, add_zero]
  have e0 := same f c2_2
  have e1 := same f c2_3
  have e2 := same f c2_4
  have e3 := same f c2_5
  have new : Encodes [w.v19, w.v20, w.v21, w.v22] (r 34) := by rwa [e0, e1, e2, e3]
  obtain ⟨b0, b1, b2, -, eb⟩ := limbs_of new
  have g : w.v133 = ((w.v126 + w.v127) + w.v128) + w.v129 := by
    rw [f50, mul_one] at c2_15
    exact sub_eq_zero.mp c2_15
  have swap : ∀ p x : F, p * (w.v50 * x) = 0 → p * x = 0 := fun p x h => by
    rwa [f50, one_mul] at h
  rw [f50] at c6_25 c6_26
  rw [one_mul] at c6_25
  rw [mul_one, mul_one, mul_one] at c6_26
  have cmp := compared c5_37 c5_38 c5_39 b0 b1 b2 (on f50 c2_10) (on f50 c2_11) (on f50 c2_12)
    (on f50 c2_13) (on f50 c2_14) g (swap _ _ c2_16) (swap _ _ c2_17)
    (swap _ _ c2_18) (swap _ _ c2_19)
    (same f50 c2_20) (same f50 c2_21) c6_25 c6_26 c6_30
  have out : Encodes [w.v32, w.v33, w.v34, w.v35] 0 := by
    rw [on f50 c2_30, on f50 c2_31, on f50 c2_32, on f50 c2_33]
    exact Bridge.Alu.encodes_zero
  have arg : Encodes [w.v3, w.v4, w.v5, w.v6] (toWord [w.v3, w.v4, w.v5, w.v6]) :=
    encodes_limbs c5_37 c5_38 c5_39 c5_40 rfl
  have top := c6_32
  rw [f50, mul_one] at top
  have val : Encodes [w.v11, w.v12, w.v13, w.v14]
      (if (r 34).toNat < (toWord [w.v3, w.v4, w.v5, w.v6]).toNat then
        toWord [w.v3, w.v4, w.v5, w.v6] else r 34) := by
    rw [eb, toNat_word c5_37 c5_38 c5_39 c5_40]
    by_cases lt : num w.v19 w.v20 w.v21 w.v22 < num w.v3 w.v4 w.v5 w.v6
    · rw [ite_eq_left lt] at cmp ⊢
      rw [same cmp (on f50 c2_22), same cmp (on f50 c2_23), same cmp (on f50 c2_24),
        same cmp (on f50 c2_25)]
      exact arg
    · rw [ite_eq_right lt] at cmp ⊢
      have back : ∀ x y : F, (w.v132 - 1) * (x - y) = 0 → x = y := fun x y h => by
        rw [cmp] at h
        linear_combination -h
      rw [back _ _ (on f50 c2_26), back _ _ (on f50 c2_27), back _ _ (on f50 c2_28),
        back _ _ (on f50 c2_29)]
      exact old
  have low : (if (r 34).toNat < (toWord [w.v3, w.v4, w.v5, w.v6]).toNat then
      toWord [w.v3, w.v4, w.v5, w.v6] else r 34).toNat < inputFloor := by
    obtain ⟨c0, c1, c2, -, ec⟩ := limbs_of val
    rw [ec, inputFloor]
    simp only [num]
    omega
  exact ⟨_, ite_eq_left low, val, out,
    accesses_row regs out (Or.inr (Or.inl ⟨_, f50, f56, f103, rfl, new⟩))⟩

theorem write_row (row : constraints w) (regs : Registers r w) (f50 : w.v50 = 0)
    (f56 : w.v56 = 1) (f103 : w.v103 = 0) : Answers r w (some (write r)) := by
  have old := (shared regs).2.1 f56
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨-, -, ⟨-, -, c2_2, c2_3, c2_4, c2_5, -⟩, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, c4_18, c4_19, c4_20, c4_21, c4_22, c4_23, c4_24, c4_25, -⟩, -⟩ := row
  have f : w.v50 + w.v56 = 1 := by rw [f50, f56, zero_add]
  have new : Encodes [w.v19, w.v20, w.v21, w.v22] (r 6) := by
    rwa [same f c2_2, same f c2_3, same f c2_4, same f c2_5]
  have out : Encodes [w.v32, w.v33, w.v34, w.v35] 0 := by
    rw [on f56 c4_22, on f56 c4_23, on f56 c4_24, on f56 c4_25]
    exact Bridge.Alu.encodes_zero
  refine ⟨_, rfl, ?_, out, accesses_row regs out (Or.inr (Or.inr (Or.inl
    ⟨_, f50, f56, f103, rfl, new⟩)))⟩
  rw [same f56 c4_18, same f56 c4_19, same f56 c4_20, same f56 c4_21]
  exact new

theorem clone_row (row : constraints w) (regs : Registers r w) (f46 : w.v46 = 1)
    (f50 : w.v50 = 0) (f56 : w.v56 = 0) (f103 : w.v103 = 0) :
    Answers r w (some ⟨1, 0, []⟩) := by
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, c2_34, c2_35, c2_36, c2_37, c2_38, c2_39, c2_40, c2_41, -⟩, -⟩ := row
  refine answers_plain regs f50 f56 f103 rfl ?_ ?_
  · rw [same f46 c2_38, on f46 c2_39, on f46 c2_40, on f46 c2_41]
    exact encodes_byte 1 1 (by decide) (by decide)
  · rw [on f46 c2_34, on f46 c2_35, on f46 c2_36, on f46 c2_37]
    exact Bridge.Alu.encodes_zero

theorem exit_row (row : constraints w) (regs : Registers r w) (f48 : w.v48 = 1)
    (f50 : w.v50 = 0) (f56 : w.v56 = 0) (f103 : w.v103 = 0) :
    Answers r w (some ⟨0, 0, []⟩) := by
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, c2_42, c2_43, c2_44, c2_45, c2_46, c2_47⟩, ⟨c3_0,
    c3_1, -⟩, -⟩ := row
  refine answers_plain regs f50 f56 f103 rfl ?_ ?_
  · rw [on f48 c2_46, on f48 c2_47, on f48 c3_0, on f48 c3_1]
    exact Bridge.Alu.encodes_zero
  · rw [on f48 c2_42, on f48 c2_43, on f48 c2_44, on f48 c2_45]
    exact Bridge.Alu.encodes_zero

theorem nop_row (row : constraints w) (regs : Registers r w) (f92 : w.v92 = 1)
    (f50 : w.v50 = 0) (f56 : w.v56 = 0) (f103 : w.v103 = 0) :
    Answers r w (some ⟨0, 0, []⟩) := by
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, c5_26, c5_27, c5_28, c5_29, c5_30, c5_31, c5_32, c5_33, -⟩, -⟩ := row
  refine answers_plain regs f50 f56 f103 rfl ?_ ?_
  · rw [on f92 c5_30, on f92 c5_31, on f92 c5_32, on f92 c5_33]
    exact Bridge.Alu.encodes_zero
  · rw [on f92 c5_26, on f92 c5_27, on f92 c5_28, on f92 c5_29]
    exact Bridge.Alu.encodes_zero

/-- A factor `x - 1` with `x = 0` does not vanish. -/
theorem off {x y z : F} (h : x = 0) (e : (x - 1) * (y - z) = 0) : y = z := by
  rw [h] at e
  linear_combination -e

theorem off_zero {x y : F} (h : x = 0) (e : (x - 1) * y = 0) : y = 0 := by
  rw [h] at e
  linear_combination -e

/-- The columns of a failed call. -/
theorem failed (regs : Registers r w) (f50 : w.v50 = 0) (f56 : w.v56 = 0) (f103 : w.v103 = 0)
    (r0 : w.v11 = 255) (r1 : w.v12 = 255) (r2 : w.v13 = 255) (r3 : w.v14 = 255)
    (o0 : w.v32 = 9) (o1 : w.v33 = 0) (o2 : w.v34 = 0) (o3 : w.v35 = 0) :
    Answers r w (some badDescriptor) := by
  refine answers_plain regs f50 f56 f103 rfl ?_ ?_
  · rw [r0, r1, r2, r3]
    exact encodes_ones
  · rw [o0, o1, o2, o3]
    exact encodes_byte 9 9 (by decide) (by decide)

theorem read_row (row : constraints w) (regs : Registers r w) (f54 : w.v54 = 1)
    (f50 : w.v50 = 0) (f56 : w.v56 = 0) (f103 : w.v103 = 0) :
    Answers r w (some (read (toWord [w.v3, w.v4, w.v5, w.v6]))) := by
  obtain ⟨-, -, z, -⟩ := arguments row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c3_46, c3_47⟩, ⟨c4_0, c4_1, c4_2, c4_3,
    c4_4, c4_5, c4_6, c4_7, c4_8, c4_9, c4_10, c4_11, c4_12, c4_13, -⟩, -⟩ := row
  by_cases a : toWord [w.v3, w.v4, w.v5, w.v6] = 0
  · rw [ite_eq_left a] at z
    rw [read, ite_eq_left a]
    refine answers_plain regs f50 f56 f103 rfl ?_ ?_
    · rw [on z (on f54 c3_46), on z (on f54 c3_47), on z (on f54 c4_0), on z (on f54 c4_1)]
      exact Bridge.Alu.encodes_zero
    · rw [on z (on f54 c4_2), on z (on f54 c4_3), on z (on f54 c4_4), on z (on f54 c4_5)]
      exact Bridge.Alu.encodes_zero
  · rw [ite_eq_right a] at z
    rw [read, ite_eq_right a]
    exact failed regs f50 f56 f103 (off z (on f54 c4_6)) (off z (on f54 c4_7))
      (off z (on f54 c4_8)) (off z (on f54 c4_9)) (off z (on f54 c4_10)) (off_zero z (on f54 c4_11))
      (off_zero z (on f54 c4_12)) (off_zero z (on f54 c4_13))

theorem fcntl_row (row : constraints w) (regs : Registers r w) (f52 : w.v52 = 1)
    (f50 : w.v50 = 0) (f56 : w.v56 = 0) (f103 : w.v103 = 0) :
    Answers r w (some (fcntl (toWord [w.v3, w.v4, w.v5, w.v6])
      (toWord [w.v7, w.v8, w.v9, w.v10]))) := by
  obtain ⟨-, -, z0, z1, z2, c1, c3⟩ := arguments row
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨-, -, ⟨c2_0, c2_1, -⟩, ⟨-, -, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9, c3_10,
    c3_11, c3_12, c3_13, c3_14, c3_15, c3_16, c3_17, c3_18, c3_19, c3_20, c3_21, c3_22, c3_23,
    c3_24, c3_25, c3_26, c3_27, c3_28, c3_29, c3_30, c3_31, c3_32, c3_33, c3_34, c3_35, c3_36,
    c3_37, c3_38, c3_39, c3_40, c3_41, c3_42, c3_43, c3_44, c3_45, -⟩, -⟩ := row
  generalize toWord [w.v3, w.v4, w.v5, w.v6] = a at z0 z1 z2 ⊢
  generalize toWord [w.v7, w.v8, w.v9, w.v10] = c at c1 c3 ⊢
  rw [f52, one_mul] at c2_0 c2_1
  have d1 := sub_eq_zero.mp c2_0
  have d3 := sub_eq_zero.mp c2_1
  unfold fcntl
  by_cases is3 : c = 3
  · subst is3
    rw [ite_eq_right (by decide)] at c1
    rw [ite_eq_left rfl] at c3 ⊢
    rw [c3] at d3
    rw [c1] at d1
    have f : w.v105 + w.v104 = 1 := by rw [d1, d3, add_zero]
    by_cases a0 : a = 0
    · subst a0
      rw [ite_eq_left rfl] at z0 ⊢
      rw [ite_eq_right (by decide)] at z1 z2
      have s : (w.v94 + w.v96) + w.v98 = 1 := by rw [z0, z1, z2, add_zero, add_zero]
      refine answers_plain regs f50 f56 f103 rfl ?_ ?_
      · rw [on z0 (on d3 c3_18), on z0 (on d3 c3_19), on z0 (on d3 c3_20), on z0 (on d3 c3_21)]
        exact Bridge.Alu.encodes_zero
      · rw [on s (on f c3_34), on s (on f c3_35), on s (on f c3_36), on s (on f c3_37)]
        exact Bridge.Alu.encodes_zero
    · rw [ite_eq_right a0] at z0 ⊢
      by_cases a12 : a = 1 ∨ a = 2
      · rw [ite_eq_left a12]
        have s : w.v96 + w.v98 = 1 := by
          rcases a12 with rfl | rfl
          · rw [z1, z2]
            decide
          · rw [z1, z2]
            decide
        have t : (w.v94 + w.v96) + w.v98 = 1 := by rw [z0, zero_add, s]
        refine answers_plain regs f50 f56 f103 rfl ?_ ?_
        · rw [same s (on d3 c3_22), on s (on d3 c3_23), on s (on d3 c3_24), on s (on d3 c3_25)]
          exact encodes_byte 1 1 (by decide) (by decide)
        · rw [on t (on f c3_34), on t (on f c3_35), on t (on f c3_36), on t (on f c3_37)]
          exact Bridge.Alu.encodes_zero
      · rw [ite_eq_right a12]
        rw [not_or] at a12
        rw [ite_eq_right a12.1] at z1
        rw [ite_eq_right a12.2] at z2
        have t : (w.v94 + w.v96) + w.v98 = 0 := by rw [z0, z1, z2, add_zero, add_zero]
        exact failed regs f50 f56 f103 (off t (on d3 c3_26)) (off t (on d3 c3_27))
          (off t (on d3 c3_28)) (off t (on d3 c3_29)) (off t (on f c3_38)) (off_zero t (on f c3_39))
          (off_zero t (on f c3_40)) (off_zero t (on f c3_41))
  · rw [ite_eq_right is3] at c3 ⊢
    rw [c3] at d3
    by_cases is1 : c = 1
    · rw [ite_eq_left is1] at c1 ⊢
      rw [c1] at d1
      have f : w.v105 + w.v104 = 1 := by rw [d1, d3, zero_add]
      by_cases a012 : a = 0 ∨ a = 1 ∨ a = 2
      · rw [ite_eq_left a012]
        have t : (w.v94 + w.v96) + w.v98 = 1 := by
          rcases a012 with rfl | rfl | rfl
          all_goals
            rw [z0, z1, z2]
            decide
        have out : Encodes [w.v32, w.v33, w.v34, w.v35] 0 := by
          rw [on t (on f c3_34), on t (on f c3_35), on t (on f c3_36), on t (on f c3_37)]
          exact Bridge.Alu.encodes_zero
        refine answers_plain regs f50 f56 f103 rfl ?_ out
        rcases a012 with rfl | rfl | rfl
        · rw [ite_eq_left rfl] at z0
          rw [on z0 (on d1 c3_2), on z0 (on d1 c3_3), on z0 (on d1 c3_4), on z0 (on d1 c3_5)]
          exact Bridge.Alu.encodes_zero
        · rw [ite_eq_left rfl] at z1
          rw [same z1 (on d1 c3_6), on z1 (on d1 c3_7), on z1 (on d1 c3_8), on z1 (on d1 c3_9)]
          exact encodes_byte 1 1 (by decide) (by decide)
        · rw [ite_eq_left rfl] at z2
          rw [same z2 (on d1 c3_10), on z2 (on d1 c3_11), on z2 (on d1 c3_12), on z2 (on d1 c3_13)]
          exact encodes_byte 2 2 (by decide) (by decide)
      · rw [ite_eq_right a012]
        simp only [not_or] at a012
        rw [ite_eq_right a012.1] at z0
        rw [ite_eq_right a012.2.1] at z1
        rw [ite_eq_right a012.2.2] at z2
        have t : (w.v94 + w.v96) + w.v98 = 0 := by rw [z0, z1, z2, add_zero, add_zero]
        exact failed regs f50 f56 f103 (off t (on d1 c3_14)) (off t (on d1 c3_15))
          (off t (on d1 c3_16)) (off t (on d1 c3_17)) (off t (on f c3_38)) (off_zero t (on f c3_39))
          (off_zero t (on f c3_40)) (off_zero t (on f c3_41))
    · rw [ite_eq_right is1] at c1 ⊢
      have t : w.v102 + w.v100 = 0 := by rw [c1, c3, add_zero]
      exact failed regs f50 f56 f103 (off t (on f52 c3_30)) (off t (on f52 c3_31))
        (off t (on f52 c3_32)) (off t (on f52 c3_33)) (off t (on f52 c3_42))
        (off_zero t (on f52 c3_43))
        (off_zero t (on f52 c3_44)) (off_zero t (on f52 c3_45))

theorem bit_nat {x : F} (h : x * (x - 1) = 0) : ∃ n : ℕ, n ≤ 1 ∧ x = ((n : ℕ) : F) := by
  rcases bit h with rfl | rfl
  · exact ⟨0, by omega, by rw [Nat.cast_zero]⟩
  · exact ⟨1, le_refl _, by rw [Nat.cast_one]⟩

/-- The size columns hold the second argument rounded up to a page. `p` and `q` are the bits of
its second byte, `z` tells whether the offset in the page is zero and `c0`, `c1` are carries. -/
theorem sized {b0 b1 b2 b3 p0 p1 p2 p3 q0 q1 q2 q3 inv z c0 c1 s0 s1 s2 s3 : F}
    (hb0 : b0.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255)
    (k0 : p0 * (p0 - 1) = 0) (k1 : p1 * (p1 - 1) = 0) (k2 : p2 * (p2 - 1) = 0)
    (k3 : p3 * (p3 - 1) = 0) (k4 : q0 * (q0 - 1) = 0) (k5 : q1 * (q1 - 1) = 0)
    (k6 : q2 * (q2 - 1) = 0) (k7 : q3 * (q3 - 1) = 0)
    (hb1 : b1 = (((p0 + p1 * 2) + p2 * 4) + p3 * 8) + ((((q0 + q1 * 2) + q2 * 4) + q3 * 8) * 16))
    (t1 : (1 - inv * (b0 + (((p0 + p1 * 2) + p2 * 4) + p3 * 8) * 256)) - z = 0)
    (t2 : z * (b0 + (((p0 + p1 * 2) + p2 * 4) + p3 * 8) * 256) = 0)
    (e0 : c0 * (c0 - 1) = 0) (e1 : c1 * (c1 - 1) = 0) (h0 : s0 = 0)
    (h1 : s1 = (((((q0 + q1 * 2) + q2 * 4) + q3 * 8) * 16) + (1 - z) * 16) - c0 * 256)
    (h2 : s2 = (b2 + c0) - c1 * 256) (h3 : s3 = b3 + c1)
    (r1 : s1.val ≤ 255) (r2 : s2.val ≤ 255) (r3 : s3.val ≤ 255) :
    num s0 s1 s2 s3 = pages (num b0 b1 b2 b3) := by
  have zero := zero_flag t1 t2
  obtain ⟨m0, l0, rfl⟩ := bit_nat k0
  obtain ⟨m1, l1, rfl⟩ := bit_nat k1
  obtain ⟨m2, l2, rfl⟩ := bit_nat k2
  obtain ⟨m3, l3, rfl⟩ := bit_nat k3
  obtain ⟨n0, l4, rfl⟩ := bit_nat k4
  obtain ⟨n1, l5, rfl⟩ := bit_nat k5
  obtain ⟨n2, l6, rfl⟩ := bit_nat k6
  obtain ⟨n3, l7, rfl⟩ := bit_nat k7
  obtain ⟨d0, l8, rfl⟩ := bit_nat e0
  obtain ⟨d1, l9, rfl⟩ := bit_nat e1
  have lo : ((((m0 : ℕ) : F) + ((m1 : ℕ) : F) * 2) + ((m2 : ℕ) : F) * 4) + ((m3 : ℕ) : F) * 8 =
      ((m0 + m1 * 2 + m2 * 4 + m3 * 8 : ℕ) : F) := by push_cast; ring
  have hi : ((((n0 : ℕ) : F) + ((n1 : ℕ) : F) * 2) + ((n2 : ℕ) : F) * 4) + ((n3 : ℕ) : F) * 8 =
      ((n0 + n1 * 2 + n2 * 4 + n3 * 8 : ℕ) : F) := by push_cast; ring
  rw [lo] at hb1 zero
  rw [hi] at hb1 h1
  generalize hm : m0 + m1 * 2 + m2 * 4 + m3 * 8 = m at hb1 zero
  generalize hn : n0 + n1 * 2 + n2 * 4 + n3 * 8 = n at hb1 h1
  have v1 : b1.val = m + n * 16 := by
    have e : b1 = ((m + n * 16 : ℕ) : F) := by
      rw [hb1]
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt (show _ < 2130706433 by omega)]
  have offset : b0 + ((m : ℕ) : F) * 256 = ((b0.val + m * 256 : ℕ) : F) := by
    push_cast [ZMod.natCast_zmod_val]
    ring
  have test : z = if b0.val + m * 256 = 0 then 1 else 0 := by
    rw [zero, offset]
    have iff : ((b0.val + m * 256 : ℕ) : F) = 0 ↔ b0.val + m * 256 = 0 := by
      constructor
      · intro h
        exact natCast_inj (by omega) (by omega) (h.trans Nat.cast_zero.symm)
      · intro h
        rw [h, Nat.cast_zero]
    simp only [iff]
  have v2 : s2.val + d1 * 256 = b2.val + d0 := by
    refine natCast_inj (by omega) (by omega) ?_
    push_cast [ZMod.natCast_zmod_val]
    rw [h2]
    ring
  have v3 : s3.val = b3.val + d1 := by
    refine natCast_inj (by omega) (by omega) ?_
    push_cast [ZMod.natCast_zmod_val]
    exact h3
  have v4 : s1.val + d0 * 256 = n * 16 + (if b0.val + m * 256 = 0 then 0 else 16) := by
    refine natCast_inj (by omega) (by split <;> omega) ?_
    push_cast [ZMod.natCast_zmod_val]
    rw [h1, test]
    split <;> ring
  have v0 : s0.val = 0 := by rw [h0, ZMod.val_zero]
  simp only [num, pages, v0, v1, v3]
  split at v4 <;> omega

theorem mmap_row (row : constraints w) (regs : Registers r w) (f57 : w.v57 = 1)
    (f50 : w.v50 = 0) (f56 : w.v56 = 0) :
    Answers r w (mmap (toWord [w.v3, w.v4, w.v5, w.v6]) (toWord [w.v7, w.v8, w.v9, w.v10]) r) := by
  obtain ⟨arg, -, z0, -⟩ := arguments row
  have heap := (shared regs).2.2
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c1_47⟩, -, -, ⟨-, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c4_26, c4_27, c4_28, c4_29, c4_30, c4_31,
    c4_32, c4_33, c4_34, c4_35, -, c4_37, c4_38, c4_39, c4_40, c4_41, c4_42, c4_43, c4_44, c4_45,
    c4_46, c4_47⟩, ⟨-, c5_1, c5_2, c5_3, c5_4, -, c5_6, c5_7, c5_8, c5_9, -, -, -, -, c5_14, c5_15,
    c5_16, c5_17, c5_18, c5_19, c5_20, c5_21, c5_22, c5_23, c5_24, c5_25, -, -, -, -, -, -, -, -, -,
    -, -, c5_37, c5_38, c5_39, c5_40, c5_41, c5_42, c5_43, c5_44, -⟩, -, ⟨-, -, -, c7_3, c7_4, c7_5,
    c7_6, -, -, -, -, -, -, -, -, c7_15, c7_16, c7_17, c7_18, -, -, -, -, -, -, -, -, c7_27, c7_28,
    c7_29, c7_30, -, c7_32, -, c7_34, -, c7_36, -, c7_38, -⟩, -⟩ := row
  have f103 : w.v103 = w.v94 := by
    rw [f57, one_mul] at c1_47
    exact sub_eq_zero.mp c1_47
  have b1 := gated f57 c7_4
  have b2 := gated f57 c7_5
  have b3 := gated f57 c7_6
  have b0 := gated f57 c7_3
  have g0 := same f57 c4_34
  have s1 := same f57 c4_41
  rw [f57, one_mul] at s1
  have size := sized c5_41 c5_43 c5_44 (on f57 c4_26) (on f57 c4_27) (on f57 c4_28) (on f57 c4_29)
    (on f57 c4_30) (on f57 c4_31) (on f57 c4_32) (on f57 c4_33) g0 (on f57 c4_35) (on f57 c4_37)
    (on f57 c4_38) (on f57 c4_39) (on f57 c4_40) s1 (same f57 c4_42) (same f57 c4_43) b1 b2 b3
  have top := c7_36
  rw [f57, mul_one] at top
  have end3 := c7_38
  rw [f57, mul_one] at end3
  have out : Encodes [w.v32, w.v33, w.v34, w.v35] 0 := by
    rw [on f57 c5_22, on f57 c5_23, on f57 c5_24, on f57 c5_25]
    exact Bridge.Alu.encodes_zero
  have sizeNat : (toWord [w.v116, w.v117, w.v118, w.v119]).toNat =
      pages (toWord [w.v7, w.v8, w.v9, w.v10]).toNat := by
    rw [toNat_word b0 b1 b2 b3, toNat_word c5_41 c5_42 c5_43 c5_44, size]
  have sizeLow : pages (toWord [w.v7, w.v8, w.v9, w.v10]).toNat < inputFloor := by
    rw [← sizeNat, toNat_word b0 b1 b2 b3, inputFloor]
    simp only [num]
    omega
  have total : ∀ x : Isa.W, x.toNat < inputFloor →
      x + toWord [w.v116, w.v117, w.v118, w.v119] = toWord [w.v122, w.v123, w.v124, w.v125] →
      x.toNat + pages (toWord [w.v7, w.v8, w.v9, w.v10]).toNat =
        (toWord [w.v122, w.v123, w.v124, w.v125]).toNat := by
    intro x hx sum
    unfold inputFloor at hx sizeLow
    rw [← sum, BitVec.toNat_add, sizeNat, Nat.mod_eq_of_lt (by omega)]
  unfold mmap
  by_cases a : toWord [w.v3, w.v4, w.v5, w.v6] = 0
  · rw [ite_eq_left a] at z0
    have f : w.v103 = 1 := f103.trans z0
    have old := heap f
    obtain ⟨o0, o1, o2, o3, eo⟩ := limbs_of old
    have t0 := gated f c7_15
    have t1 := gated f c7_16
    have t2 := gated f c7_17
    have t3 := gated f c7_18
    have sum := carries o0 o1 o2 o3 b0 b1 b2 b3 t0 t1 t2 t3 (on f c4_44) (on f c4_45) (on f c4_46)
      (on f c4_47) rfl rfl rfl rfl
    rw [old.2] at sum
    have startTop := c7_32
    rw [f, mul_one] at startTop
    have startLow : (r 35).toNat < inputFloor := by
      rw [eo, inputFloor]
      simp only [num]
      omega
    have ends := total _ startLow sum
    have low : (toWord [w.v122, w.v123, w.v124, w.v125]).toNat < inputFloor := by
      rw [toNat_word t0 t1 t2 t3, inputFloor]
      simp only [num]
      omega
    have new : Encodes [w.v19, w.v20, w.v21, w.v22]
        (BitVec.ofNat 32 ((r 35).toNat + pages (toWord [w.v7, w.v8, w.v9, w.v10]).toNat)) := by
      rw [same f c5_6, same f c5_7, same f c5_8, same f c5_9, ends, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      exact encodes_limbs t0 t1 t2 t3 rfl
    simp only [a, ite_true]
    rw [ite_eq_left ⟨startLow, sizeLow, by rw [ends]; exact low⟩]
    refine ⟨_, rfl, ?_, out, accesses_row regs out (Or.inr (Or.inr (Or.inr
      ⟨_, f50, f56, f, rfl, new⟩)))⟩
    rw [← same f c5_14, ← same f c5_15, ← same f c5_16, ← same f c5_17]
    exact old
  · rw [ite_eq_right a] at z0
    have f : w.v103 = 0 := f103.trans z0
    have g : w.v57 - w.v103 = 1 := by rw [f57, f, sub_zero]
    have t0 := gated g c7_27
    have t1 := gated g c7_28
    have t2 := gated g c7_29
    have t3 := gated g c7_30
    have sum := carries c5_37 c5_38 c5_39 c5_40 b0 b1 b2 b3 t0 t1 t2 t3 (on g c5_1) (on g c5_2)
      (on g c5_3) (on g c5_4) rfl rfl rfl rfl
    have startTop := c7_34
    rw [g, mul_one] at startTop
    have startLow : (toWord [w.v3, w.v4, w.v5, w.v6]).toNat < inputFloor := by
      rw [toNat_word c5_37 c5_38 c5_39 c5_40, inputFloor]
      simp only [num]
      omega
    have ends := total _ startLow sum
    have low : (toWord [w.v122, w.v123, w.v124, w.v125]).toNat < inputFloor := by
      rw [toNat_word t0 t1 t2 t3, inputFloor]
      simp only [num]
      omega
    simp only [a, ite_false]
    rw [ite_eq_left ⟨startLow, sizeLow, by rw [ends]; exact low⟩]
    refine answers_plain regs f50 f56 f rfl ?_ out
    rw [← off z0 (on f57 c5_18), ← off z0 (on f57 c5_19), ← off z0 (on f57 c5_20),
      ← off z0 (on f57 c5_21)]
    exact arg

/-- Only `mmap` accesses HEAP. -/
theorem unmapped (row : constraints w) (f57 : w.v57 = 0) : w.v103 = 0 := by
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 constraints_4
    constraints_5 constraints_6 constraints_7 constraints_8 at row
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c1_47⟩, -⟩ := row
  rw [f57, zero_mul, sub_zero] at c1_47
  exact c1_47

/-- Every row answers the call that its identifier and its two arguments name. -/
theorem answers (row : constraints w) (regs : Registers r w) :
    Answers r w (call w.v2.val (toWord [w.v3, w.v4, w.v5, w.v6])
      (toWord [w.v7, w.v8, w.v9, w.v10]) r) := by
  obtain ⟨mem, f57, f50, f46, f48, f52, f54, f56, f92⟩ := decoded row
  unfold call
  generalize w.v2.val = n at *
  by_cases c0 : n = 4210 ∨ n = 4090
  · rw [ite_eq_left c0] at f57 ⊢
    rw [ite_eq_right (by omega)] at f50 f56
    exact mmap_row row regs f57 f50 f56
  rw [ite_eq_right c0] at f57 ⊢
  have f103 := unmapped row f57
  by_cases c1 : n = 4045
  · rw [ite_eq_left c1] at f50 ⊢
    rw [ite_eq_right (by omega)] at f56
    exact brk_row row regs f50 f56 f103
  rw [ite_eq_right c1] at f50 ⊢
  by_cases c2 : n = 4120
  · rw [ite_eq_left c2] at f46 ⊢
    rw [ite_eq_right (by omega)] at f56
    exact clone_row row regs f46 f50 f56 f103
  rw [ite_eq_right c2]
  by_cases c3 : n = 4246
  · rw [ite_eq_left c3] at f48 ⊢
    rw [ite_eq_right (by omega)] at f56
    exact exit_row row regs f48 f50 f56 f103
  rw [ite_eq_right c3]
  by_cases c4 : n = 4055
  · rw [ite_eq_left c4] at f52 ⊢
    rw [ite_eq_right (by omega)] at f56
    exact fcntl_row row regs f52 f50 f56 f103
  rw [ite_eq_right c4]
  by_cases c5 : n = 4003
  · rw [ite_eq_left c5] at f54 ⊢
    rw [ite_eq_right (by omega)] at f56
    exact read_row row regs f54 f50 f56 f103
  rw [ite_eq_right c5]
  by_cases c6 : n = 4004
  · rw [ite_eq_left c6] at f56 ⊢
    exact write_row row regs f50 f56 f103
  rw [ite_eq_right c6] at f56 ⊢
  have c7 : n ∈ nops := by
    unfold handled at mem
    rcases List.mem_append.mp mem with m | m
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      omega
    · exact m
  rw [ite_eq_left c7] at f92 ⊢
  exact nop_row row regs f92 f50 f56 f103

/-- A SysLinux row performs one call of the model. It receives the shard, the clock, the
identifier and both arguments on the Syscall bus, and the shard, the clock, the halves of the
returned value and the halves of both arguments on the SyscallResult bus. The model accepts the
call, the returned value and the value left in `$a3` are those of the model, and the register
accesses of the row are those of the model with the values that the model reads and leaves. -/
theorem linux_row (row : constraints w) (regs : Registers r w) :
    ∃ sh clk : F, ∃ id : ℕ, ∃ a0 a1 : Isa.W, ∃ e : Outcome, id < 65536 ∧
      call id a0 a1 r = some e ∧
      linuxCall w = (1, message [sh, clk] id a0 a1) ∧
      linuxResult w = (1, [sh, clk] ++ halves e.v0 ++ halves a0 ++ halves a1) ∧
      Accesses [sh, clk] r e.accesses (linuxSends w) (linuxReceives w) := by
  obtain ⟨e, he, val, -, acc⟩ := answers row regs
  obtain ⟨a0, a1, -⟩ := arguments row
  have small : w.v2.val < 65536 := by
    have mem := (decoded row).1
    have all : ∀ n ∈ handled, n < 65536 := by decide
    exact all _ mem
  refine ⟨w.v0, w.v1, w.v2.val, _, _, e, small, he, ?_, ?_, acc⟩
  · rw [linuxCall, word_field a0, word_field a1, message, ZMod.natCast_zmod_val]
    rfl
  · rw [linuxResult, ← halves_field val, ← halves_field a0, ← halves_field a1]
    rfl

end ZirenDet.Receivers
