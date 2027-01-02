import Projects.Ziren.ZkmCoreMachine.Syscall.Extraction
import Projects.Ziren.ZkmCoreMachine.Syscall.Model

/-! The gadgets of the SyscallInstrs row: the decoded call, the operands that the Program table
fixes and the canonical range of an argument. -/

namespace ZirenDet.Syscall
open ZirenDet ZirenDet.Step
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes num toNat_word encodes_limbs bit)
open ZirenDet.Chips.SyscallInstrs.SyscallInstrs
  (constraints constraints_0 constraints_1 constraints_2 constraints_3)

/-- The premises of one row. The row satisfies the constraints of the chip, its instruction is
in a Program table that holds SYSCALL in the executor form, it receives the program counters of
`s`, its register reads return the registers of `s`, a call that does not halt is not in a
delay slot, and the address after the delay slot is a canonical field element. -/
structure Premises (T : List (List F)) (s : Isa.State) (w : Row) : Prop where
  row : constraints w
  table : Table T
  lookup : fetch w ∈ T
  state : At s (stateReceive w)
  registers : ∀ m ∈ memorySends w, Holds s m
  sequential : ¬ Halts (s.reg 2) → s.nextPc = s.pc + 4
  room : s.nextPc.toNat + 4 < 2130706433

/-- The zero test of a field element. -/
theorem zero_flag {inv res x : F} (h1 : ((1 : F) - inv * x) - res = 0) (h2 : res * x = 0) :
    res = if x = 0 then 1 else 0 := by
  by_cases h : x = 0
  · rw [ite_eq_left h]
    rw [h] at h1
    linear_combination -h1
  · rw [ite_eq_right h]
    exact (mul_eq_zero.mp h2).resolve_right h

/-- The test of a 16-bit value against a constant. -/
theorem decode {inv res x : F} {n : ℕ} (k : ℕ) (hn : n < 65536) (hk : k < 65536)
    (hx : x = (n : F)) (h1 : ((1 : F) - inv * (x - (k : F))) - res = 0)
    (h2 : res * (x - (k : F)) = 0) : res = if n = k then 1 else 0 := by
  have same : (x - (k : F) = 0) ↔ n = k := by
    rw [hx, sub_eq_zero]
    exact ⟨natCast_inj (by omega) (by omega), fun e => by rw [e]⟩
  rw [zero_flag h1 h2]
  simp only [same]

/-- The bytes of an encoded word. -/
theorem limbs_of {a b c d : F} {x : Isa.W} (h : Encodes [a, b, c, d] x) :
    a.val ≤ 255 ∧ b.val ≤ 255 ∧ c.val ≤ 255 ∧ d.val ≤ 255 ∧ x.toNat = num a b c d := by
  obtain ⟨le, rfl⟩ := h
  have ha := le a (by simp)
  have hb := le b (by simp)
  have hc := le c (by simp)
  have hd := le d (by simp)
  exact ⟨ha, hb, hc, hd, toNat_word ha hb hc hd⟩

/-- The fields of a syscall code. -/
theorem code_fields {a b c d : F} {x : Isa.W} (h : Encodes [a, b, c, d] x) :
    ident x = a.val + 256 * b.val ∧ a + b * 256 = ((ident x : ℕ) : F) ∧ tableByte x = c.val ∧
      cycles x = d.val := by
  obtain ⟨ha, hb, hc, hd, e⟩ := limbs_of h
  have id : ident x = a.val + 256 * b.val := by
    rw [ident, e]
    simp only [num]
    omega
  refine ⟨id, ?_, ?_, ?_⟩
  · rw [id]
    push_cast [ZMod.natCast_zmod_val]
    ring
  · rw [tableByte, e]
    simp only [num]
    omega
  · rw [cycles, e]
    simp only [num]
    omega

/-- The two halves of an encoded word. -/
theorem halves_field {a b c d : F} {x : Isa.W} (h : Encodes [a, b, c, d] x) :
    [a + b * 256, c + d * 256] = halves x := by
  obtain ⟨ha, hb, hc, hd, e⟩ := limbs_of h
  have lo : x.toNat % 65536 = a.val + 256 * b.val := by
    rw [e]
    simp only [num]
    omega
  have hi : x.toNat / 65536 = c.val + 256 * d.val := by
    rw [e]
    simp only [num]
    omega
  simp only [halves, lo, hi, List.cons.injEq, and_true]
  constructor <;> (push_cast [ZMod.natCast_zmod_val]; ring)

/-- The range check of an argument that is sent as a field element: the word is below the
field modulus. -/
theorem canonical {a b c d m : F} (ha : a.val ≤ 255) (hb : b.val ≤ 255) (hc : c.val ≤ 255)
    (hm : m * (m - 1) = 0) (top : m * (d - 127) = 0) (low : m * ((a + b) + c) = 0)
    (range : (d * (1 - m)).val < 127) : num a b c d < 2130706433 := by
  rcases bit hm with rfl | rfl
  · rw [sub_zero, mul_one] at range
    simp only [num]
    omega
  · rw [one_mul] at top low
    have hd : d = 127 := sub_eq_zero.mp top
    have s1 : (a + b).val = a.val + b.val :=
      ZMod.val_add_of_lt (show a.val + b.val < 2130706433 by omega)
    have s2 : ((a + b) + c).val = a.val + b.val + c.val := by
      rw [ZMod.val_add_of_lt (show (a + b).val + c.val < 2130706433 by omega), s1]
    rw [low, ZMod.val_zero] at s2
    have d127 : d.val = 127 := by
      rw [hd]
      decide
    simp only [num]
    omega

/-- The field value of a word below the modulus. -/
theorem word_val {a b c d : F} (lt : num a b c d < 2130706433) :
    (((a + b * 256) + c * 65536) + d * 16777216).val = num a b c d := by
  have cast : ((a + b * 256) + c * 65536) + d * 16777216 = ((num a b c d : ℕ) : F) := by
    simp only [num]
    push_cast [ZMod.natCast_zmod_val]
    ring
  rw [cast, ZMod.val_natCast_of_lt lt]

/-- A one-hot bitmap that selects the index `x`. -/
theorem one_hot {b0 b1 b2 b3 b4 b5 b6 b7 x : F}
    (h0 : b0 * (b0 - 1) = 0) (h1 : b1 * (b1 - 1) = 0) (h2 : b2 * (b2 - 1) = 0)
    (h3 : b3 * (b3 - 1) = 0) (h4 : b4 * (b4 - 1) = 0) (h5 : b5 * (b5 - 1) = 0)
    (h6 : b6 * (b6 - 1) = 0) (h7 : b7 * (b7 - 1) = 0)
    (sum : ((((((b0 + b1) + b2) + b3) + b4) + b5) + b6) + b7 = 1)
    (x0 : b0 * x = 0) (x1 : b1 * (x - 1) = 0) (x2 : b2 * (x - 2) = 0) (x3 : b3 * (x - 3) = 0)
    (x4 : b4 * (x - 4) = 0) (x5 : b5 * (x - 5) = 0) (x6 : b6 * (x - 6) = 0)
    (x7 : b7 * (x - 7) = 0) :
    (x.val = 0 ∧ b0 = 1 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 0) ∨
      (x.val = 1 ∧ b0 = 0 ∧ b1 = 1 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 0) ∨
      (x.val = 2 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 1 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 0) ∨
      (x.val = 3 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 1 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 0) ∨
      (x.val = 4 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 1 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 0) ∨
      (x.val = 5 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 1 ∧ b6 = 0 ∧ b7 = 0) ∨
      (x.val = 6 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 1 ∧ b7 = 0) ∨
      (x.val = 7 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 1) := by
  have x0' : b0 * (x - 0) = 0 := by rwa [sub_zero]
  have some : b0 = 1 ∨ b1 = 1 ∨ b2 = 1 ∨ b3 = 1 ∨ b4 = 1 ∨ b5 = 1 ∨ b6 = 1 ∨ b7 = 1 := by
    by_contra none
    simp only [not_or] at none
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := none
    rw [(bit h0).resolve_right n0, (bit h1).resolve_right n1, (bit h2).resolve_right n2,
      (bit h3).resolve_right n3, (bit h4).resolve_right n4, (bit h5).resolve_right n5,
      (bit h6).resolve_right n6, (bit h7).resolve_right n7] at sum
    exact absurd sum (by decide)
  rcases some with e | e | e | e | e | e | e | e
  · have hx : x = 0 := by
      rw [e, one_mul] at x0'
      exact sub_eq_zero.mp x0'
    have z1 : b1 = 0 := (mul_eq_zero.mp x1).resolve_right (by rw [hx]; decide)
    have z2 : b2 = 0 := (mul_eq_zero.mp x2).resolve_right (by rw [hx]; decide)
    have z3 : b3 = 0 := (mul_eq_zero.mp x3).resolve_right (by rw [hx]; decide)
    have z4 : b4 = 0 := (mul_eq_zero.mp x4).resolve_right (by rw [hx]; decide)
    have z5 : b5 = 0 := (mul_eq_zero.mp x5).resolve_right (by rw [hx]; decide)
    have z6 : b6 = 0 := (mul_eq_zero.mp x6).resolve_right (by rw [hx]; decide)
    have z7 : b7 = 0 := (mul_eq_zero.mp x7).resolve_right (by rw [hx]; decide)
    exact Or.inl ⟨by rw [hx]; decide, e, z1, z2, z3, z4, z5, z6, z7⟩
  · have hx : x = 1 := by
      rw [e, one_mul] at x1
      exact sub_eq_zero.mp x1
    have z0 : b0 = 0 := (mul_eq_zero.mp x0').resolve_right (by rw [hx]; decide)
    have z2 : b2 = 0 := (mul_eq_zero.mp x2).resolve_right (by rw [hx]; decide)
    have z3 : b3 = 0 := (mul_eq_zero.mp x3).resolve_right (by rw [hx]; decide)
    have z4 : b4 = 0 := (mul_eq_zero.mp x4).resolve_right (by rw [hx]; decide)
    have z5 : b5 = 0 := (mul_eq_zero.mp x5).resolve_right (by rw [hx]; decide)
    have z6 : b6 = 0 := (mul_eq_zero.mp x6).resolve_right (by rw [hx]; decide)
    have z7 : b7 = 0 := (mul_eq_zero.mp x7).resolve_right (by rw [hx]; decide)
    exact Or.inr (Or.inl ⟨by rw [hx]; decide, z0, e, z2, z3, z4, z5, z6, z7⟩)
  · have hx : x = 2 := by
      rw [e, one_mul] at x2
      exact sub_eq_zero.mp x2
    have z0 : b0 = 0 := (mul_eq_zero.mp x0').resolve_right (by rw [hx]; decide)
    have z1 : b1 = 0 := (mul_eq_zero.mp x1).resolve_right (by rw [hx]; decide)
    have z3 : b3 = 0 := (mul_eq_zero.mp x3).resolve_right (by rw [hx]; decide)
    have z4 : b4 = 0 := (mul_eq_zero.mp x4).resolve_right (by rw [hx]; decide)
    have z5 : b5 = 0 := (mul_eq_zero.mp x5).resolve_right (by rw [hx]; decide)
    have z6 : b6 = 0 := (mul_eq_zero.mp x6).resolve_right (by rw [hx]; decide)
    have z7 : b7 = 0 := (mul_eq_zero.mp x7).resolve_right (by rw [hx]; decide)
    exact Or.inr (Or.inr (Or.inl ⟨by rw [hx]; decide, z0, z1, e, z3, z4, z5, z6, z7⟩))
  · have hx : x = 3 := by
      rw [e, one_mul] at x3
      exact sub_eq_zero.mp x3
    have z0 : b0 = 0 := (mul_eq_zero.mp x0').resolve_right (by rw [hx]; decide)
    have z1 : b1 = 0 := (mul_eq_zero.mp x1).resolve_right (by rw [hx]; decide)
    have z2 : b2 = 0 := (mul_eq_zero.mp x2).resolve_right (by rw [hx]; decide)
    have z4 : b4 = 0 := (mul_eq_zero.mp x4).resolve_right (by rw [hx]; decide)
    have z5 : b5 = 0 := (mul_eq_zero.mp x5).resolve_right (by rw [hx]; decide)
    have z6 : b6 = 0 := (mul_eq_zero.mp x6).resolve_right (by rw [hx]; decide)
    have z7 : b7 = 0 := (mul_eq_zero.mp x7).resolve_right (by rw [hx]; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hx]; decide, z0, z1, z2, e, z4, z5, z6, z7⟩)))
  · have hx : x = 4 := by
      rw [e, one_mul] at x4
      exact sub_eq_zero.mp x4
    have z0 : b0 = 0 := (mul_eq_zero.mp x0').resolve_right (by rw [hx]; decide)
    have z1 : b1 = 0 := (mul_eq_zero.mp x1).resolve_right (by rw [hx]; decide)
    have z2 : b2 = 0 := (mul_eq_zero.mp x2).resolve_right (by rw [hx]; decide)
    have z3 : b3 = 0 := (mul_eq_zero.mp x3).resolve_right (by rw [hx]; decide)
    have z5 : b5 = 0 := (mul_eq_zero.mp x5).resolve_right (by rw [hx]; decide)
    have z6 : b6 = 0 := (mul_eq_zero.mp x6).resolve_right (by rw [hx]; decide)
    have z7 : b7 = 0 := (mul_eq_zero.mp x7).resolve_right (by rw [hx]; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hx]; decide, z0, z1, z2, z3, e, z5, z6,
      z7⟩))))
  · have hx : x = 5 := by
      rw [e, one_mul] at x5
      exact sub_eq_zero.mp x5
    have z0 : b0 = 0 := (mul_eq_zero.mp x0').resolve_right (by rw [hx]; decide)
    have z1 : b1 = 0 := (mul_eq_zero.mp x1).resolve_right (by rw [hx]; decide)
    have z2 : b2 = 0 := (mul_eq_zero.mp x2).resolve_right (by rw [hx]; decide)
    have z3 : b3 = 0 := (mul_eq_zero.mp x3).resolve_right (by rw [hx]; decide)
    have z4 : b4 = 0 := (mul_eq_zero.mp x4).resolve_right (by rw [hx]; decide)
    have z6 : b6 = 0 := (mul_eq_zero.mp x6).resolve_right (by rw [hx]; decide)
    have z7 : b7 = 0 := (mul_eq_zero.mp x7).resolve_right (by rw [hx]; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hx]; decide, z0, z1, z2, z3, z4,
      e, z6, z7⟩)))))
  · have hx : x = 6 := by
      rw [e, one_mul] at x6
      exact sub_eq_zero.mp x6
    have z0 : b0 = 0 := (mul_eq_zero.mp x0').resolve_right (by rw [hx]; decide)
    have z1 : b1 = 0 := (mul_eq_zero.mp x1).resolve_right (by rw [hx]; decide)
    have z2 : b2 = 0 := (mul_eq_zero.mp x2).resolve_right (by rw [hx]; decide)
    have z3 : b3 = 0 := (mul_eq_zero.mp x3).resolve_right (by rw [hx]; decide)
    have z4 : b4 = 0 := (mul_eq_zero.mp x4).resolve_right (by rw [hx]; decide)
    have z5 : b5 = 0 := (mul_eq_zero.mp x5).resolve_right (by rw [hx]; decide)
    have z7 : b7 = 0 := (mul_eq_zero.mp x7).resolve_right (by rw [hx]; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hx]; decide, z0, z1, z2,
      z3, z4, z5, e, z7⟩))))))
  · have hx : x = 7 := by
      rw [e, one_mul] at x7
      exact sub_eq_zero.mp x7
    have z0 : b0 = 0 := (mul_eq_zero.mp x0').resolve_right (by rw [hx]; decide)
    have z1 : b1 = 0 := (mul_eq_zero.mp x1).resolve_right (by rw [hx]; decide)
    have z2 : b2 = 0 := (mul_eq_zero.mp x2).resolve_right (by rw [hx]; decide)
    have z3 : b3 = 0 := (mul_eq_zero.mp x3).resolve_right (by rw [hx]; decide)
    have z4 : b4 = 0 := (mul_eq_zero.mp x4).resolve_right (by rw [hx]; decide)
    have z5 : b5 = 0 := (mul_eq_zero.mp x5).resolve_right (by rw [hx]; decide)
    have z6 : b6 = 0 := (mul_eq_zero.mp x6).resolve_right (by rw [hx]; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by rw [hx]; decide, z0, z1, z2,
      z3, z4, z5, z6, e⟩)))))))

/-- The operands of a row. The Program table fixes the three registers, and the register reads
return the code and the two arguments of the call. -/
theorem operands {T : List (List F)} {s : Isa.State} {w : Row} (h : Premises T s w) :
    w.v3 = ((2 : ℕ) : F) ∧ w.v4 = ((4 : ℕ) : F) ∧ w.v5 = ((5 : ℕ) : F) ∧ w.v6 = 0 ∧
      Encodes [w.v7, w.v8, w.v9, w.v10] (s.reg 2) ∧
      Encodes [w.v16, w.v17, w.v18, w.v19] (s.reg 4) ∧
      Encodes [w.v21, w.v22, w.v23, w.v24] (s.reg 5) := by
  obtain ⟨n, e⟩ := h.table _ h.lookup w.v26 _ rfl
  obtain ⟨-, ha, hb, hc, -, hz, -, -⟩ := encode_fields e
  have e3 : w.v3 = ((2 : ℕ) : F) := ha
  have e4 : w.v4 = ((4 : ℕ) : F) := hb
  have e5 : w.v5 = ((5 : ℕ) : F) := hc
  have regs := h.registers
  unfold memorySends at regs
  have rb := regs _ List.mem_cons_self rfl _ _ _ _ rfl 4 (by omega) e4
  have rc := regs _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl _ _ _ _ rfl 5 (by omega) e5
  have ra := regs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
    _ _ _ _ rfl 2 (by omega) e3
  have r2 : register s 2 = s.reg 2 := register_fin s 2
  have r4 : register s 4 = s.reg 4 := register_fin s 4
  have r5 : register s 5 = s.reg 5 := register_fin s 5
  rw [r4] at rb
  rw [r5] at rc
  rw [r2] at ra
  exact ⟨e3, e4, e5, hz, ra, rb, rc⟩

/-- The decoded call of a row whose code register holds `c`. -/
theorem flags {w : Row} {c : Isa.W} (hw : constraints w)
    (code : Encodes [w.v7, w.v8, w.v9, w.v10] c) :
    w.v30 = (if Halts c then 1 else 0) ∧ w.v31 = (if Linux c then 1 else 0) ∧
      w.v44 = (if ident c = 0 then 1 else 0) ∧ w.v40 = (if ident c = 3 then 1 else 0) ∧
      w.v52 = (if ident c = 4 then 1 else 0) ∧ w.v42 = (if ident c = 240 then 1 else 0) ∧
      w.v54 = (if ident c = 241 then 1 else 0) ∧ w.v56 = (if ident c = 242 then 1 else 0) ∧
      w.v58 = (if ident c = 2 then 1 else 0) ∧ w.v48 = (if ident c = 16 then 1 else 0) ∧
      w.v50 = (if ident c = 26 then 1 else 0) ∧ w.v60 = (if ident c = 27 then 1 else 0) := by
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3 at hw
  obtain ⟨⟨a1, -, a3, a4, -, a6, a7, -, -, -, -, -, -, -, -, -, -, -, -, -, a21, -, a23, a24, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, a39, -, a41, -, -, a44, -, a46, a47⟩, ⟨-, b1, b2, -, b4,
    b5, -, b7, b8, -, b10, b11, -, b13, -, -, -, -, -, -, -, -, -, -, -, b25, -, b27, b28, -, b30,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩⟩ := hw
  obtain ⟨ha, hb, -, -, -⟩ := limbs_of code
  obtain ⟨id, field, -, -⟩ := code_fields code
  have lt : ident c < 65536 := by omega
  have f0 : w.v44 = if ident c = 0 then 1 else 0 :=
    decode 0 lt (by decide) field (by rw [Nat.cast_zero, sub_zero]; exact a1)
      (by rw [Nat.cast_zero, sub_zero]; exact a3)
  have f4246 : w.v46 = if ident c = 4246 then 1 else 0 :=
    decode 4246 lt (by decide) field (by push_cast; exact a4) (by push_cast; exact a6)
  have linux : w.v31 = if Linux c then 1 else 0 := by
    have zero := zero_flag a21 a23
    have e : w.v31 = 1 - w.v33 := by linear_combination a24
    rw [e, zero]
    by_cases h8 : w.v8 = 0
    · have small : ¬ Linux c := by
        show ¬ 256 ≤ ident c
        rw [id, h8, ZMod.val_zero]
        omega
      rw [ite_eq_left h8, ite_eq_right small, sub_self]
    · have pos : w.v8.val ≠ 0 := fun z => h8 ((ZMod.val_eq_zero w.v8).mp z)
      have large : Linux c := show 256 ≤ ident c by omega
      rw [ite_eq_right h8, ite_eq_left large, sub_zero]
  have halt : w.v30 = if Halts c then 1 else 0 := by
    have e : w.v30 = w.v44 + w.v46 := by linear_combination a7
    rw [e, f0, f4246]
    by_cases H : Halts c
    · rw [ite_eq_left H]
      rcases H with h0 | h1
      · rw [ite_eq_left h0, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right (by omega), ite_eq_left h1, zero_add]
    · rw [ite_eq_right H, ite_eq_right (fun h0 => H (Or.inl h0)),
        ite_eq_right (fun h1 => H (Or.inr h1)), add_zero]
  exact ⟨halt, linux, f0,
    decode 3 lt (by decide) field (by push_cast; exact a39) (by push_cast; exact a41),
    decode 4 lt (by decide) field (by push_cast; exact a47) (by push_cast; exact b1),
    decode 240 lt (by decide) field (by push_cast; exact a44) (by push_cast; exact a46),
    decode 241 lt (by decide) field (by push_cast; exact b2) (by push_cast; exact b4),
    decode 242 lt (by decide) field (by push_cast; exact b5) (by push_cast; exact b7),
    decode 2 lt (by decide) field (by push_cast; exact b8) (by push_cast; exact b10),
    decode 16 lt (by decide) field (by push_cast; exact b25) (by push_cast; exact b27),
    decode 26 lt (by decide) field (by push_cast; exact b28) (by push_cast; exact b30),
    decode 27 lt (by decide) field (by push_cast; exact b11) (by push_cast; exact b13)⟩

end ZirenDet.Syscall
