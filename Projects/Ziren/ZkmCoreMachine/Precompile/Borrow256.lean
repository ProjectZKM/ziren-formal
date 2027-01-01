import Projects.Ziren.ZkmCoreMachine.Precompile.Word256

set_option autoImplicit false
set_option maxRecDepth 100000

/-! The borrow chain of `U256CompareChip::eval` and the comparisons it decides. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet
open ZirenDet.Bridge.Alu (bit)

/-- One 16-bit limb of `a - b - borrow_in + 2^16 borrow = diff`. -/
abbrev SubStep (a0 a1 b0 b1 bin bor d : F) : Prop :=
  (((((a0 + (a1 * 256)) - (b0 + (b1 * 256))) - bin) + (bor * 65536)) - d) = 0

/-- The first limb has no borrow-in term. -/
abbrev SubStep0 (a0 a1 b0 b1 bor d : F) : Prop :=
  ((((a0 + (a1 * 256)) - (b0 + (b1 * 256))) + (bor * 65536)) - d) = 0

/-- The sixteen limb equations in the order of the extraction. -/
def SubRows (a b : Fin 8 → Fin 4 → F) (bor d : Fin 16 → F) : Prop :=
  Bit (bor 0) ∧ SubStep0 (a 0 0) (a 0 1) (b 0 0) (b 0 1) (bor 0) (d 0) ∧
  Bit (bor 1) ∧ SubStep (a 0 2) (a 0 3) (b 0 2) (b 0 3) (bor 0) (bor 1) (d 1) ∧
  Bit (bor 2) ∧ SubStep (a 1 0) (a 1 1) (b 1 0) (b 1 1) (bor 1) (bor 2) (d 2) ∧
  Bit (bor 3) ∧ SubStep (a 1 2) (a 1 3) (b 1 2) (b 1 3) (bor 2) (bor 3) (d 3) ∧
  Bit (bor 4) ∧ SubStep (a 2 0) (a 2 1) (b 2 0) (b 2 1) (bor 3) (bor 4) (d 4) ∧
  Bit (bor 5) ∧ SubStep (a 2 2) (a 2 3) (b 2 2) (b 2 3) (bor 4) (bor 5) (d 5) ∧
  Bit (bor 6) ∧ SubStep (a 3 0) (a 3 1) (b 3 0) (b 3 1) (bor 5) (bor 6) (d 6) ∧
  Bit (bor 7) ∧ SubStep (a 3 2) (a 3 3) (b 3 2) (b 3 3) (bor 6) (bor 7) (d 7) ∧
  Bit (bor 8) ∧ SubStep (a 4 0) (a 4 1) (b 4 0) (b 4 1) (bor 7) (bor 8) (d 8) ∧
  Bit (bor 9) ∧ SubStep (a 4 2) (a 4 3) (b 4 2) (b 4 3) (bor 8) (bor 9) (d 9) ∧
  Bit (bor 10) ∧ SubStep (a 5 0) (a 5 1) (b 5 0) (b 5 1) (bor 9) (bor 10) (d 10) ∧
  Bit (bor 11) ∧ SubStep (a 5 2) (a 5 3) (b 5 2) (b 5 3) (bor 10) (bor 11) (d 11) ∧
  Bit (bor 12) ∧ SubStep (a 6 0) (a 6 1) (b 6 0) (b 6 1) (bor 11) (bor 12) (d 12) ∧
  Bit (bor 13) ∧ SubStep (a 6 2) (a 6 3) (b 6 2) (b 6 3) (bor 12) (bor 13) (d 13) ∧
  Bit (bor 14) ∧ SubStep (a 7 0) (a 7 1) (b 7 0) (b 7 1) (bor 13) (bor 14) (d 14) ∧
  Bit (bor 15) ∧ SubStep (a 7 2) (a 7 3) (b 7 2) (b 7 3) (bor 14) (bor 15) (d 15)

/-- The limb equation of `GT` and `SGT`, where the extraction keeps the operand selection
`(y + (x - y)) - (x + (y - x))` with `a = y` and `b = x`. -/
abbrev SwapStep (a0 a1 b0 b1 bin bor d : F) : Prop :=
  ((((((a0 + (a1 * 256)) + ((b0 + (b1 * 256)) - (a0 + (a1 * 256)))) -
    ((b0 + (b1 * 256)) + ((a0 + (a1 * 256)) - (b0 + (b1 * 256))))) - bin) + (bor * 65536)) - d) = 0

abbrev SwapStep0 (a0 a1 b0 b1 bor d : F) : Prop :=
  (((((a0 + (a1 * 256)) + ((b0 + (b1 * 256)) - (a0 + (a1 * 256)))) -
    ((b0 + (b1 * 256)) + ((a0 + (a1 * 256)) - (b0 + (b1 * 256))))) + (bor * 65536)) - d) = 0

/-- The sixteen limb equations of the swapped comparison. -/
def SwapRows (a b : Fin 8 → Fin 4 → F) (bor d : Fin 16 → F) : Prop :=
  Bit (bor 0) ∧ SwapStep0 (a 0 0) (a 0 1) (b 0 0) (b 0 1) (bor 0) (d 0) ∧
  Bit (bor 1) ∧ SwapStep (a 0 2) (a 0 3) (b 0 2) (b 0 3) (bor 0) (bor 1) (d 1) ∧
  Bit (bor 2) ∧ SwapStep (a 1 0) (a 1 1) (b 1 0) (b 1 1) (bor 1) (bor 2) (d 2) ∧
  Bit (bor 3) ∧ SwapStep (a 1 2) (a 1 3) (b 1 2) (b 1 3) (bor 2) (bor 3) (d 3) ∧
  Bit (bor 4) ∧ SwapStep (a 2 0) (a 2 1) (b 2 0) (b 2 1) (bor 3) (bor 4) (d 4) ∧
  Bit (bor 5) ∧ SwapStep (a 2 2) (a 2 3) (b 2 2) (b 2 3) (bor 4) (bor 5) (d 5) ∧
  Bit (bor 6) ∧ SwapStep (a 3 0) (a 3 1) (b 3 0) (b 3 1) (bor 5) (bor 6) (d 6) ∧
  Bit (bor 7) ∧ SwapStep (a 3 2) (a 3 3) (b 3 2) (b 3 3) (bor 6) (bor 7) (d 7) ∧
  Bit (bor 8) ∧ SwapStep (a 4 0) (a 4 1) (b 4 0) (b 4 1) (bor 7) (bor 8) (d 8) ∧
  Bit (bor 9) ∧ SwapStep (a 4 2) (a 4 3) (b 4 2) (b 4 3) (bor 8) (bor 9) (d 9) ∧
  Bit (bor 10) ∧ SwapStep (a 5 0) (a 5 1) (b 5 0) (b 5 1) (bor 9) (bor 10) (d 10) ∧
  Bit (bor 11) ∧ SwapStep (a 5 2) (a 5 3) (b 5 2) (b 5 3) (bor 10) (bor 11) (d 11) ∧
  Bit (bor 12) ∧ SwapStep (a 6 0) (a 6 1) (b 6 0) (b 6 1) (bor 11) (bor 12) (d 12) ∧
  Bit (bor 13) ∧ SwapStep (a 6 2) (a 6 3) (b 6 2) (b 6 3) (bor 12) (bor 13) (d 13) ∧
  Bit (bor 14) ∧ SwapStep (a 7 0) (a 7 1) (b 7 0) (b 7 1) (bor 13) (bor 14) (d 14) ∧
  Bit (bor 15) ∧ SwapStep (a 7 2) (a 7 3) (b 7 2) (b 7 3) (bor 14) (bor 15) (d 15)

/-- The swapped rows subtract `a` from `b`. -/
theorem swapRows {a b : Fin 8 → Fin 4 → F} {bor d : Fin 16 → F} (h : SwapRows a b bor d) :
    SubRows b a bor d := by
  obtain ⟨b0, e0, b1, e1, b2, e2, b3, e3, b4, e4, b5, e5, b6, e6, b7, e7, b8, e8, b9, e9, b10, e10,
    b11, e11, b12, e12, b13, e13, b14, e14, b15, e15⟩ := h
  exact ⟨b0, (by linear_combination e0), b1, (by linear_combination e1),
    b2, (by linear_combination e2), b3, (by linear_combination e3),
    b4, (by linear_combination e4), b5, (by linear_combination e5),
    b6, (by linear_combination e6), b7, (by linear_combination e7),
    b8, (by linear_combination e8), b9, (by linear_combination e9),
    b10, (by linear_combination e10), b11, (by linear_combination e11),
    b12, (by linear_combination e12), b13, (by linear_combination e13),
    b14, (by linear_combination e14), b15, (by linear_combination e15)⟩

/-- The sixteen difference limbs are 16-bit values. -/
def Limbs (d : Fin 16 → F) : Prop := ∀ k, (d k).val ≤ 65535

theorem limbs_intro {d : Fin 16 → F}
    (h : (d 0).val ≤ 65535 ∧ (d 1).val ≤ 65535 ∧ (d 2).val ≤ 65535 ∧ (d 3).val ≤ 65535 ∧ (d 4).val
      ≤ 65535 ∧ (d 5).val ≤ 65535 ∧ (d 6).val ≤ 65535 ∧ (d 7).val ≤ 65535 ∧ (d 8).val ≤ 65535 ∧
      (d 9).val ≤ 65535 ∧ (d 10).val ≤ 65535 ∧ (d 11).val ≤ 65535 ∧ (d 12).val ≤ 65535 ∧ (d
      13).val ≤ 65535 ∧ (d 14).val ≤ 65535 ∧ (d 15).val ≤ 65535) : Limbs d := by
  casesm* _ ∧ _
  intro k
  fin_cases k <;> assumption

/-- Collect the 16 range facts of the difference from the hypotheses. -/
macro "diff_limbs" : tactic => `(tactic|
  (refine limbs_intro ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    with_reducible assumption))

/-- Natural value of the difference limbs. -/
def diffVal (d : Fin 16 → F) : ℕ :=
  (d 0).val +
    2 ^ 16 * (d 1).val +
    2 ^ 32 * (d 2).val +
    2 ^ 48 * (d 3).val +
    2 ^ 64 * (d 4).val +
    2 ^ 80 * (d 5).val +
    2 ^ 96 * (d 6).val +
    2 ^ 112 * (d 7).val +
    2 ^ 128 * (d 8).val +
    2 ^ 144 * (d 9).val +
    2 ^ 160 * (d 10).val +
    2 ^ 176 * (d 11).val +
    2 ^ 192 * (d 12).val +
    2 ^ 208 * (d 13).val +
    2 ^ 224 * (d 14).val +
    2 ^ 240 * (d 15).val

/-- The sum of the difference limbs over the naturals. -/
def limbSum (d : Fin 16 → F) : ℕ :=
  (d 0).val + (d 1).val + (d 2).val + (d 3).val + (d 4).val + (d 5).val + (d 6).val + (d 7).val +
    (d 8).val + (d 9).val + (d 10).val + (d 11).val + (d 12).val + (d 13).val + (d 14).val +
    (d 15).val

/-- The field sum of the difference limbs, as the chip forms it. -/
abbrev diffSum (d : Fin 16 → F) : F :=
  (((((((((((((((d 0 + d 1) + d 2) + d 3) + d 4) + d 5) + d 6) + d 7) + d 8) + d 9) + d 10) + d
  11) + d 12) + d 13) + d 14) + d 15)

private theorem sub_step_nat {a0 a1 b0 b1 bin bor d : F} (ha0 : a0.val ≤ 255) (ha1 : a1.val ≤ 255)
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hd : d.val ≤ 65535) (hi : bin.val ≤ 1)
    (hc : Bit bor) (e : SubStep a0 a1 b0 b1 bin bor d) :
    a0.val + 256 * a1.val + 65536 * bor.val = d.val + (b0.val + 256 * b1.val) + bin.val := by
  have := bit_val_le hc
  refine nat_of_field (by unfold KB; omega) (by unfold KB; omega) ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  linear_combination e

/-- The borrow chain subtracts the two slots over the naturals. -/
theorem subRows {a b : Fin 8 → Fin 4 → F} {bor d : Fin 16 → F} (ha : Bytes a) (hb : Bytes b)
    (hd : Limbs d) (h : SubRows a b bor d) :
    value a + 2 ^ 256 * (bor 15).val = value b + diffVal d ∧ (bor 15).val ≤ 1 ∧
      diffVal d < 2 ^ 256 := by
  obtain ⟨b0, e0, b1, e1, b2, e2, b3, e3, b4, e4, b5, e5, b6, e6, b7, e7, b8, e8, b9, e9, b10, e10,
    b11, e11, b12, e12, b13, e13, b14, e14, b15, e15⟩ := h
  have e0' : SubStep (a 0 0) (a 0 1) (b 0 0) (b 0 1) 0 (bor 0) (d 0) := by
    linear_combination e0
  have p0 := sub_step_nat (ha 0 0) (ha 0 1) (hb 0 0) (hb 0 1) (hd 0) (by simp) b0 e0'
  have p1 := sub_step_nat (ha 0 2) (ha 0 3) (hb 0 2) (hb 0 3) (hd 1) (bit_val_le b0)
    b1 e1
  have p2 := sub_step_nat (ha 1 0) (ha 1 1) (hb 1 0) (hb 1 1) (hd 2) (bit_val_le b1)
    b2 e2
  have p3 := sub_step_nat (ha 1 2) (ha 1 3) (hb 1 2) (hb 1 3) (hd 3) (bit_val_le b2)
    b3 e3
  have p4 := sub_step_nat (ha 2 0) (ha 2 1) (hb 2 0) (hb 2 1) (hd 4) (bit_val_le b3)
    b4 e4
  have p5 := sub_step_nat (ha 2 2) (ha 2 3) (hb 2 2) (hb 2 3) (hd 5) (bit_val_le b4)
    b5 e5
  have p6 := sub_step_nat (ha 3 0) (ha 3 1) (hb 3 0) (hb 3 1) (hd 6) (bit_val_le b5)
    b6 e6
  have p7 := sub_step_nat (ha 3 2) (ha 3 3) (hb 3 2) (hb 3 3) (hd 7) (bit_val_le b6)
    b7 e7
  have p8 := sub_step_nat (ha 4 0) (ha 4 1) (hb 4 0) (hb 4 1) (hd 8) (bit_val_le b7)
    b8 e8
  have p9 := sub_step_nat (ha 4 2) (ha 4 3) (hb 4 2) (hb 4 3) (hd 9) (bit_val_le b8)
    b9 e9
  have p10 := sub_step_nat (ha 5 0) (ha 5 1) (hb 5 0) (hb 5 1) (hd 10) (bit_val_le b9)
    b10 e10
  have p11 := sub_step_nat (ha 5 2) (ha 5 3) (hb 5 2) (hb 5 3) (hd 11) (bit_val_le b10)
    b11 e11
  have p12 := sub_step_nat (ha 6 0) (ha 6 1) (hb 6 0) (hb 6 1) (hd 12) (bit_val_le b11)
    b12 e12
  have p13 := sub_step_nat (ha 6 2) (ha 6 3) (hb 6 2) (hb 6 3) (hd 13) (bit_val_le b12)
    b13 e13
  have p14 := sub_step_nat (ha 7 0) (ha 7 1) (hb 7 0) (hb 7 1) (hd 14) (bit_val_le b13)
    b14 e14
  have p15 := sub_step_nat (ha 7 2) (ha 7 3) (hb 7 2) (hb 7 3) (hd 15) (bit_val_le b14)
    b15 e15
  simp only [ZMod.val_zero, Nat.add_zero] at p0
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  have d3 := hd 3
  have d4 := hd 4
  have d5 := hd 5
  have d6 := hd 6
  have d7 := hd 7
  have d8 := hd 8
  have d9 := hd 9
  have d10 := hd 10
  have d11 := hd 11
  have d12 := hd 12
  have d13 := hd 13
  have d14 := hd 14
  have d15 := hd 15
  refine ⟨?_, bit_val_le b15, ?_⟩
  · unfold value wordVal diffVal
    omega
  · unfold diffVal
    omega

/-- The last borrow is one exactly when `a < b`. -/
theorem borrow_lt {a b : Fin 8 → Fin 4 → F} {bor d : Fin 16 → F} (ha : Bytes a) (hb : Bytes b)
    (hd : Limbs d) (h : SubRows a b bor d) :
    bor 15 = if slot (words a) < slot (words b) then 1 else 0 := by
  obtain ⟨e, _, _⟩ := subRows ha hb hd h
  have := value_lt ha
  have := value_lt hb
  have hbit : Bit (bor 15) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [BitVec.lt_def, slot_toNat ha, slot_toNat hb]
  rcases bit hbit with h0 | h1
  · rw [h0, ZMod.val_zero] at e
    rw [h0, ite_eq_right (by omega)]
  · have v1 : (1 : F).val = 1 := by decide
    rw [h1, v1] at e
    rw [h1, ite_eq_left (by omega)]

/-- The sum of the difference limbs is zero exactly when the slots are equal. -/
theorem diff_zero {a b : Fin 8 → Fin 4 → F} {bor d : Fin 16 → F} (ha : Bytes a) (hb : Bytes b)
    (hd : Limbs d) (h : SubRows a b bor d) :
    diffSum d = 0 ↔ slot (words a) = slot (words b) := by
  obtain ⟨e, _, _⟩ := subRows ha hb hd h
  have := value_lt ha
  have := value_lt hb
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  have d3 := hd 3
  have d4 := hd 4
  have d5 := hd 5
  have d6 := hd 6
  have d7 := hd 7
  have d8 := hd 8
  have d9 := hd 9
  have d10 := hd 10
  have d11 := hd 11
  have d12 := hd 12
  have d13 := hd 13
  have d14 := hd 14
  have d15 := hd 15
  have cast : diffSum d = ((limbSum d : ℕ) : F) := by
    simp only [limbSum, Nat.cast_add, ZMod.natCast_zmod_val]
  have eq : slot (words a) = slot (words b) ↔ value a = value b := by
    constructor
    · intro hs
      rw [← slot_toNat ha, ← slot_toNat hb, hs]
    · intro hv
      rw [slot_words ha, slot_words hb, hv]
  rw [eq, cast]
  constructor
  · intro hs
    have : limbSum d = 0 :=
      nat_of_field (by unfold limbSum KB; omega) (by unfold KB; omega) (by rw [hs, Nat.cast_zero])
    unfold limbSum at this
    have zero : (d 0).val = 0 ∧ (d 1).val = 0 ∧ (d 2).val = 0 ∧ (d 3).val = 0 ∧ (d 4).val = 0 ∧ (d
        5).val = 0 ∧ (d 6).val = 0 ∧ (d 7).val = 0 ∧ (d 8).val = 0 ∧ (d 9).val = 0 ∧ (d
        10).val = 0 ∧ (d 11).val = 0 ∧ (d 12).val = 0 ∧ (d 13).val = 0 ∧ (d 14).val = 0 ∧ (d
        15).val = 0 := by
      omega
    unfold diffVal at e
    omega
  · intro hv
    unfold diffVal at e
    have : limbSum d = 0 := by
      unfold limbSum
      omega
    rw [this, Nat.cast_zero]

/-- `LT` and `GT`: the flag is the last borrow. -/
theorem lt_flag {a b : Fin 8 → Fin 4 → F} {bor d : Fin 16 → F} {flag : F} (ha : Bytes a)
    (hb : Bytes b) (hd : Limbs d) (h : SubRows a b bor d) (hf : (flag - bor 15) = 0) :
    flag = if slot (words a) < slot (words b) then 1 else 0 := by
  rw [← borrow_lt ha hb hd h]
  linear_combination hf

/-- `EQ` and `ISZERO`: the flag is one exactly when the difference limbs sum to zero. -/
theorem eq_flag {a b : Fin 8 → Fin 4 → F} {bor d : Fin 16 → F} {flag inv : F} (ha : Bytes a)
    (hb : Bytes b) (hd : Limbs d) (h : SubRows a b bor d)
    (value : (flag - (1 - (diffSum d * inv))) = 0) (zero : (diffSum d * flag) = 0) :
    flag = if slot (words a) = slot (words b) then 1 else 0 := by
  by_cases hs : diffSum d = 0
  · rw [ite_eq_left ((diff_zero ha hb hd h).mp hs)]
    linear_combination value - inv * hs
  · rw [ite_eq_right (fun he => hs ((diff_zero ha hb hd h).mpr he))]
    exact (mul_eq_zero.mp zero).resolve_left hs

/-- The top bit of a slot from the `MSB` lookup of its top byte. -/
theorem top_bit {a : Fin 8 → Fin 4 → F} {m low : F} (ha : Bytes a) (hm : Bit m)
    (hl : low.val ≤ 127) (e : (a 7 3 - ((m * 128) + low)) = 0) :
    (m = 1 ↔ 2 ^ 255 ≤ (slot (words a)).toNat) ∧ (m = 0 ↔ (slot (words a)).toNat < 2 ^ 255) := by
  have hmv := bit_val_le hm
  have top : (a 7 3).val = 128 * m.val + low.val := by
    refine nat_of_field (by have := ha 7 3; unfold KB; omega) (by unfold KB; omega) ?_
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    linear_combination e
  have v1 : (1 : F).val = 1 := by decide
  have low248 : value a - 2 ^ 248 * (a 7 3).val < 2 ^ 248 ∧ 2 ^ 248 * (a 7 3).val ≤ value a := by
    have := wordVal_lt (ha 0)
    have := wordVal_lt (ha 1)
    have := wordVal_lt (ha 2)
    have := wordVal_lt (ha 3)
    have := wordVal_lt (ha 4)
    have := wordVal_lt (ha 5)
    have := wordVal_lt (ha 6)
    have := ha 7 0
    have := ha 7 1
    have := ha 7 2
    unfold value
    simp only [wordVal] at *
    omega
  rw [slot_toNat ha]
  rcases bit hm with h0 | h1
  · rw [h0, ZMod.val_zero] at top
    simp only [h0, zero_ne_one, false_iff, true_iff, not_le]
    omega
  · rw [h1, v1] at top
    simp only [h1, one_ne_zero, false_iff, true_iff, not_lt]
    omega

/-- Signed order from unsigned order and the two top bits. -/
theorem slt_bits (x y : BitVec 256) :
    x.slt y = true ↔
      ((x.toNat < y.toNat ∧ ((2 ^ 255 ≤ x.toNat) ↔ (2 ^ 255 ≤ y.toNat))) ∨
        (¬x.toNat < y.toNat ∧ ¬((2 ^ 255 ≤ x.toNat) ↔ (2 ^ 255 ≤ y.toNat)))) := by
  have := x.isLt
  have := y.isLt
  simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

/-- `SLT` and `SGT`: the flag is the last borrow exclusive-or the difference of the signs. -/
theorem slt_flag {a b : Fin 8 → Fin 4 → F} {bor d : Fin 16 → F} {flag sd ma mb la lb : F}
    (ha : Bytes a) (hb : Bytes b) (hd : Limbs d) (h : SubRows a b bor d)
    (hma : Bit ma) (hla : la.val ≤ 127) (ea : (a 7 3 - ((ma * 128) + la)) = 0)
    (hmb : Bit mb) (hlb : lb.val ≤ 127) (eb : (b 7 3 - ((mb * 128) + lb)) = 0)
    (hs : sd = ma + mb - 2 * ma * mb) (hf : (flag - ((bor 15 + sd) - ((bor 15 * 2) * sd))) = 0) :
    flag = if (slot (words a)).slt (slot (words b)) then 1 else 0 := by
  have hbor := borrow_lt ha hb hd h
  simp only [BitVec.lt_def] at hbor
  obtain ⟨a1, a0⟩ := top_bit ha hma hla ea
  obtain ⟨b1, b0⟩ := top_bit hb hmb hlb eb
  have fa : (ma = 0 ∧ (slot (words a)).toNat < 2 ^ 255) ∨
      (ma = 1 ∧ 2 ^ 255 ≤ (slot (words a)).toNat) := by
    rcases bit hma with h | h
    · exact Or.inl ⟨h, a0.mp h⟩
    · exact Or.inr ⟨h, a1.mp h⟩
  have fb : (mb = 0 ∧ (slot (words b)).toNat < 2 ^ 255) ∨
      (mb = 1 ∧ 2 ^ 255 ≤ (slot (words b)).toNat) := by
    rcases bit hmb with h | h
    · exact Or.inl ⟨h, b0.mp h⟩
    · exact Or.inr ⟨h, b1.mp h⟩
  have hflag : flag = bor 15 + sd - 2 * bor 15 * sd := by linear_combination hf
  rcases fa with ⟨hA, ta⟩ | ⟨hA, ta⟩ <;> rcases fb with ⟨hB, tb⟩ | ⟨hB, tb⟩ <;>
    by_cases lt : (slot (words a)).toNat < (slot (words b)).toNat <;>
    by_cases hsl : (slot (words a)).slt (slot (words b)) = true <;>
    simp only [hflag, hs, hbor, hA, hB, lt, hsl, ↓reduceIte] <;>
    first
    | (exfalso
       rw [slt_bits] at hsl
       omega)
    | norm_num

end ZirenDet.Bridge.Precompile
