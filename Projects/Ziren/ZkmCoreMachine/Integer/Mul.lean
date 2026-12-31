import Projects.Ziren.ZkmCoreMachine.Integer.ShiftWitness
import ZirenDet.Chips.Mul

/-! MUL, MULT and MULTU rows. The product columns hold a 64-bit product of two
sign- or zero-extended operands. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu
open private maskWitness from Projects.Ziren.ZkmCoreMachine.Alu.Existence

/-- Two natural numbers below the modulus with equal field images are equal. -/
theorem nat_exact {a b : ℕ} (h : ((a : ℕ) : F) = ((b : ℕ) : F)) (ha : a < 2130706433)
    (hb : b < 2130706433) : a = b := by
  rw [← val_nat ha, h, val_nat hb]

/-- Schoolbook multiplication of two eight-byte numbers modulo 2^64. The upper four bytes of
each factor are copies of its extension bit. -/
theorem long_product {b0 b1 b2 b3 c0 c1 c2 c3 x y p0 p1 p2 p3 p4 p5 p6 p7 k0 k1 k2 k3 k4 k5 k6
    k7 : F}
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255) (hc0 :
      c0.val ≤ 255) (hc1 : c1.val ≤ 255) (hc2 : c2.val ≤ 255) (hc3 : c3.val ≤ 255) (hx : x.val ≤
      1) (hy : y.val ≤ 1) (hp0 : p0.val ≤ 255) (hp1 : p1.val ≤ 255) (hp2 : p2.val ≤ 255) (hp3 :
      p3.val ≤ 255) (hp4 : p4.val ≤ 255) (hp5 : p5.val ≤ 255) (hp6 : p6.val ≤ 255) (hp7 : p7.val ≤
      255) (hk0 : k0.val ≤ 65535) (hk1 : k1.val ≤ 65535) (hk2 : k2.val ≤ 65535) (hk3 : k3.val ≤
      65535) (hk4 : k4.val ≤ 65535) (hk5 : k5.val ≤ 65535) (hk6 : k6.val ≤ 65535) (hk7 : k7.val ≤
      65535)
    (h0 : b0 * c0 - (k0 * 256 + p0) = 0)
    (h1 : p1 - k0 + k1 * 256 - (b0 * c1 + b1 * c0) = 0)
    (h2 : p2 - k1 + k2 * 256 - (b0 * c2 + b1 * c1 + b2 * c0) = 0)
    (h3 : p3 - k2 + k3 * 256 - (b0 * c3 + b1 * c2 + b2 * c1 + b3 * c0) = 0)
    (h4 : p4 - k3 + k4 * 256 - (b0 * (y * 255) + b1 * c3 + b2 * c2 + b3 * c1 + (x * 255) * c0) =
      0)
    (h5 : p5 - k4 + k5 * 256 - (b0 * (y * 255) + b1 * (y * 255) + b2 * c3 + b3 * c2 + (x * 255) *
      c1 + (x * 255) * c0) = 0)
    (h6 : p6 - k5 + k6 * 256 - (b0 * (y * 255) + b1 * (y * 255) + b2 * (y * 255) + b3 * c3 + (x *
      255) * c2 + (x * 255) * c1 + (x * 255) * c0) = 0)
    (h7 : p7 - k6 + k7 * 256 - (b0 * (y * 255) + b1 * (y * 255) + b2 * (y * 255) + b3 * (y * 255)
      + (x * 255) * c3 + (x * 255) * c2 + (x * 255) * c1 + (x * 255) * c0) = 0) :
    num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 =
      (num b0 b1 b2 b3 + 2 ^ 32 * (4294967295 * x.val)) *
        (num c0 c1 c2 c3 + 2 ^ 32 * (4294967295 * y.val)) % 2 ^ 64 := by
  have m00 : b0.val * c0.val ≤ 255 * 255 := Nat.mul_le_mul hb0 hc0
  have m01 : b0.val * c1.val ≤ 255 * 255 := Nat.mul_le_mul hb0 hc1
  have m02 : b0.val * c2.val ≤ 255 * 255 := Nat.mul_le_mul hb0 hc2
  have m03 : b0.val * c3.val ≤ 255 * 255 := Nat.mul_le_mul hb0 hc3
  have m10 : b1.val * c0.val ≤ 255 * 255 := Nat.mul_le_mul hb1 hc0
  have m11 : b1.val * c1.val ≤ 255 * 255 := Nat.mul_le_mul hb1 hc1
  have m12 : b1.val * c2.val ≤ 255 * 255 := Nat.mul_le_mul hb1 hc2
  have m13 : b1.val * c3.val ≤ 255 * 255 := Nat.mul_le_mul hb1 hc3
  have m20 : b2.val * c0.val ≤ 255 * 255 := Nat.mul_le_mul hb2 hc0
  have m21 : b2.val * c1.val ≤ 255 * 255 := Nat.mul_le_mul hb2 hc1
  have m22 : b2.val * c2.val ≤ 255 * 255 := Nat.mul_le_mul hb2 hc2
  have m23 : b2.val * c3.val ≤ 255 * 255 := Nat.mul_le_mul hb2 hc3
  have m30 : b3.val * c0.val ≤ 255 * 255 := Nat.mul_le_mul hb3 hc0
  have m31 : b3.val * c1.val ≤ 255 * 255 := Nat.mul_le_mul hb3 hc1
  have m32 : b3.val * c2.val ≤ 255 * 255 := Nat.mul_le_mul hb3 hc2
  have m33 : b3.val * c3.val ≤ 255 * 255 := Nat.mul_le_mul hb3 hc3
  have n0 : b0.val * y.val ≤ 255 * 1 := Nat.mul_le_mul hb0 hy
  have n1 : b1.val * y.val ≤ 255 * 1 := Nat.mul_le_mul hb1 hy
  have n2 : b2.val * y.val ≤ 255 * 1 := Nat.mul_le_mul hb2 hy
  have n3 : b3.val * y.val ≤ 255 * 1 := Nat.mul_le_mul hb3 hy
  have o0 : x.val * c0.val ≤ 1 * 255 := Nat.mul_le_mul hx hc0
  have o1 : x.val * c1.val ≤ 1 * 255 := Nat.mul_le_mul hx hc1
  have o2 : x.val * c2.val ≤ 1 * 255 := Nat.mul_le_mul hx hc2
  have o3 : x.val * c3.val ≤ 1 * 255 := Nat.mul_le_mul hx hc3
  have e0 : p0.val + 256 * k0.val = b0.val * c0.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination -h0
  have e1 : p1.val + 256 * k1.val = b0.val * c1.val + b1.val * c0.val + k0.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination h1
  have e2 : p2.val + 256 * k2.val = b0.val * c2.val + b1.val * c1.val + b2.val * c0.val + k1.val
    := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination h2
  have e3 : p3.val + 256 * k3.val = b0.val * c3.val + b1.val * c2.val + b2.val * c1.val + b3.val *
    c0.val + k2.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination h3
  have e4 : p4.val + 256 * k4.val = 255 * (b0.val * y.val) + b1.val * c3.val + b2.val * c2.val +
    b3.val * c1.val + 255 * (x.val * c0.val) + k3.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination h4
  have e5 : p5.val + 256 * k5.val = 255 * (b0.val * y.val) + 255 * (b1.val * y.val) + b2.val *
    c3.val + b3.val * c2.val + 255 * (x.val * c1.val) + 255 * (x.val * c0.val) + k4.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination h5
  have e6 : p6.val + 256 * k6.val = 255 * (b0.val * y.val) + 255 * (b1.val * y.val) + 255 *
    (b2.val * y.val) + b3.val * c3.val + 255 * (x.val * c2.val) + 255 * (x.val * c1.val) + 255 *
    (x.val * c0.val) + k5.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination h6
  have e7 : p7.val + 256 * k7.val = 255 * (b0.val * y.val) + 255 * (b1.val * y.val) + 255 *
    (b2.val * y.val) + 255 * (b3.val * y.val) + 255 * (x.val * c3.val) + 255 * (x.val * c2.val) +
    255 * (x.val * c1.val) + 255 * (x.val * c0.val) + k6.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination h7
  have total : (num b0 b1 b2 b3 + 2 ^ 32 * (4294967295 * x.val)) *
      (num c0 c1 c2 c3 + 2 ^ 32 * (4294967295 * y.val)) =
      num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 + 2 ^ 64 *
        (k7.val + 255 * (b1.val * y.val) + 255 * (b2.val * y.val) + 65280 * (b2.val * y.val) + 255
          * (b3.val * y.val) + 65280 * (b3.val * y.val) + 16711680 * (b3.val * y.val) + 65025 *
          (x.val * y.val) + 16646400 * (x.val * y.val) + 4261478400 * (x.val * y.val) +
          1090938470400 * (x.val * y.val) + 255 * (x.val * c3.val) + 16646400 * (x.val * y.val) +
          4261478400 * (x.val * y.val) + 1090938470400 * (x.val * y.val) + 279280248422400 *
          (x.val * y.val) + 255 * (x.val * c2.val) + 65280 * (x.val * c3.val) + 4261478400 *
          (x.val * y.val) + 1090938470400 * (x.val * y.val) + 279280248422400 * (x.val * y.val) +
          71495743596134400 * (x.val * y.val) + 255 * (x.val * c1.val) + 65280 * (x.val * c2.val)
          + 16711680 * (x.val * c3.val) + 1090938470400 * (x.val * y.val) + 279280248422400 *
          (x.val * y.val) + 71495743596134400 * (x.val * y.val) + 18302910360610406400 * (x.val *
          y.val)) := by
    simp only [num]
    zify at *
    linear_combination -e0 - 256 * e1 - 65536 * e2 - 16777216 * e3 - 4294967296 * e4 -
      1099511627776 * e5 - 281474976710656 * e6 - 72057594037927936 * e7
  rw [total, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  simp only [num]
  omega

/-- The product of zero-extended words modulo 2^64. -/
theorem unsigned_words {b c : Isa.W} : (Isa.mul64u b c).toNat = b.toNat * c.toNat % 2 ^ 64 := by
  have := b.isLt
  have := c.isLt
  rw [Isa.mul64u, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c.toNat < 2 ^ 64 by omega)]

/-- The upper half of a sign-extended word is a copy of its sign bit. -/
theorem signed_value (b : Isa.W) : (b.signExtend 64).toNat =
    b.toNat + 2 ^ 32 * (4294967295 * if b.msb then 1 else 0) := by
  have := b.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  split <;> rfl

theorem signed_words {b c : Isa.W} : (Isa.mul64s b c).toNat =
    (b.toNat + 2 ^ 32 * (4294967295 * if b.msb then 1 else 0)) *
      (c.toNat + 2 ^ 32 * (4294967295 * if c.msb then 1 else 0)) % 2 ^ 64 := by
  rw [Isa.mul64s, BitVec.toNat_mul, signed_value, signed_value]

/-- Eight product bytes encode the two halves of a 64-bit value. -/
theorem halves {p0 p1 p2 p3 p4 p5 p6 p7 : F} {v : BitVec 64} (h0 : p0.val ≤ 255)
    (h1 : p1.val ≤ 255) (h2 : p2.val ≤ 255) (h3 : p3.val ≤ 255) (h4 : p4.val ≤ 255)
    (h5 : p5.val ≤ 255) (h6 : p6.val ≤ 255) (h7 : p7.val ≤ 255)
    (h : num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 = v.toNat) :
    Encodes [p0,p1,p2,p3] (v.extractLsb' 0 32) ∧ Encodes [p4,p5,p6,p7] (v.extractLsb' 32 32) := by
  have lo : num p0 p1 p2 p3 < 2 ^ 32 := by unfold num; omega
  have hi : num p4 p5 p6 p7 < 2 ^ 32 := by unfold num; omega
  constructor
  · refine encodes_limbs h0 h1 h2 h3 (BitVec.eq_of_toNat_eq ?_)
    rw [toNat_word h0 h1 h2 h3, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, ← h]
    omega
  · refine encodes_limbs h4 h5 h6 h7 (BitVec.eq_of_toNat_eq ?_)
    rw [toNat_word h4 h5 h6 h7, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, ← h]
    omega

/-- The sign column of an operand. -/
theorem msb_value {e0 e1 e2 e3 m r : F} (h0 : e0.val ≤ 255) (h1 : e1.val ≤ 255)
    (h2 : e2.val ≤ 255) (h3 : e3.val ≤ 255) (hm : m * (m - 1) = 0) (hr : r.val ≤ 127)
    (e : e3 - (m * 128 + r) = 0) :
    m.val = if (toWord [e0,e1,e2,e3]).msb then 1 else 0 := by
  have hm' := bit_val_le hm
  have v : e3.val = m.val * 128 + r.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e
  rw [BitVec.msb_eq_decide, toNat_word h0 h1 h2 h3]
  have top : 2 ^ (32 - 1) ≤ num e0 e1 e2 e3 ↔ m.val = 1 := by unfold num; omega
  have two : m.val = 0 ∨ m.val = 1 := by omega
  simp only [top]
  rcases two with h | h <;> rw [h] <;> rfl

section
open Chips.Mul.Mul_is_mul

/-- A MUL row writes the low word of the product, or zero for register zero, and leaves HI
unchanged: its access to HI has multiplicity zero. -/
theorem mul_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.MUL (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w)) else 0) ∧
    w.v43 = 0 := by
  simp only [constraints, constraints_0, constraints_1, constraints_2] at hw
  casesm* _ ∧ _
  have hx : w.v24.val ≤ 1 := by rw [show w.v24 = 0 from fact!]; decide
  have hy : w.v25.val ≤ 1 := by rw [show w.v25 = 0 from fact!]; decide
  have product := long_product (b0 := w.v60) (b1 := w.v61) (b2 := w.v62) (b3 := w.v63) (c0 :=
    w.v65) (c1 := w.v66) (c2 := w.v67) (c3 := w.v68) (x := w.v24) (y := w.v25) (p0 := w.v14) (p1
    := w.v15) (p2 := w.v16) (p3 := w.v17) (p4 := w.v18) (p5 := w.v19) (p6 := w.v20) (p7 := w.v21)
    (k0 := w.v6) (k1 := w.v7) (k2 := w.v8) (k3 := w.v9) (k4 := w.v10) (k5 := w.v11) (k6 := w.v12)
    (k7 := w.v13) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact!
  rw [show w.v24 = 0 from fact!, show w.v25 = 0 from fact!, ZMod.val_zero, mul_zero, mul_zero,
    add_zero, add_zero, ← toNat_word (a := w.v60) (b := w.v61) (c := w.v62) (d := w.v63)
    fact! fact! fact! fact!, ← toNat_word (a := w.v65) (b := w.v66) (c := w.v67) (d := w.v68)
    fact! fact! fact! fact!] at product
  refine ⟨gated_word (z := w.v50) fact! fact! fact! fact! fun hz => ?_, ?_⟩
  · change w.v50 = 0 at hz
    have result {x r : F} (e : (w.v50 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v55) (r := w.v14) fact!, result (x := w.v56) (r := w.v15) fact!,
      result (x := w.v57) (r := w.v16) fact!, result (x := w.v58) (r := w.v17) fact!]
    refine encodes_limbs fact! fact! fact! fact! (BitVec.eq_of_toNat_eq ?_)
    have small : num w.v14 w.v15 w.v16 w.v17 < 2 ^ 32 := by
      have h0 : w.v14.val ≤ 255 := fact!
      have h1 : w.v15.val ≤ 255 := fact!
      have h2 : w.v16.val ≤ 255 := fact!
      have h3 : w.v17.val ≤ 255 := fact!
      clear * - h0 h1 h2 h3
      unfold num
      omega
    rw [toNat_word fact! fact! fact! fact!]
    refine Eq.trans ?_ (BitVec.toNat_mul _ _).symm
    clear * - product small
    unfold in_mem_read_0_val in_mem_read_1_val
    generalize toWord [w.v60, w.v61, w.v62, w.v63] = b at *
    generalize toWord [w.v65, w.v66, w.v67, w.v68] = c at *
    generalize b.toNat * c.toNat = n at *
    omega
  · have h : w.v43 * (-1) = 0 := fact!
    linear_combination -h
end

section
open Chips.Mul.Mul_is_mult

/-- A MULT row writes the low word of the signed 64-bit product to its destination and
the high word to HI. -/
theorem mult_computes (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (Isa.mul64s (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 0 32
      else 0) ∧
    Encodes (out_mem_write_3_val w)
      ((Isa.mul64s (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 32
        32) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2] at hw
  casesm* _ ∧ _
  have xb : w.v24 = w.v22 := sub_eq_zero.mp fact!
  have xc : w.v25 = w.v23 := sub_eq_zero.mp fact!
  obtain ⟨r, hr, er⟩ : ∃ r : F, r.val ≤ 127 ∧ w.v63 - (w.v22 * 128 + r) = 0 := ⟨w.v404, fact!,
    fact!⟩
  obtain ⟨s, hs, es⟩ : ∃ r : F, r.val ≤ 127 ∧ w.v68 - (w.v23 * 128 + r) = 0 := ⟨w.v405, fact!,
    fact!⟩
  have hx : w.v24.val ≤ 1 := bit_val_le fact!
  have hy : w.v25.val ≤ 1 := bit_val_le fact!
  have product := long_product (b0 := w.v60) (b1 := w.v61) (b2 := w.v62) (b3 := w.v63) (c0 :=
    w.v65) (c1 := w.v66) (c2 := w.v67) (c3 := w.v68) (x := w.v24) (y := w.v25) (p0 := w.v14) (p1
    := w.v15) (p2 := w.v16) (p3 := w.v17) (p4 := w.v18) (p5 := w.v19) (p6 := w.v20) (p7 := w.v21)
    (k0 := w.v6) (k1 := w.v7) (k2 := w.v8) (k3 := w.v9) (k4 := w.v10) (k5 := w.v11) (k6 := w.v12)
    (k7 := w.v13) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact!
  have mb := msb_value (e0 := w.v60) (e1 := w.v61) (e2 := w.v62) (e3 := w.v63) (m := w.v22)
    (r := r) fact! fact! fact! fact! fact! hr er
  have mc := msb_value (e0 := w.v65) (e1 := w.v66) (e2 := w.v67) (e3 := w.v68) (m := w.v23)
    (r := s) fact! fact! fact! fact! fact! hs es
  rw [xb, xc, mb, mc, ← toNat_word (a := w.v60) (b := w.v61) (c := w.v62) (d := w.v63)
    fact! fact! fact! fact!, ← toNat_word (a := w.v65) (b := w.v66) (c := w.v67) (d := w.v68)
    fact! fact! fact! fact!, ← signed_words] at product
  obtain ⟨lo, hi⟩ := halves fact! fact! fact! fact! fact! fact! fact! fact! product
  refine ⟨gated_word (z := w.v50) fact! fact! fact! fact! fun hz => ?_, ?_⟩
  · change w.v50 = 0 at hz
    have result {x r : F} (e : (w.v50 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v55) (r := w.v14) fact!, result (x := w.v56) (r := w.v15) fact!,
      result (x := w.v57) (r := w.v16) fact!, result (x := w.v58) (r := w.v17) fact!]
    exact lo
  · have real : w.v43 = 1 := sub_eq_zero.mp fact!
    have copy {h p v o : F} (a : p - h = 0) (b : w.v43 * (h - v) = 0) (c : o - v * w.v43 = 0) :
        o = p := by
      rw [real] at b c
      linear_combination c - b - a
    unfold out_mem_write_3_val
    rw [copy (h := w.v2) (p := w.v18) (v := w.v34) (o := w.v413) fact! fact! fact!,
      copy (h := w.v3) (p := w.v19) (v := w.v35) (o := w.v414) fact! fact! fact!,
      copy (h := w.v4) (p := w.v20) (v := w.v36) (o := w.v415) fact! fact! fact!,
      copy (h := w.v5) (p := w.v21) (v := w.v37) (o := w.v416) fact! fact! fact!]
    exact hi
end

section
open Chips.Mul.Mul_is_multu

/-- A MULTU row writes the low word of the unsigned 64-bit product to its destination and
the high word to HI. -/
theorem multu_computes (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (Isa.mul64u (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 0 32
      else 0) ∧
    Encodes (out_mem_write_3_val w)
      ((Isa.mul64u (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 32
        32) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2] at hw
  casesm* _ ∧ _
  have hx : w.v24.val ≤ 1 := by rw [show w.v24 = 0 from fact!]; decide
  have hy : w.v25.val ≤ 1 := by rw [show w.v25 = 0 from fact!]; decide
  have product := long_product (b0 := w.v60) (b1 := w.v61) (b2 := w.v62) (b3 := w.v63) (c0 :=
    w.v65) (c1 := w.v66) (c2 := w.v67) (c3 := w.v68) (x := w.v24) (y := w.v25) (p0 := w.v14) (p1
    := w.v15) (p2 := w.v16) (p3 := w.v17) (p4 := w.v18) (p5 := w.v19) (p6 := w.v20) (p7 := w.v21)
    (k0 := w.v6) (k1 := w.v7) (k2 := w.v8) (k3 := w.v9) (k4 := w.v10) (k5 := w.v11) (k6 := w.v12)
    (k7 := w.v13) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact!
  rw [show w.v24 = 0 from fact!, show w.v25 = 0 from fact!, ZMod.val_zero, mul_zero, mul_zero,
    add_zero, add_zero, ← toNat_word (a := w.v60) (b := w.v61) (c := w.v62) (d := w.v63)
    fact! fact! fact! fact!, ← toNat_word (a := w.v65) (b := w.v66) (c := w.v67) (d := w.v68)
    fact! fact! fact! fact!, ← unsigned_words] at product
  obtain ⟨lo, hi⟩ := halves fact! fact! fact! fact! fact! fact! fact! fact! product
  refine ⟨gated_word (z := w.v50) fact! fact! fact! fact! fun hz => ?_, ?_⟩
  · change w.v50 = 0 at hz
    have result {x r : F} (e : (w.v50 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v55) (r := w.v14) fact!, result (x := w.v56) (r := w.v15) fact!,
      result (x := w.v57) (r := w.v16) fact!, result (x := w.v58) (r := w.v17) fact!]
    exact lo
  · have real : w.v43 = 1 := sub_eq_zero.mp fact!
    have copy {h p v o : F} (a : p - h = 0) (b : w.v43 * (h - v) = 0) (c : o - v * w.v43 = 0) :
        o = p := by
      rw [real] at b c
      linear_combination c - b - a
    unfold out_mem_write_3_val
    rw [copy (h := w.v2) (p := w.v18) (v := w.v34) (o := w.v426) fact! fact! fact!,
      copy (h := w.v3) (p := w.v19) (v := w.v35) (o := w.v427) fact! fact! fact!,
      copy (h := w.v4) (p := w.v20) (v := w.v36) (o := w.v428) fact! fact! fact!,
      copy (h := w.v5) (p := w.v21) (v := w.v37) (o := w.v429) fact! fact! fact!]
    exact hi
end

/-- One column of the product. -/
private theorem column (n : ℕ) (h : n < 16777216) :
    ∃ p k : F, p.val ≤ 255 ∧ k.val ≤ 65535 ∧ p + k * 256 = (n : F) := by
  refine ⟨((n % 256 : ℕ) : F), ((n / 256 : ℕ) : F), ?_, ?_, ?_⟩
  · rw [val_nat (by omega)]; omega
  · rw [val_nat (by omega)]; omega
  · have := congrArg (fun n : ℕ => (n : F)) (Nat.mod_add_div n 256)
    push_cast at this
    linear_combination this

/-- Product and carry columns exist for all factors. -/
theorem product_witness {b0 b1 b2 b3 c0 c1 c2 c3 x y : F}
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255) (hc0 :
      c0.val ≤ 255) (hc1 : c1.val ≤ 255) (hc2 : c2.val ≤ 255) (hc3 : c3.val ≤ 255) (hx : x.val ≤
      1) (hy : y.val ≤ 1) :
    ∃ p0 p1 p2 p3 p4 p5 p6 p7 k0 k1 k2 k3 k4 k5 k6 k7 : F,
      (p0.val ≤ 255 ∧ p1.val ≤ 255 ∧ p2.val ≤ 255 ∧ p3.val ≤ 255 ∧ p4.val ≤ 255 ∧ p5.val ≤ 255 ∧
        p6.val ≤ 255 ∧ p7.val ≤ 255 ∧ k0.val ≤ 65535 ∧ k1.val ≤ 65535 ∧ k2.val ≤ 65535 ∧ k3.val ≤
        65535 ∧ k4.val ≤ 65535 ∧ k5.val ≤ 65535 ∧ k6.val ≤ 65535 ∧ k7.val ≤ 65535) ∧
      b0 * c0 - (k0 * 256 + p0) = 0 ∧
      p1 - k0 + k1 * 256 - (b0 * c1 + b1 * c0) = 0 ∧
      p2 - k1 + k2 * 256 - (b0 * c2 + b1 * c1 + b2 * c0) = 0 ∧
      p3 - k2 + k3 * 256 - (b0 * c3 + b1 * c2 + b2 * c1 + b3 * c0) = 0 ∧
      p4 - k3 + k4 * 256 - (b0 * (y * 255) + b1 * c3 + b2 * c2 + b3 * c1 + (x * 255) * c0) = 0 ∧
      p5 - k4 + k5 * 256 - (b0 * (y * 255) + b1 * (y * 255) + b2 * c3 + b3 * c2 + (x * 255) * c1 +
        (x * 255) * c0) = 0 ∧
      p6 - k5 + k6 * 256 - (b0 * (y * 255) + b1 * (y * 255) + b2 * (y * 255) + b3 * c3 + (x * 255)
        * c2 + (x * 255) * c1 + (x * 255) * c0) = 0 ∧
      p7 - k6 + k7 * 256 - (b0 * (y * 255) + b1 * (y * 255) + b2 * (y * 255) + b3 * (y * 255) + (x
        * 255) * c3 + (x * 255) * c2 + (x * 255) * c1 + (x * 255) * c0) = 0 := by
  have m00 : b0.val * c0.val ≤ 255 * 255 := Nat.mul_le_mul hb0 hc0
  have m01 : b0.val * c1.val ≤ 255 * 255 := Nat.mul_le_mul hb0 hc1
  have m02 : b0.val * c2.val ≤ 255 * 255 := Nat.mul_le_mul hb0 hc2
  have m03 : b0.val * c3.val ≤ 255 * 255 := Nat.mul_le_mul hb0 hc3
  have m10 : b1.val * c0.val ≤ 255 * 255 := Nat.mul_le_mul hb1 hc0
  have m11 : b1.val * c1.val ≤ 255 * 255 := Nat.mul_le_mul hb1 hc1
  have m12 : b1.val * c2.val ≤ 255 * 255 := Nat.mul_le_mul hb1 hc2
  have m13 : b1.val * c3.val ≤ 255 * 255 := Nat.mul_le_mul hb1 hc3
  have m20 : b2.val * c0.val ≤ 255 * 255 := Nat.mul_le_mul hb2 hc0
  have m21 : b2.val * c1.val ≤ 255 * 255 := Nat.mul_le_mul hb2 hc1
  have m22 : b2.val * c2.val ≤ 255 * 255 := Nat.mul_le_mul hb2 hc2
  have m23 : b2.val * c3.val ≤ 255 * 255 := Nat.mul_le_mul hb2 hc3
  have m30 : b3.val * c0.val ≤ 255 * 255 := Nat.mul_le_mul hb3 hc0
  have m31 : b3.val * c1.val ≤ 255 * 255 := Nat.mul_le_mul hb3 hc1
  have m32 : b3.val * c2.val ≤ 255 * 255 := Nat.mul_le_mul hb3 hc2
  have m33 : b3.val * c3.val ≤ 255 * 255 := Nat.mul_le_mul hb3 hc3
  have n0 : b0.val * y.val ≤ 255 * 1 := Nat.mul_le_mul hb0 hy
  have n1 : b1.val * y.val ≤ 255 * 1 := Nat.mul_le_mul hb1 hy
  have n2 : b2.val * y.val ≤ 255 * 1 := Nat.mul_le_mul hb2 hy
  have n3 : b3.val * y.val ≤ 255 * 1 := Nat.mul_le_mul hb3 hy
  have o0 : x.val * c0.val ≤ 1 * 255 := Nat.mul_le_mul hx hc0
  have o1 : x.val * c1.val ≤ 1 * 255 := Nat.mul_le_mul hx hc1
  have o2 : x.val * c2.val ≤ 1 * 255 := Nat.mul_le_mul hx hc2
  have o3 : x.val * c3.val ≤ 1 * 255 := Nat.mul_le_mul hx hc3
  obtain ⟨p0, k0, hp0, hk0, e0⟩ := column (b0.val * c0.val) (by omega)
  obtain ⟨p1, k1, hp1, hk1, e1⟩ := column (b0.val * c1.val + b1.val * c0.val + k0.val) (by omega)
  obtain ⟨p2, k2, hp2, hk2, e2⟩ := column (b0.val * c2.val + b1.val * c1.val + b2.val * c0.val +
    k1.val) (by omega)
  obtain ⟨p3, k3, hp3, hk3, e3⟩ := column (b0.val * c3.val + b1.val * c2.val + b2.val * c1.val +
    b3.val * c0.val + k2.val) (by omega)
  obtain ⟨p4, k4, hp4, hk4, e4⟩ := column (255 * (b0.val * y.val) + b1.val * c3.val + b2.val *
    c2.val + b3.val * c1.val + 255 * (x.val * c0.val) + k3.val) (by omega)
  obtain ⟨p5, k5, hp5, hk5, e5⟩ := column (255 * (b0.val * y.val) + 255 * (b1.val * y.val) +
    b2.val * c3.val + b3.val * c2.val + 255 * (x.val * c1.val) + 255 * (x.val * c0.val) + k4.val)
    (by omega)
  obtain ⟨p6, k6, hp6, hk6, e6⟩ := column (255 * (b0.val * y.val) + 255 * (b1.val * y.val) + 255 *
    (b2.val * y.val) + b3.val * c3.val + 255 * (x.val * c2.val) + 255 * (x.val * c1.val) + 255 *
    (x.val * c0.val) + k5.val) (by omega)
  obtain ⟨p7, k7, hp7, hk7, e7⟩ := column (255 * (b0.val * y.val) + 255 * (b1.val * y.val) + 255 *
    (b2.val * y.val) + 255 * (b3.val * y.val) + 255 * (x.val * c3.val) + 255 * (x.val * c2.val) +
    255 * (x.val * c1.val) + 255 * (x.val * c0.val) + k6.val) (by omega)
  push_cast [ZMod.natCast_zmod_val] at e0 e1 e2 e3 e4 e5 e6 e7
  exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, ⟨hp0, hp1, hp2, hp3, hp4,
    hp5, hp6, hp7, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩, by linear_combination -e0, by
    linear_combination e1, by linear_combination e2, by linear_combination e3, by
    linear_combination e4, by linear_combination e5, by linear_combination e6, by
    linear_combination e7⟩

theorem zero_bit : (0 : F).val ≤ 1 := by decide

section
open Chips.Mul.Mul_is_mul

/-- Every operand pair has a satisfying MUL row. -/
theorem mul_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.MUL b c) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, hc⟩ := limbs c
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hc
  obtain ⟨u, s, _, hu, hs, eu, _⟩ := maskWitness hx3
  obtain ⟨v, t, _, hv, ht, ev, _⟩ := maskWitness hy3
  replace hu : u.val ≤ 127 := Nat.le_of_lt_succ hu
  replace hv : v.val ≤ 127 := Nat.le_of_lt_succ hv
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [x0, x1, x2, x3] ∧ in_mem_read_1_val w = [y0, y1, y2, y3] := by
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, h⟩ :=
      product_witness (x := 0) (y := 0) hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 zero_bit zero_bit
    casesm* _ ∧ _
    refine ⟨
      { v0 := 0, v1 := 4, v2 := 0, v3 := 0, v4 := 0, v5 := 0, v6 := k0, v7 := k1, v8 := k2,
        v9 := k3, v10 := k4, v11 := k5, v12 := k6, v13 := k7, v14 := p0, v15 := p1, v16 := p2,
        v17 := p3, v18 := p4, v19 := p5, v20 := p6, v21 := p7, v22 := s, v23 := t, v24 := 0,
        v25 := 0, v30 := 0, v31 := 0, v32 := 0, v33 := 0, v34 := 0, v35 := 0, v36 := 0, v37 := 0,
        v38 := 0, v39 := 0, v40 := 0, v41 := 0, v42 := 0, v43 := 0, v44 := 0, v45 := 0, v46 := 0,
        v47 := 1, v48 := 2, v49 := 3, v50 := flag zero, v51 := 0, v52 := 0, v53 := 0, v54 := 0,
        v55 := limb zero p0, v56 := limb zero p1, v57 := limb zero p2, v58 := limb zero p3,
        v59 := 0, v60 := x0, v61 := x1, v62 := x2, v63 := x3, v64 := 0, v65 := y0, v66 := y1,
        v67 := y2, v68 := y3, v69 := 0, v391 := u, v392 := v, v393 := 5, v394 := 8, v395 := 0,
        v396 := 0, v397 := 0, v398 := 0, v399 := 0, v400 := 0, v401 := 0, v402 := 0, v403 := 0 },
          ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2, mul_zero]
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact limb_le fact! | exact result_gate _ _ | exact flag_limb _ _
        | exact sub_self _ | exact zero_mul _ | (rw [sub_self, mul_zero]; done)
      | decide
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := (mul_computes_alu w hw).1
  rw [eb, ec, hb.2, hc.2, hz] at h
  refine ⟨w, hw, hz, eb ▸ hb, ec ▸ hc, ?_⟩
  cases zero <;> exact h
end

section
open Chips.Mul.Mul_is_mult

/-- Every operand pair has a satisfying MULT row. -/
theorem mult_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w)
        (if zero then 0 else (Isa.mul64s b c).extractLsb' 0 32) ∧
      Encodes (out_mem_write_3_val w) ((Isa.mul64s b c).extractLsb' 32 32) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, hc⟩ := limbs c
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hc
  obtain ⟨u, s, _, hu, hs, eu, _⟩ := maskWitness hx3
  obtain ⟨v, t, _, hv, ht, ev, _⟩ := maskWitness hy3
  replace hu : u.val ≤ 127 := Nat.le_of_lt_succ hu
  replace hv : v.val ≤ 127 := Nat.le_of_lt_succ hv
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [x0, x1, x2, x3] ∧ in_mem_read_1_val w = [y0, y1, y2, y3] := by
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, h⟩ :=
      product_witness (x := s) (y := t) hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 (bit_val_le hs) (bit_val_le
        ht)
    casesm* _ ∧ _
    refine ⟨
      { v0 := 0, v1 := 4, v2 := p4, v3 := p5, v4 := p6, v5 := p7, v6 := k0, v7 := k1, v8 := k2,
        v9 := k3, v10 := k4, v11 := k5, v12 := k6, v13 := k7, v14 := p0, v15 := p1, v16 := p2,
        v17 := p3, v18 := p4, v19 := p5, v20 := p6, v21 := p7, v22 := s, v23 := t, v24 := s,
        v25 := t, v30 := 0, v31 := 0, v32 := 0, v33 := 0, v34 := p4, v35 := p5, v36 := p6,
        v37 := p7, v38 := 0, v39 := 0, v40 := 1, v41 := 3, v42 := 0, v43 := 1, v44 := 0, v45 := 0,
        v46 := 0, v47 := 32, v48 := 2, v49 := 3, v50 := flag zero, v51 := 0, v52 := 0, v53 := 0,
        v54 := 0, v55 := limb zero p0, v56 := limb zero p1, v57 := limb zero p2,
        v58 := limb zero p3, v59 := 0, v60 := x0, v61 := x1, v62 := x2, v63 := x3, v64 := 0,
        v65 := y0, v66 := y1, v67 := y2, v68 := y3, v69 := 0, v404 := u, v405 := v, v406 := 5,
        v407 := 8, v408 := 0, v409 := 0, v410 := 0, v411 := 0, v412 := 0, v413 := p4, v414 := p5,
        v415 := p6, v416 := p7 }, ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2, mul_one]
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact limb_le fact! | exact result_gate _ _ | exact flag_limb _ _
        | exact sub_self _ | exact zero_mul _ | (rw [sub_self, mul_zero]; done)
      | decide
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  obtain ⟨h, hi⟩ := mult_computes w hw
  rw [eb, ec, hb.2, hc.2, hz] at h
  rw [eb, ec, hb.2, hc.2] at hi
  refine ⟨w, hw, hz, eb ▸ hb, ec ▸ hc, ?_, hi⟩
  cases zero <;> exact h
end

section
open Chips.Mul.Mul_is_multu

/-- Every operand pair has a satisfying MULTU row. -/
theorem multu_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w)
        (if zero then 0 else (Isa.mul64u b c).extractLsb' 0 32) ∧
      Encodes (out_mem_write_3_val w) ((Isa.mul64u b c).extractLsb' 32 32) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, hc⟩ := limbs c
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hc
  obtain ⟨u, s, _, hu, hs, eu, _⟩ := maskWitness hx3
  obtain ⟨v, t, _, hv, ht, ev, _⟩ := maskWitness hy3
  replace hu : u.val ≤ 127 := Nat.le_of_lt_succ hu
  replace hv : v.val ≤ 127 := Nat.le_of_lt_succ hv
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [x0, x1, x2, x3] ∧ in_mem_read_1_val w = [y0, y1, y2, y3] := by
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, h⟩ :=
      product_witness (x := 0) (y := 0) hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 zero_bit zero_bit
    casesm* _ ∧ _
    refine ⟨
      { v0 := 0, v1 := 4, v2 := p4, v3 := p5, v4 := p6, v5 := p7, v6 := k0, v7 := k1, v8 := k2,
        v9 := k3, v10 := k4, v11 := k5, v12 := k6, v13 := k7, v14 := p0, v15 := p1, v16 := p2,
        v17 := p3, v18 := p4, v19 := p5, v20 := p6, v21 := p7, v22 := s, v23 := t, v24 := 0,
        v25 := 0, v30 := 0, v31 := 0, v32 := 0, v33 := 0, v34 := p4, v35 := p5, v36 := p6,
        v37 := p7, v38 := 0, v39 := 0, v40 := 1, v41 := 3, v42 := 0, v43 := 1, v44 := 0, v45 := 0,
        v46 := 0, v47 := 32, v48 := 2, v49 := 3, v50 := flag zero, v51 := 0, v52 := 0, v53 := 0,
        v54 := 0, v55 := limb zero p0, v56 := limb zero p1, v57 := limb zero p2,
        v58 := limb zero p3, v59 := 0, v60 := x0, v61 := x1, v62 := x2, v63 := x3, v64 := 0,
        v65 := y0, v66 := y1, v67 := y2, v68 := y3, v69 := 0, v417 := u, v418 := v, v419 := 5,
        v420 := 8, v421 := 0, v422 := 0, v423 := 0, v424 := 0, v425 := 0, v426 := p4, v427 := p5,
        v428 := p6, v429 := p7 }, ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2, mul_one]
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact limb_le fact! | exact result_gate _ _ | exact flag_limb _ _
        | exact sub_self _ | exact zero_mul _ | (rw [sub_self, mul_zero]; done)
      | decide
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  obtain ⟨h, hi⟩ := multu_computes w hw
  rw [eb, ec, hb.2, hc.2, hz] at h
  rw [eb, ec, hb.2, hc.2] at hi
  refine ⟨w, hw, hz, eb ▸ hb, ec ▸ hc, ?_, hi⟩
  cases zero <;> exact h
end

end ZirenDet.Bridge.Integer
