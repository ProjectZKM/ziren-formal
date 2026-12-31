import Projects.Ziren.ZkmCoreMachine.Integer.Mul
import Projects.Ziren.ZkmCoreMachine.Integer.Branch
import ZirenDet.Chips.DivRem

/-! DIV, DIVU, MOD and MODU rows. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord carries)
open ZirenDet.Bridge.Alu
open private maskWitness compareWitness from Projects.Ziren.ZkmCoreMachine.Alu.Existence

/-- One when the word is negative. -/
def negative (x : Isa.W) : ℕ := if x.msb then 1 else 0

/-- The unsigned value of the absolute value. The least word maps to 2^31. -/
def magnitude (x : Isa.W) : ℕ := if x.msb then 2 ^ 32 - x.toNat else x.toNat

theorem signed_split (x : Isa.W) : (x.toNat : ℤ) = x.toInt + 2 ^ 32 * negative x ∧
    negative x ≤ 1 ∧ -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 ∧
    (magnitude x : ℤ) = |x.toInt| ∧ (negative x = 1 ↔ x.toInt < 0) := by
  have lt := x.isLt
  have msb := BitVec.msb_eq_decide x
  rw [BitVec.toInt_eq_msb_cond]
  unfold negative magnitude
  cases h : x.msb <;> rw [h] at msb
  · have := of_decide_eq_false msb.symm
    simp only [Bool.false_eq_true, ite_false]
    rw [abs_of_nonneg (by omega)]
    omega
  · have := of_decide_eq_true msb.symm
    simp only [ite_true]
    rw [abs_of_nonpos (by push_cast; omega), Nat.cast_sub lt.le]
    push_cast
    simp only [true_and, true_iff]
    omega

/-- The 64-bit equation of a signed row determines the truncated quotient and remainder. The
least word divided by minus one gives itself, with remainder zero. -/
theorem signed_division {b c q r : Isa.W} {k : ℕ} (hc : c ≠ 0)
    (h : (q.toNat + 2 ^ 32 * (4294967295 * negative q)) *
      (c.toNat + 2 ^ 32 * (4294967295 * negative c)) % 2 ^ 64 +
      (r.toNat + 2 ^ 32 * (4294967295 * negative r)) =
      b.toNat + 2 ^ 32 * (4294967295 * if b = 2147483648#32 ∧ c = 4294967295#32 then 0
        else negative b) + 2 ^ 64 * k)
    (small : magnitude r < magnitude c) (neg : negative r = 1 → negative b = 1)
    (pos : r ≠ 0 → negative r = 0 → negative b = 0) : q = b.sdiv c ∧ r = b.srem c := by
  obtain ⟨eq, bq, lq, uq, -, -⟩ := signed_split q
  obtain ⟨ec, bc, lc, uc, mc, nc⟩ := signed_split c
  obtain ⟨er, br, lr, ur, mr, nr⟩ := signed_split r
  obtain ⟨eb, bb, lb, ub, -, nb⟩ := signed_split b
  have hc' : c.toInt ≠ 0 := fun z => hc (BitVec.toInt_inj.mp (z.trans rfl))
  have small' : |r.toInt| < |c.toInt| := by rw [← mr, ← mc]; exact_mod_cast small
  have product : |q.toInt * c.toInt| ≤ 2147483648 * 2147483648 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩)
      (abs_nonneg _) (by decide)
  obtain ⟨pl, pu⟩ := abs_le.mp product
  obtain ⟨t, ht⟩ : ∃ t : ℤ, ((q.toNat + 2 ^ 32 * (4294967295 * negative q)) *
      (c.toNat + 2 ^ 32 * (4294967295 * negative c)) % 2 ^ 64 : ℕ) =
      q.toInt * c.toInt + 2 ^ 64 * t := by
    refine ⟨q.toInt * negative c + c.toInt * negative q + 2 ^ 64 * (negative q * negative c) -
      ((q.toNat + 2 ^ 32 * (4294967295 * negative q)) *
        (c.toNat + 2 ^ 32 * (4294967295 * negative c)) / 2 ^ 64 : ℕ), ?_⟩
    have d := Nat.mod_add_div ((q.toNat + 2 ^ 32 * (4294967295 * negative q)) *
      (c.toNat + 2 ^ 32 * (4294967295 * negative c))) (2 ^ 64)
    zify at d ⊢
    rw [eq, ec] at d ⊢
    linear_combination d
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  simp only [Nat.cast_add] at h'
  rw [ht] at h'
  by_cases o : b = 2147483648#32 ∧ c = 4294967295#32
  · obtain ⟨rfl, rfl⟩ := o
    simp only [and_self, ite_true] at h'
    have c1 : (4294967295#32 : Isa.W).toInt = -1 := by decide
    rw [c1] at small' h' pl pu
    have r0 : r.toInt = 0 := by simpa using small'
    have b1 : (2147483648#32 : Isa.W).toNat = 2147483648 := by decide
    rw [b1] at h'
    push_cast at h'
    have q0 : q.toInt = -2147483648 := by omega
    constructor
    · rw [← BitVec.toInt_inj, q0]
      decide
    · rw [← BitVec.toInt_inj, r0]
      decide
  · rw [ite_eq_right o] at h'
    push_cast at h'
    have whole : q.toInt * c.toInt + r.toInt = b.toInt := by omega
    have quotient : b.toInt.tdiv c.toInt = q.toInt ∧ b.toInt.tmod c.toInt = r.toInt := by
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at small'
      rcases lt_or_ge b.toInt 0 with s | s
      · refine (Int.tdiv_tmod_unique' s.le hc').mpr ⟨by linear_combination whole, ?_, ?_⟩
        · omega
        · by_contra c
          have : negative b = 0 := pos (fun z => by rw [z] at c; exact c (by decide)) (by omega)
          omega
      · refine (Int.tdiv_tmod_unique s hc').mpr ⟨by linear_combination whole, ?_, ?_⟩
        · by_contra c
          have := neg (nr.mpr (by omega))
          omega
        · omega
    constructor
    · rw [← BitVec.toInt_inj, BitVec.toInt_sdiv, quotient.1, Int.bmod_eq_of_le (by omega) (by
      omega)]
    · rw [← BitVec.toInt_inj, BitVec.toInt_srem, quotient.2]

/-- The unsigned case has no wrap-around. -/
theorem unsigned_division {b c q r : Isa.W} {k : ℕ}
    (h : q.toNat * c.toNat % 2 ^ 64 + r.toNat = b.toNat + 2 ^ 64 * k)
    (small : r.toNat < c.toNat) : q = b.udiv c ∧ r = b.umod c := by
  have lq := q.isLt
  have lc := c.isLt
  have lb := b.isLt
  have product : q.toNat * c.toNat ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at h
  have whole : r.toNat + c.toNat * q.toNat = b.toNat := by
    rw [mul_comm]
    omega
  obtain ⟨hq, hr⟩ := (Nat.div_mod_unique (by omega)).mpr ⟨whole, small⟩
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [show b.udiv c = b / c from rfl, BitVec.toNat_udiv, hq]
  · apply BitVec.eq_of_toNat_eq
    rw [show b.umod c = b % c from rfl, BitVec.toNat_umod, hr]

/-- The flag of a zero test. -/
theorem flag_test {d i f : F} (e : 1 - i * d - f = 0) (z : f * d = 0) :
    f = if d = 0 then 1 else 0 := by
  split
  · rename_i h
    rw [h] at e
    linear_combination -e
  · rename_i h
    exact (mul_eq_zero.mp z).resolve_right h

/-- Four zero tests combined by products. -/
theorem all_flags {d0 d1 d2 d3 f0 f1 f2 f3 l h r : F} (h0 : f0 = if d0 = 0 then 1 else 0)
    (h1 : f1 = if d1 = 0 then 1 else 0) (h2 : f2 = if d2 = 0 then 1 else 0)
    (h3 : f3 = if d3 = 0 then 1 else 0) (el : l - f0 * f1 = 0) (eh : h - f2 * f3 = 0)
    (er : r - l * h = 0) :
    r = if d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 then 1 else 0 := by
  rw [sub_eq_zero.mp er, sub_eq_zero.mp el, sub_eq_zero.mp eh, h0, h1, h2, h3]
  by_cases c0 : d0 = 0 <;> by_cases c1 : d1 = 0 <;> by_cases c2 : d2 = 0 <;>
    by_cases c3 : d3 = 0 <;> simp [c0, c1, c2, c3]

/-- A word is a constant exactly when its limbs are. -/
theorem word_const {a b c d : F} (ha : a.val ≤ 255) (hb : b.val ≤ 255) (hc : c.val ≤ 255)
    (hd : d.val ≤ 255) {x y z t : F} (hx : x.val ≤ 255) (hy : y.val ≤ 255) (hz : z.val ≤ 255)
    (ht : t.val ≤ 255) :
    toWord [a,b,c,d] = toWord [x,y,z,t] ↔ a - x = 0 ∧ b - y = 0 ∧ c - z = 0 ∧ d - t = 0 := by
  simp only [sub_eq_zero]
  constructor
  · intro h
    rw [← BitVec.toNat_inj, toNat_word ha hb hc hd, toNat_word hx hy hz ht] at h
    simp only [num] at h
    exact ⟨ZMod.val_injective KB (by omega), ZMod.val_injective KB (by omega),
      ZMod.val_injective KB (by omega), ZMod.val_injective KB (by omega)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- The upper bytes of the sum are copies of the expected sign. -/
private theorem upper_byte {o s e : F} (ho : o * (o - 1) = 0) (hs : s * (s - 1) = 0)
    (a : (1 - o) * (s * (e - 255)) = 0) (b : (1 - o) * ((1 - s) * e) = 0) (c : o * e = 0) :
    e - (1 - o) * s * 255 = 0 := by
  rcases bit ho with rfl | rfl <;> rcases bit hs with rfl | rfl
  · linear_combination b
  · linear_combination a
  · linear_combination c
  · linear_combination c

/-- The carry chain adds the remainder to the product. -/
theorem sum_chain {p0 p1 p2 p3 p4 p5 p6 p7 r0 r1 r2 r3 n b0 b1 b2 b3 a0 a1 a2 a3 a4 a5 a6 a7 u : F}
    (hp0 : p0.val ≤ 255) (hp1 : p1.val ≤ 255) (hp2 : p2.val ≤ 255) (hp3 : p3.val ≤ 255) (hp4 :
      p4.val ≤ 255) (hp5 : p5.val ≤ 255) (hp6 : p6.val ≤ 255) (hp7 : p7.val ≤ 255) (hr0 : r0.val ≤
      255) (hr1 : r1.val ≤ 255) (hr2 : r2.val ≤ 255) (hr3 : r3.val ≤ 255) (hb0 : b0.val ≤ 255)
      (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255) (hn : n.val ≤ 1) (hu : u.val
      ≤ 1) (ha0 : a0.val ≤ 1) (ha1 : a1.val ≤ 1) (ha2 : a2.val ≤ 1) (ha3 : a3.val ≤ 1) (ha4 :
      a4.val ≤ 1) (ha5 : a5.val ≤ 1) (ha6 : a6.val ≤ 1) (ha7 : a7.val ≤ 1)
    (e0 : b0 - (p0 + r0 - a0 * 256) = 0) (e1 : b1 - (p1 + r1 - a1 * 256 + a0) = 0) (e2 : b2 - (p2
      + r2 - a2 * 256 + a1) = 0) (e3 : b3 - (p3 + r3 - a3 * 256 + a2) = 0) (e4 : p4 + n * 255 - a4
      * 256 + a3 - u * 255 = 0) (e5 : p5 + n * 255 - a5 * 256 + a4 - u * 255 = 0) (e6 : p6 + n *
      255 - a6 * 256 + a5 - u * 255 = 0) (e7 : p7 + n * 255 - a7 * 256 + a6 - u * 255 = 0) :
    num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 +
      (num r0 r1 r2 r3 + 2 ^ 32 * (4294967295 * n.val)) =
      num b0 b1 b2 b3 + 2 ^ 32 * (4294967295 * u.val) + 2 ^ 64 * a7.val := by
  have s0 : b0.val + 256 * a0.val = p0.val + r0.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e0
  have s1 : b1.val + 256 * a1.val = p1.val + r1.val + a0.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e1
  have s2 : b2.val + 256 * a2.val = p2.val + r2.val + a1.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e2
  have s3 : b3.val + 256 * a3.val = p3.val + r3.val + a2.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e3
  have s4 : 255 * u.val + 256 * a4.val = p4.val + 255 * n.val + a3.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination -e4
  have s5 : 255 * u.val + 256 * a5.val = p5.val + 255 * n.val + a4.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination -e5
  have s6 : 255 * u.val + 256 * a6.val = p6.val + 255 * n.val + a5.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination -e6
  have s7 : 255 * u.val + 256 * a7.val = p7.val + 255 * n.val + a6.val := by
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination -e7
  simp only [num]
  omega

/-- The absolute value columns of a signed operand. -/
theorem absolute {x0 x1 x2 x3 v0 v1 v2 v3 z0 z1 z2 z3 s m r : F}
    (hx0 : x0.val ≤ 255) (hx1 : x1.val ≤ 255) (hx2 : x2.val ≤ 255) (hx3 : x3.val ≤ 255)
    (hs : s = m) (hm : m * (m - 1) = 0) (hr : r.val ≤ 127) (e : x3 - (m * 128 + r) = 0)
    (p0 : (s - 1) * (x0 - v0) = 0) (p1 : (s - 1) * (x1 - v1) = 0)
    (p2 : (s - 1) * (x2 - v2) = 0) (p3 : (s - 1) * (x3 - v3) = 0)
    (g0 : (v0 * s).val ≤ 255) (g1 : (v1 * s).val ≤ 255) (g2 : (v2 * s).val ≤ 255)
    (g3 : (v3 * s).val ≤ 255) (y0 : s * z0 = 0) (y1 : s * z1 = 0) (y2 : s * z2 = 0)
    (y3 : s * z3 = 0)
    (c0 : s * ((x0 + v0 - z0) * (256 : F)⁻¹ * ((x0 + v0 - z0) * (256 : F)⁻¹ - 1)) = 0)
    (c1 : s * ((x1 + v1 - z1 + (x0 + v0 - z0) * (256 : F)⁻¹) * (256 : F)⁻¹ *
      ((x1 + v1 - z1 + (x0 + v0 - z0) * (256 : F)⁻¹) * (256 : F)⁻¹ - 1)) = 0)
    (c2 : s * ((x2 + v2 - z2 + (x1 + v1 - z1 + (x0 + v0 - z0) * (256 : F)⁻¹) * (256 : F)⁻¹) *
      (256 : F)⁻¹ * ((x2 + v2 - z2 + (x1 + v1 - z1 + (x0 + v0 - z0) * (256 : F)⁻¹) *
      (256 : F)⁻¹) * (256 : F)⁻¹ - 1)) = 0)
    (c3 : s * ((x3 + v3 - z3 + (x2 + v2 - z2 + (x1 + v1 - z1 + (x0 + v0 - z0) * (256 : F)⁻¹) *
      (256 : F)⁻¹) * (256 : F)⁻¹) * (256 : F)⁻¹ * ((x3 + v3 - z3 + (x2 + v2 - z2 +
      (x1 + v1 - z1 + (x0 + v0 - z0) * (256 : F)⁻¹) * (256 : F)⁻¹) * (256 : F)⁻¹) *
      (256 : F)⁻¹ - 1)) = 0) :
    num v0 v1 v2 v3 = magnitude (toWord [x0,x1,x2,x3]) ∧
      s.val = negative (toWord [x0,x1,x2,x3]) ∧
      v0.val ≤ 255 ∧ v1.val ≤ 255 ∧ v2.val ≤ 255 ∧ v3.val ≤ 255 := by
  have sign := msb_value hx0 hx1 hx2 hx3 hm hr e
  subst hs
  refine ⟨?_, sign, ?_⟩
  all_goals rcases bit hm with rfl | rfl
  · have : (toWord [x0,x1,x2,x3]).msb = false := by
      cases h : (toWord [x0,x1,x2,x3]).msb
      · rfl
      · rw [h] at sign
        exact absurd sign (by decide)
    have q {a b : F} (h : (0 - 1) * (a - b) = 0) : b = a := by linear_combination h
    rw [magnitude, this, q p0, q p1, q p2, q p3, toNat_word hx0 hx1 hx2 hx3]
    rfl
  · have top : (toWord [x0,x1,x2,x3]).msb = true := by
      cases h : (toWord [x0,x1,x2,x3]).msb
      · rw [h] at sign
        exact absurd sign (by decide)
      · rfl
    simp only [one_mul, mul_one] at *
    subst y0 y1 y2 y3
    have sum := carries hx0 hx1 hx2 hx3 g0 g1 g2 g3 zero_byte zero_byte zero_byte zero_byte
      c0 c1 c2 c3 rfl rfl rfl rfl
    have nat := congrArg BitVec.toNat sum
    rw [BitVec.toNat_add, toNat_word hx0 hx1 hx2 hx3, toNat_word g0 g1 g2 g3,
      toNat_word zero_byte zero_byte zero_byte zero_byte, show num (0 : F) 0 0 0 = 0 from rfl]
        at nat
    have big : 2147483648 ≤ num x0 x1 x2 x3 := by
      have := BitVec.msb_eq_decide (toWord [x0,x1,x2,x3])
      rw [top, toNat_word hx0 hx1 hx2 hx3] at this
      exact of_decide_eq_true this.symm
    rw [magnitude, top, ite_eq_left rfl, toNat_word hx0 hx1 hx2 hx3]
    have : num v0 v1 v2 v3 < 2 ^ 32 := by unfold num; omega
    have : num x0 x1 x2 x3 < 2 ^ 32 := by unfold num; omega
    omega
  · have q {a b : F} (h : (0 - 1) * (a - b) = 0) : b = a := by linear_combination h
    rw [q p0, q p1, q p2, q p3]
    exact ⟨hx0, hx1, hx2, hx3⟩
  · simp only [mul_one] at *
    exact ⟨g0, g1, g2, g3⟩

section
open Chips.DivRem.DivRem_is_div

set_option maxHeartbeats 1000000 in
/-- A DIV row has a nonzero divisor and writes the signed quotient, truncated toward zero, to its
destination and the remainder to HI. -/
theorem div_computes (w : W) (hw : constraints w) :
    toWord (in_mem_read_1_val w) ≠ 0 ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (toWord (in_mem_read_0_val w)).sdiv (toWord (in_mem_read_1_val w)) else 0) ∧
    Encodes (out_mem_write_3_val w)
      ((toWord (in_mem_read_0_val w)).srem (toWord (in_mem_read_1_val w))) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6] at hw
  casesm* _ ∧ _
  have z85 : w.v85 = 0 := fact!
  have m1 : w.v145 = 1 := by
    have e : 1 - w.v85 - w.v145 = 0 := fact!
    rw [z85] at e
    linear_combination -e
  have nonzero : toWord [w.v111, w.v112, w.v113, w.v114] ≠ 0 := by
    intro h
    have all := all_flags (r := w.v85) (flag_test (d := w.v111) (i := w.v75) (f := w.v76) fact!
      fact!)
      (flag_test (d := w.v112) (i := w.v77) (f := w.v78) fact! fact!)
      (flag_test (d := w.v113) (i := w.v79) (f := w.v80) fact! fact!)
      (flag_test (d := w.v114) (i := w.v81) (f := w.v82) fact! fact!) (l := w.v83) (h := w.v84)
      fact! fact! fact!
    have limbs := (word_const (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114) fact! fact!
      fact! fact! zero_byte zero_byte zero_byte zero_byte).mp (h.trans rfl)
    simp only [sub_zero] at limbs
    rw [z85, ite_eq_left limbs] at all
    exact absurd all (by decide)
  simp only [z85, m1, mul_one, one_mul, sub_zero, zero_add] at *
  have absc := absolute (x0 := w.v111) (x1 := w.v112) (x2 := w.v113) (x3 := w.v114) (v0 := w.v14)
    (v1 := w.v15) (v2 := w.v16) (v3 := w.v17) (z0 := w.v42) (z1 := w.v43) (z2 := w.v44) (z3 :=
    w.v45) (s := w.v144) (m := w.v141) (r := w.v574) fact! fact! fact! fact! (sub_eq_zero.mp
    fact!).symm fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact!
  have absr := absolute (x0 := w.v6) (x1 := w.v7) (x2 := w.v8) (x3 := w.v9) (v0 := w.v10) (v1 :=
    w.v11) (v2 := w.v12) (v3 := w.v13) (z0 := w.v46) (z1 := w.v47) (z2 := w.v48) (z3 := w.v49) (s
    := w.v143) (m := w.v140) (r := w.v575) fact! fact! fact! fact! (sub_eq_zero.mp fact!).symm
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact!
  obtain ⟨mc, nc, vc0, vc1, vc2, vc3⟩ := absc
  obtain ⟨mr, nr, vr0, vr1, vr2, vr3⟩ := absr
  have e18 : w.v18 = w.v14 := sub_eq_zero.mp fact!
  have e19 : w.v19 = w.v15 := sub_eq_zero.mp fact!
  have e20 : w.v20 = w.v16 := sub_eq_zero.mp fact!
  have e21 : w.v21 = w.v17 := sub_eq_zero.mp fact!
  have h66 : w.v66 = 1 := sub_eq_zero.mp fact!
  have h64 : w.v64 = 0 := fact!
  have h65 : w.v65 = 0 := fact!
  have h63 : w.v63 = 1 := by
    have e : (w.v63 - 1) * (w.v64 + w.v65 - 1) = 0 := fact!
    rw [h64, h65] at e
    linear_combination -e
  have h52 : w.v52 = 1 := by
    have e : w.v66 - (w.v64 * (1 - w.v65) + w.v63 * w.v52) = 0 := fact!
    rw [h66, h64, h63] at e
    linear_combination -e
  have order := compared (p0 := w.v10) (p1 := w.v11) (p2 := w.v12) (p3 := w.v13) (q0 := w.v18) (q1
    := w.v19) (q2 := w.v20) (q3 := w.v21) (f0 := w.v54) (f1 := w.v55) (f2 := w.v56) (f3 := w.v57)
    (e := w.v53) (i := w.v58) (x := w.v59) (y := w.v60) (s := w.v52) vr0 vr1 vr2 (e18 ▸ vc0) (e19
    ▸ vc1) (e20 ▸ vc2) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact!
  have less : num w.v10 w.v11 w.v12 w.v13 < num w.v18 w.v19 w.v20 w.v21 := by
    by_contra c
    rw [h52, ite_eq_right c] at order
    exact absurd order (by decide)
  rw [e18, e19, e20, e21] at less
  have hx : w.v40.val ≤ 1 := bit_val_le fact!
  have hy : w.v41.val ≤ 1 := bit_val_le fact!
  have sq : w.v40.val = negative (toWord [w.v2, w.v3, w.v4, w.v5]) := by
    rw [show w.v40 = w.v38 from sub_eq_zero.mp fact!]
    exact msb_value (r := w.v569) fact! fact! fact! fact! fact! fact! fact!
  have sc : w.v41.val = negative (toWord [w.v111, w.v112, w.v113, w.v114]) := by
    rw [show w.v41 = w.v39 from sub_eq_zero.mp fact!]
    exact msb_value (r := w.v570) fact! fact! fact! fact! fact! fact! fact!
  have product := long_product (b0 := w.v2) (b1 := w.v3) (b2 := w.v4) (b3 := w.v5) (c0 := w.v111)
    (c1 := w.v112) (c2 := w.v113) (c3 := w.v114) (x := w.v40) (y := w.v41) (p0 := w.v30) (p1 :=
    w.v31) (p2 := w.v32) (p3 := w.v33) (p4 := w.v34) (p5 := w.v35) (p6 := w.v36) (p7 := w.v37) (k0
    := w.v22) (k1 := w.v23) (k2 := w.v24) (k3 := w.v25) (k4 := w.v26) (k5 := w.v27) (k6 := w.v28)
    (k7 := w.v29) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact!
  have h142 := bit (x := w.v142) fact!
  have h116 := bit (x := w.v116) fact!
  have hu : ((1 - w.v116) * w.v142).val ≤ 1 := by
    rcases h142 with h | h <;> rcases h116 with g | g <;> rw [h, g] <;> decide
  have chain := sum_chain (p0 := w.v30) (p1 := w.v31) (p2 := w.v32) (p3 := w.v33) (p4 := w.v34)
    (p5 := w.v35) (p6 := w.v36) (p7 := w.v37) (r0 := w.v6) (r1 := w.v7) (r2 := w.v8) (r3 := w.v9)
    (n := w.v143) (b0 := w.v106) (b1 := w.v107) (b2 := w.v108) (b3 := w.v109) (a0 := w.v67) (a1 :=
    w.v68) (a2 := w.v69) (a3 := w.v70) (a4 := w.v71) (a5 := w.v72) (a6 := w.v73) (a7 := w.v74) (u
    := (1 - w.v116) * w.v142) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! (bit_val_le fact!) hu (bit_val_le fact!) (bit_val_le fact!)
    (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!)
    (bit_val_le fact!) fact! fact! fact! fact! (upper_byte (o := w.v116) (s := w.v142) fact! fact!
    fact! fact! fact!) (upper_byte (o := w.v116) (s := w.v142) fact! fact! fact! fact! fact!)
    (upper_byte (o := w.v116) (s := w.v142) fact! fact! fact! fact! fact!) (upper_byte (o :=
    w.v116) (s := w.v142) fact! fact! fact! fact! fact!)
  have signb : w.v142.val = negative (toWord [w.v106, w.v107, w.v108, w.v109]) := by
    rw [show w.v142 = w.v139 from (sub_eq_zero.mp fact!).symm]
    exact msb_value (r := w.v573) fact! fact! fact! fact! fact! fact! fact!
  have least := all_flags (r := w.v127) (flag_test (d := w.v106) (i := w.v117) (f := w.v118) fact!
    fact!)
    (flag_test (d := w.v107) (i := w.v119) (f := w.v120) fact! fact!)
    (flag_test (d := w.v108) (i := w.v121) (f := w.v122) fact! fact!)
    (flag_test (d := w.v109 - 128) (i := w.v123) (f := w.v124) fact! fact!) (l := w.v125)
    (h := w.v126) fact! fact! fact!
  have minus := all_flags (r := w.v138)
    (flag_test (d := w.v111 - 255) (i := w.v128) (f := w.v129) fact! fact!)
    (flag_test (d := w.v112 - 255) (i := w.v130) (f := w.v131) fact! fact!)
    (flag_test (d := w.v113 - 255) (i := w.v132) (f := w.v133) fact! fact!)
    (flag_test (d := w.v114 - 255) (i := w.v134) (f := w.v135) fact! fact!) (l := w.v136)
    (h := w.v137) fact! fact! fact!
  have lb := word_const (a := w.v106) (b := w.v107) (c := w.v108) (d := w.v109) (x := 0) (y := 0)
    (z := 0) (t := 128) fact! fact! fact! fact! zero_byte zero_byte zero_byte (by decide)
  have lc := word_const (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114) (x := 255)
    (y := 255) (z := 255) (t := 255) fact! fact! fact! fact! (by decide) (by decide) (by decide)
    (by decide)
  simp only [sub_zero] at lb
  simp only [← lb, show toWord [0, 0, 0, 128] = 2147483648#32 from by decide] at least
  simp only [← lc, show toWord [255, 255, 255, 255] = 4294967295#32 from by decide] at minus
  have over : ((1 - w.v116) * w.v142).val =
      if toWord [w.v106, w.v107, w.v108, w.v109] = 2147483648#32 ∧
        toWord [w.v111, w.v112, w.v113, w.v114] = 4294967295#32 then 0
      else negative (toWord [w.v106, w.v107, w.v108, w.v109]) := by
    have e : w.v116 - w.v127 * w.v138 = 0 := fact!
    rw [sub_eq_zero.mp e, least, minus, ← signb]
    by_cases h : toWord [w.v106, w.v107, w.v108, w.v109] = 2147483648#32 <;>
      by_cases g : toWord [w.v111, w.v112, w.v113, w.v114] = 4294967295#32 <;>
      simp [h, g]
  rw [product, over, sq, sc, nr, ← toNat_word (a := w.v2) (b := w.v3) (c := w.v4) (d := w.v5)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v6) (b := w.v7) (c := w.v8) (d := w.v9)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v106) (b := w.v107) (c := w.v108) (d := w.v109)
    fact! fact! fact! fact!] at chain
  rw [mr, mc] at less
  have neg : negative (toWord [w.v6, w.v7, w.v8, w.v9]) = 1 →
      negative (toWord [w.v106, w.v107, w.v108, w.v109]) = 1 := by
    intro h
    rw [← nr] at h
    have r1 : w.v143 = 1 := ZMod.val_injective KB h
    have e : w.v143 * (w.v142 - 1) = 0 := fact!
    rw [r1] at e
    rw [← signb, show w.v142 = 1 by linear_combination e]
    rfl
  have pos : toWord [w.v6, w.v7, w.v8, w.v9] ≠ 0 → negative (toWord [w.v6, w.v7, w.v8, w.v9]) = 0 →
      negative (toWord [w.v106, w.v107, w.v108, w.v109]) = 0 := by
    intro h g
    rw [← nr] at g
    have r0 : w.v143 = 0 := (ZMod.val_eq_zero _).mp g
    have e : (w.v6 + w.v7 + w.v8 + w.v9) * ((1 - w.v143) * w.v142) = 0 := fact!
    rw [r0, sub_zero, one_mul] at e
    rw [← signb, (mul_eq_zero.mp e).resolve_left ?_]
    · rfl
    · intro s
      apply h
      have h6 : w.v6.val ≤ 255 := fact!
      have h7 : w.v7.val ≤ 255 := fact!
      have h8 : w.v8.val ≤ 255 := fact!
      have h9 : w.v9.val ≤ 255 := fact!
      have : w.v6.val + w.v7.val + w.v8.val + w.v9.val = 0 := by
        refine nat_exact ?_ (by omega) (by omega)
        push_cast [ZMod.natCast_zmod_val]
        exact s
      apply BitVec.eq_of_toNat_eq
      rw [toNat_word h6 h7 h8 h9, zero_nat]
      unfold num
      omega
  obtain ⟨quotient, remainder⟩ := signed_division nonzero chain less neg pos
  refine ⟨nonzero, gated_word (z := w.v96) fact! fact! fact! fact! fun hz => ?_, ?_⟩
  · change w.v96 = 0 at hz
    have result {x r : F} (e : (w.v96 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v101) (r := w.v2) fact!, result (x := w.v102) (r := w.v3) fact!,
      result (x := w.v103) (r := w.v4) fact!, result (x := w.v104) (r := w.v5) fact!]
    exact encodes_limbs fact! fact! fact! fact! quotient
  · unfold out_mem_write_3_val
    rw [← sub_eq_zero.mp (show w.v6 - w.v150 = 0 from fact!),
      ← sub_eq_zero.mp (show w.v7 - w.v151 = 0 from fact!),
      ← sub_eq_zero.mp (show w.v8 - w.v152 = 0 from fact!),
      ← sub_eq_zero.mp (show w.v9 - w.v153 = 0 from fact!)]
    exact encodes_limbs fact! fact! fact! fact! remainder
end

section
open Chips.DivRem.DivRem_is_divu

set_option maxHeartbeats 1000000 in
/-- A DIVU row has a nonzero divisor and writes the unsigned quotient to its destination
and the remainder to HI. -/
theorem divu_computes (w : W) (hw : constraints w) :
    toWord (in_mem_read_1_val w) ≠ 0 ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (toWord (in_mem_read_0_val w)).udiv (toWord (in_mem_read_1_val w)) else 0) ∧
    Encodes (out_mem_write_3_val w)
      ((toWord (in_mem_read_0_val w)).umod (toWord (in_mem_read_1_val w))) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6] at hw
  casesm* _ ∧ _
  have z85 : w.v85 = 0 := fact!
  have m1 : w.v145 = 1 := by
    have e : 1 - w.v85 - w.v145 = 0 := fact!
    rw [z85] at e
    linear_combination -e
  have nonzero : toWord [w.v111, w.v112, w.v113, w.v114] ≠ 0 := by
    intro h
    have all := all_flags (r := w.v85) (flag_test (d := w.v111) (i := w.v75) (f := w.v76) fact!
      fact!)
      (flag_test (d := w.v112) (i := w.v77) (f := w.v78) fact! fact!)
      (flag_test (d := w.v113) (i := w.v79) (f := w.v80) fact! fact!)
      (flag_test (d := w.v114) (i := w.v81) (f := w.v82) fact! fact!) (l := w.v83) (h := w.v84)
      fact! fact! fact!
    have limbs := (word_const (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114) fact! fact!
      fact! fact! zero_byte zero_byte zero_byte zero_byte).mp (h.trans rfl)
    simp only [sub_zero] at limbs
    rw [z85, ite_eq_left limbs] at all
    exact absurd all (by decide)
  simp only [z85, m1, mul_one, one_mul, sub_zero, zero_add] at *
  have n143 : w.v143 = 0 := by
    have e : (0 : F) - w.v143 = 0 := fact!
    linear_combination -e
  have n144 : w.v144 = 0 := by
    have e : (0 : F) - w.v144 = 0 := fact!
    linear_combination -e
  have same {s a b : F} (z : s = 0) (h : (s - 1) * (a - b) = 0) : b = a := by
    rw [z] at h
    linear_combination h
  have a14 : w.v14 = w.v111 := same n144 fact!
  have a15 : w.v15 = w.v112 := same n144 fact!
  have a16 : w.v16 = w.v113 := same n144 fact!
  have a17 : w.v17 = w.v114 := same n144 fact!
  have a10 : w.v10 = w.v6 := same n143 fact!
  have a11 : w.v11 = w.v7 := same n143 fact!
  have a12 : w.v12 = w.v8 := same n143 fact!
  have a13 : w.v13 = w.v9 := same n143 fact!
  have b14 : w.v14.val ≤ 255 := by rw [a14]; exact fact!
  have b15 : w.v15.val ≤ 255 := by rw [a15]; exact fact!
  have b16 : w.v16.val ≤ 255 := by rw [a16]; exact fact!
  have b17 : w.v17.val ≤ 255 := by rw [a17]; exact fact!
  have b10 : w.v10.val ≤ 255 := by rw [a10]; exact fact!
  have b11 : w.v11.val ≤ 255 := by rw [a11]; exact fact!
  have b12 : w.v12.val ≤ 255 := by rw [a12]; exact fact!
  have b13 : w.v13.val ≤ 255 := by rw [a13]; exact fact!
  have e18 : w.v18 = w.v14 := sub_eq_zero.mp fact!
  have e19 : w.v19 = w.v15 := sub_eq_zero.mp fact!
  have e20 : w.v20 = w.v16 := sub_eq_zero.mp fact!
  have e21 : w.v21 = w.v17 := sub_eq_zero.mp fact!
  have h66 : w.v66 = 1 := sub_eq_zero.mp fact!
  have h64 : w.v64 = 0 := fact!
  have h65 : w.v65 = 0 := fact!
  have h63 : w.v63 = 1 := by
    have e : (w.v63 - 1) * (w.v64 + w.v65 - 1) = 0 := fact!
    rw [h64, h65] at e
    linear_combination -e
  have h52 : w.v52 = 1 := by
    have e : w.v66 - (w.v64 * (1 - w.v65) + w.v63 * w.v52) = 0 := fact!
    rw [h66, h64, h63] at e
    linear_combination -e
  have order := compared (p0 := w.v10) (p1 := w.v11) (p2 := w.v12) (p3 := w.v13) (q0 := w.v18) (q1
    := w.v19) (q2 := w.v20) (q3 := w.v21) (f0 := w.v54) (f1 := w.v55) (f2 := w.v56) (f3 := w.v57)
    (e := w.v53) (i := w.v58) (x := w.v59) (y := w.v60) (s := w.v52) b10 b11 b12 (e18 ▸ b14) (e19
    ▸ b15) (e20 ▸ b16) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact!
  have less : num w.v10 w.v11 w.v12 w.v13 < num w.v18 w.v19 w.v20 w.v21 := by
    by_contra c
    rw [h52, ite_eq_right c] at order
    exact absurd order (by decide)
  rw [e18, e19, e20, e21] at less
  have hx : w.v40.val ≤ 1 := by rw [show w.v40 = 0 from fact!]; decide
  have hy : w.v41.val ≤ 1 := by rw [show w.v41 = 0 from fact!]; decide
  have product := long_product (b0 := w.v2) (b1 := w.v3) (b2 := w.v4) (b3 := w.v5) (c0 := w.v111)
    (c1 := w.v112) (c2 := w.v113) (c3 := w.v114) (x := w.v40) (y := w.v41) (p0 := w.v30) (p1 :=
    w.v31) (p2 := w.v32) (p3 := w.v33) (p4 := w.v34) (p5 := w.v35) (p6 := w.v36) (p7 := w.v37) (k0
    := w.v22) (k1 := w.v23) (k2 := w.v24) (k3 := w.v25) (k4 := w.v26) (k5 := w.v27) (k6 := w.v28)
    (k7 := w.v29) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact!
  have h142 := bit (x := w.v142) fact!
  have h116 := bit (x := w.v116) fact!
  have hu : ((1 - w.v116) * w.v142).val ≤ 1 := by
    rcases h142 with h | h <;> rcases h116 with g | g <;> rw [h, g] <;> decide
  have chain := sum_chain (p0 := w.v30) (p1 := w.v31) (p2 := w.v32) (p3 := w.v33) (p4 := w.v34)
    (p5 := w.v35) (p6 := w.v36) (p7 := w.v37) (r0 := w.v6) (r1 := w.v7) (r2 := w.v8) (r3 := w.v9)
    (n := w.v143) (b0 := w.v106) (b1 := w.v107) (b2 := w.v108) (b3 := w.v109) (a0 := w.v67) (a1 :=
    w.v68) (a2 := w.v69) (a3 := w.v70) (a4 := w.v71) (a5 := w.v72) (a6 := w.v73) (a7 := w.v74) (u
    := (1 - w.v116) * w.v142) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! (bit_val_le fact!) hu (bit_val_le fact!) (bit_val_le fact!)
    (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!)
    (bit_val_le fact!) fact! fact! fact! fact! (upper_byte (o := w.v116) (s := w.v142) fact! fact!
    fact! fact! fact!) (upper_byte (o := w.v116) (s := w.v142) fact! fact! fact! fact! fact!)
    (upper_byte (o := w.v116) (s := w.v142) fact! fact! fact! fact! fact!) (upper_byte (o :=
    w.v116) (s := w.v142) fact! fact! fact! fact! fact!)
  have n142 : w.v142 = 0 := by
    have e : (0 : F) - w.v142 = 0 := fact!
    linear_combination -e
  rw [product, n142, n143, show w.v40 = 0 from fact!, show w.v41 = 0 from fact!, mul_zero,
    ZMod.val_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, add_zero,
    ← toNat_word (a := w.v2) (b := w.v3) (c := w.v4) (d := w.v5)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v6) (b := w.v7) (c := w.v8) (d := w.v9)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v106) (b := w.v107) (c := w.v108) (d := w.v109)
    fact! fact! fact! fact!] at chain
  rw [a10, a11, a12, a13, a14, a15, a16, a17, ← toNat_word (a := w.v6) (b := w.v7) (c := w.v8) (d
    := w.v9)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114)
    fact! fact! fact! fact!] at less
  obtain ⟨quotient, remainder⟩ := unsigned_division chain less
  refine ⟨nonzero, gated_word (z := w.v96) fact! fact! fact! fact! fun hz => ?_, ?_⟩
  · change w.v96 = 0 at hz
    have result {x r : F} (e : (w.v96 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v101) (r := w.v2) fact!, result (x := w.v102) (r := w.v3) fact!,
      result (x := w.v103) (r := w.v4) fact!, result (x := w.v104) (r := w.v5) fact!]
    exact encodes_limbs fact! fact! fact! fact! quotient
  · unfold out_mem_write_3_val
    rw [← sub_eq_zero.mp (show w.v6 - w.v150 = 0 from fact!),
      ← sub_eq_zero.mp (show w.v7 - w.v151 = 0 from fact!),
      ← sub_eq_zero.mp (show w.v8 - w.v152 = 0 from fact!),
      ← sub_eq_zero.mp (show w.v9 - w.v153 = 0 from fact!)]
    exact encodes_limbs fact! fact! fact! fact! remainder
end

section
open Chips.DivRem.DivRem_is_mod

set_option maxHeartbeats 1000000 in
/-- A MOD row has a nonzero divisor and writes the signed remainder. -/
theorem mod_computes (w : W) (hw : constraints w) :
    toWord (in_mem_read_1_val w) ≠ 0 ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (toWord (in_mem_read_0_val w)).srem (toWord (in_mem_read_1_val w)) else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5] at hw
  casesm* _ ∧ _
  have z85 : w.v85 = 0 := fact!
  have m1 : w.v145 = 1 := by
    have e : 1 - w.v85 - w.v145 = 0 := fact!
    rw [z85] at e
    linear_combination -e
  have nonzero : toWord [w.v111, w.v112, w.v113, w.v114] ≠ 0 := by
    intro h
    have all := all_flags (r := w.v85) (flag_test (d := w.v111) (i := w.v75) (f := w.v76) fact!
      fact!)
      (flag_test (d := w.v112) (i := w.v77) (f := w.v78) fact! fact!)
      (flag_test (d := w.v113) (i := w.v79) (f := w.v80) fact! fact!)
      (flag_test (d := w.v114) (i := w.v81) (f := w.v82) fact! fact!) (l := w.v83) (h := w.v84)
      fact! fact! fact!
    have limbs := (word_const (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114) fact! fact!
      fact! fact! zero_byte zero_byte zero_byte zero_byte).mp (h.trans rfl)
    simp only [sub_zero] at limbs
    rw [z85, ite_eq_left limbs] at all
    exact absurd all (by decide)
  simp only [z85, m1, mul_one, one_mul, sub_zero, zero_add] at *
  have absc := absolute (x0 := w.v111) (x1 := w.v112) (x2 := w.v113) (x3 := w.v114) (v0 := w.v14)
    (v1 := w.v15) (v2 := w.v16) (v3 := w.v17) (z0 := w.v42) (z1 := w.v43) (z2 := w.v44) (z3 :=
    w.v45) (s := w.v144) (m := w.v141) (r := w.v594) fact! fact! fact! fact! (sub_eq_zero.mp
    fact!).symm fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact!
  have absr := absolute (x0 := w.v6) (x1 := w.v7) (x2 := w.v8) (x3 := w.v9) (v0 := w.v10) (v1 :=
    w.v11) (v2 := w.v12) (v3 := w.v13) (z0 := w.v46) (z1 := w.v47) (z2 := w.v48) (z3 := w.v49) (s
    := w.v143) (m := w.v140) (r := w.v595) fact! fact! fact! fact! (sub_eq_zero.mp fact!).symm
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact!
  obtain ⟨mc, nc, vc0, vc1, vc2, vc3⟩ := absc
  obtain ⟨mr, nr, vr0, vr1, vr2, vr3⟩ := absr
  have e18 : w.v18 = w.v14 := sub_eq_zero.mp fact!
  have e19 : w.v19 = w.v15 := sub_eq_zero.mp fact!
  have e20 : w.v20 = w.v16 := sub_eq_zero.mp fact!
  have e21 : w.v21 = w.v17 := sub_eq_zero.mp fact!
  have h66 : w.v66 = 1 := sub_eq_zero.mp fact!
  have h64 : w.v64 = 0 := fact!
  have h65 : w.v65 = 0 := fact!
  have h63 : w.v63 = 1 := by
    have e : (w.v63 - 1) * (w.v64 + w.v65 - 1) = 0 := fact!
    rw [h64, h65] at e
    linear_combination -e
  have h52 : w.v52 = 1 := by
    have e : w.v66 - (w.v64 * (1 - w.v65) + w.v63 * w.v52) = 0 := fact!
    rw [h66, h64, h63] at e
    linear_combination -e
  have order := compared (p0 := w.v10) (p1 := w.v11) (p2 := w.v12) (p3 := w.v13) (q0 := w.v18) (q1
    := w.v19) (q2 := w.v20) (q3 := w.v21) (f0 := w.v54) (f1 := w.v55) (f2 := w.v56) (f3 := w.v57)
    (e := w.v53) (i := w.v58) (x := w.v59) (y := w.v60) (s := w.v52) vr0 vr1 vr2 (e18 ▸ vc0) (e19
    ▸ vc1) (e20 ▸ vc2) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact!
  have less : num w.v10 w.v11 w.v12 w.v13 < num w.v18 w.v19 w.v20 w.v21 := by
    by_contra c
    rw [h52, ite_eq_right c] at order
    exact absurd order (by decide)
  rw [e18, e19, e20, e21] at less
  have hx : w.v40.val ≤ 1 := bit_val_le fact!
  have hy : w.v41.val ≤ 1 := bit_val_le fact!
  have sq : w.v40.val = negative (toWord [w.v2, w.v3, w.v4, w.v5]) := by
    rw [show w.v40 = w.v38 from sub_eq_zero.mp fact!]
    exact msb_value (r := w.v589) fact! fact! fact! fact! fact! fact! fact!
  have sc : w.v41.val = negative (toWord [w.v111, w.v112, w.v113, w.v114]) := by
    rw [show w.v41 = w.v39 from sub_eq_zero.mp fact!]
    exact msb_value (r := w.v590) fact! fact! fact! fact! fact! fact! fact!
  have product := long_product (b0 := w.v2) (b1 := w.v3) (b2 := w.v4) (b3 := w.v5) (c0 := w.v111)
    (c1 := w.v112) (c2 := w.v113) (c3 := w.v114) (x := w.v40) (y := w.v41) (p0 := w.v30) (p1 :=
    w.v31) (p2 := w.v32) (p3 := w.v33) (p4 := w.v34) (p5 := w.v35) (p6 := w.v36) (p7 := w.v37) (k0
    := w.v22) (k1 := w.v23) (k2 := w.v24) (k3 := w.v25) (k4 := w.v26) (k5 := w.v27) (k6 := w.v28)
    (k7 := w.v29) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact!
  have h142 := bit (x := w.v142) fact!
  have h116 := bit (x := w.v116) fact!
  have hu : ((1 - w.v116) * w.v142).val ≤ 1 := by
    rcases h142 with h | h <;> rcases h116 with g | g <;> rw [h, g] <;> decide
  have chain := sum_chain (p0 := w.v30) (p1 := w.v31) (p2 := w.v32) (p3 := w.v33) (p4 := w.v34)
    (p5 := w.v35) (p6 := w.v36) (p7 := w.v37) (r0 := w.v6) (r1 := w.v7) (r2 := w.v8) (r3 := w.v9)
    (n := w.v143) (b0 := w.v106) (b1 := w.v107) (b2 := w.v108) (b3 := w.v109) (a0 := w.v67) (a1 :=
    w.v68) (a2 := w.v69) (a3 := w.v70) (a4 := w.v71) (a5 := w.v72) (a6 := w.v73) (a7 := w.v74) (u
    := (1 - w.v116) * w.v142) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! (bit_val_le fact!) hu (bit_val_le fact!) (bit_val_le fact!)
    (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!)
    (bit_val_le fact!) fact! fact! fact! fact! (upper_byte (o := w.v116) (s := w.v142) fact! fact!
    fact! fact! fact!) (upper_byte (o := w.v116) (s := w.v142) fact! fact! fact! fact! fact!)
    (upper_byte (o := w.v116) (s := w.v142) fact! fact! fact! fact! fact!) (upper_byte (o :=
    w.v116) (s := w.v142) fact! fact! fact! fact! fact!)
  have signb : w.v142.val = negative (toWord [w.v106, w.v107, w.v108, w.v109]) := by
    rw [show w.v142 = w.v139 from (sub_eq_zero.mp fact!).symm]
    exact msb_value (r := w.v593) fact! fact! fact! fact! fact! fact! fact!
  have least := all_flags (r := w.v127) (flag_test (d := w.v106) (i := w.v117) (f := w.v118) fact!
    fact!)
    (flag_test (d := w.v107) (i := w.v119) (f := w.v120) fact! fact!)
    (flag_test (d := w.v108) (i := w.v121) (f := w.v122) fact! fact!)
    (flag_test (d := w.v109 - 128) (i := w.v123) (f := w.v124) fact! fact!) (l := w.v125)
    (h := w.v126) fact! fact! fact!
  have minus := all_flags (r := w.v138)
    (flag_test (d := w.v111 - 255) (i := w.v128) (f := w.v129) fact! fact!)
    (flag_test (d := w.v112 - 255) (i := w.v130) (f := w.v131) fact! fact!)
    (flag_test (d := w.v113 - 255) (i := w.v132) (f := w.v133) fact! fact!)
    (flag_test (d := w.v114 - 255) (i := w.v134) (f := w.v135) fact! fact!) (l := w.v136)
    (h := w.v137) fact! fact! fact!
  have lb := word_const (a := w.v106) (b := w.v107) (c := w.v108) (d := w.v109) (x := 0) (y := 0)
    (z := 0) (t := 128) fact! fact! fact! fact! zero_byte zero_byte zero_byte (by decide)
  have lc := word_const (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114) (x := 255)
    (y := 255) (z := 255) (t := 255) fact! fact! fact! fact! (by decide) (by decide) (by decide)
    (by decide)
  simp only [sub_zero] at lb
  simp only [← lb, show toWord [0, 0, 0, 128] = 2147483648#32 from by decide] at least
  simp only [← lc, show toWord [255, 255, 255, 255] = 4294967295#32 from by decide] at minus
  have over : ((1 - w.v116) * w.v142).val =
      if toWord [w.v106, w.v107, w.v108, w.v109] = 2147483648#32 ∧
        toWord [w.v111, w.v112, w.v113, w.v114] = 4294967295#32 then 0
      else negative (toWord [w.v106, w.v107, w.v108, w.v109]) := by
    have e : w.v116 - w.v127 * w.v138 = 0 := fact!
    rw [sub_eq_zero.mp e, least, minus, ← signb]
    by_cases h : toWord [w.v106, w.v107, w.v108, w.v109] = 2147483648#32 <;>
      by_cases g : toWord [w.v111, w.v112, w.v113, w.v114] = 4294967295#32 <;>
      simp [h, g]
  rw [product, over, sq, sc, nr, ← toNat_word (a := w.v2) (b := w.v3) (c := w.v4) (d := w.v5)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v6) (b := w.v7) (c := w.v8) (d := w.v9)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v106) (b := w.v107) (c := w.v108) (d := w.v109)
    fact! fact! fact! fact!] at chain
  rw [mr, mc] at less
  have neg : negative (toWord [w.v6, w.v7, w.v8, w.v9]) = 1 →
      negative (toWord [w.v106, w.v107, w.v108, w.v109]) = 1 := by
    intro h
    rw [← nr] at h
    have r1 : w.v143 = 1 := ZMod.val_injective KB h
    have e : w.v143 * (w.v142 - 1) = 0 := fact!
    rw [r1] at e
    rw [← signb, show w.v142 = 1 by linear_combination e]
    rfl
  have pos : toWord [w.v6, w.v7, w.v8, w.v9] ≠ 0 → negative (toWord [w.v6, w.v7, w.v8, w.v9]) = 0 →
      negative (toWord [w.v106, w.v107, w.v108, w.v109]) = 0 := by
    intro h g
    rw [← nr] at g
    have r0 : w.v143 = 0 := (ZMod.val_eq_zero _).mp g
    have e : (w.v6 + w.v7 + w.v8 + w.v9) * ((1 - w.v143) * w.v142) = 0 := fact!
    rw [r0, sub_zero, one_mul] at e
    rw [← signb, (mul_eq_zero.mp e).resolve_left ?_]
    · rfl
    · intro s
      apply h
      have h6 : w.v6.val ≤ 255 := fact!
      have h7 : w.v7.val ≤ 255 := fact!
      have h8 : w.v8.val ≤ 255 := fact!
      have h9 : w.v9.val ≤ 255 := fact!
      have : w.v6.val + w.v7.val + w.v8.val + w.v9.val = 0 := by
        refine nat_exact ?_ (by omega) (by omega)
        push_cast [ZMod.natCast_zmod_val]
        exact s
      apply BitVec.eq_of_toNat_eq
      rw [toNat_word h6 h7 h8 h9, zero_nat]
      unfold num
      omega
  obtain ⟨quotient, remainder⟩ := signed_division nonzero chain less neg pos
  refine ⟨nonzero, gated_word (z := w.v96) fact! fact! fact! fact! fun hz => ?_⟩
  · change w.v96 = 0 at hz
    have result {x r : F} (e : (w.v96 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v101) (r := w.v6) fact!, result (x := w.v102) (r := w.v7) fact!,
      result (x := w.v103) (r := w.v8) fact!, result (x := w.v104) (r := w.v9) fact!]
    exact encodes_limbs fact! fact! fact! fact! remainder
end

section
open Chips.DivRem.DivRem_is_modu

set_option maxHeartbeats 1000000 in
/-- A MODU row has a nonzero divisor and writes the unsigned remainder. -/
theorem modu_computes (w : W) (hw : constraints w) :
    toWord (in_mem_read_1_val w) ≠ 0 ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (toWord (in_mem_read_0_val w)).umod (toWord (in_mem_read_1_val w)) else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5] at hw
  casesm* _ ∧ _
  have z85 : w.v85 = 0 := fact!
  have m1 : w.v145 = 1 := by
    have e : 1 - w.v85 - w.v145 = 0 := fact!
    rw [z85] at e
    linear_combination -e
  have nonzero : toWord [w.v111, w.v112, w.v113, w.v114] ≠ 0 := by
    intro h
    have all := all_flags (r := w.v85) (flag_test (d := w.v111) (i := w.v75) (f := w.v76) fact!
      fact!)
      (flag_test (d := w.v112) (i := w.v77) (f := w.v78) fact! fact!)
      (flag_test (d := w.v113) (i := w.v79) (f := w.v80) fact! fact!)
      (flag_test (d := w.v114) (i := w.v81) (f := w.v82) fact! fact!) (l := w.v83) (h := w.v84)
      fact! fact! fact!
    have limbs := (word_const (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114) fact! fact!
      fact! fact! zero_byte zero_byte zero_byte zero_byte).mp (h.trans rfl)
    simp only [sub_zero] at limbs
    rw [z85, ite_eq_left limbs] at all
    exact absurd all (by decide)
  simp only [z85, m1, mul_one, one_mul, sub_zero, zero_add] at *
  have n143 : w.v143 = 0 := by
    have e : (0 : F) - w.v143 = 0 := fact!
    linear_combination -e
  have n144 : w.v144 = 0 := by
    have e : (0 : F) - w.v144 = 0 := fact!
    linear_combination -e
  have same {s a b : F} (z : s = 0) (h : (s - 1) * (a - b) = 0) : b = a := by
    rw [z] at h
    linear_combination h
  have a14 : w.v14 = w.v111 := same n144 fact!
  have a15 : w.v15 = w.v112 := same n144 fact!
  have a16 : w.v16 = w.v113 := same n144 fact!
  have a17 : w.v17 = w.v114 := same n144 fact!
  have a10 : w.v10 = w.v6 := same n143 fact!
  have a11 : w.v11 = w.v7 := same n143 fact!
  have a12 : w.v12 = w.v8 := same n143 fact!
  have a13 : w.v13 = w.v9 := same n143 fact!
  have b14 : w.v14.val ≤ 255 := by rw [a14]; exact fact!
  have b15 : w.v15.val ≤ 255 := by rw [a15]; exact fact!
  have b16 : w.v16.val ≤ 255 := by rw [a16]; exact fact!
  have b17 : w.v17.val ≤ 255 := by rw [a17]; exact fact!
  have b10 : w.v10.val ≤ 255 := by rw [a10]; exact fact!
  have b11 : w.v11.val ≤ 255 := by rw [a11]; exact fact!
  have b12 : w.v12.val ≤ 255 := by rw [a12]; exact fact!
  have b13 : w.v13.val ≤ 255 := by rw [a13]; exact fact!
  have e18 : w.v18 = w.v14 := sub_eq_zero.mp fact!
  have e19 : w.v19 = w.v15 := sub_eq_zero.mp fact!
  have e20 : w.v20 = w.v16 := sub_eq_zero.mp fact!
  have e21 : w.v21 = w.v17 := sub_eq_zero.mp fact!
  have h66 : w.v66 = 1 := sub_eq_zero.mp fact!
  have h64 : w.v64 = 0 := fact!
  have h65 : w.v65 = 0 := fact!
  have h63 : w.v63 = 1 := by
    have e : (w.v63 - 1) * (w.v64 + w.v65 - 1) = 0 := fact!
    rw [h64, h65] at e
    linear_combination -e
  have h52 : w.v52 = 1 := by
    have e : w.v66 - (w.v64 * (1 - w.v65) + w.v63 * w.v52) = 0 := fact!
    rw [h66, h64, h63] at e
    linear_combination -e
  have order := compared (p0 := w.v10) (p1 := w.v11) (p2 := w.v12) (p3 := w.v13) (q0 := w.v18) (q1
    := w.v19) (q2 := w.v20) (q3 := w.v21) (f0 := w.v54) (f1 := w.v55) (f2 := w.v56) (f3 := w.v57)
    (e := w.v53) (i := w.v58) (x := w.v59) (y := w.v60) (s := w.v52) b10 b11 b12 (e18 ▸ b14) (e19
    ▸ b15) (e20 ▸ b16) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact!
  have less : num w.v10 w.v11 w.v12 w.v13 < num w.v18 w.v19 w.v20 w.v21 := by
    by_contra c
    rw [h52, ite_eq_right c] at order
    exact absurd order (by decide)
  rw [e18, e19, e20, e21] at less
  have hx : w.v40.val ≤ 1 := by rw [show w.v40 = 0 from fact!]; decide
  have hy : w.v41.val ≤ 1 := by rw [show w.v41 = 0 from fact!]; decide
  have product := long_product (b0 := w.v2) (b1 := w.v3) (b2 := w.v4) (b3 := w.v5) (c0 := w.v111)
    (c1 := w.v112) (c2 := w.v113) (c3 := w.v114) (x := w.v40) (y := w.v41) (p0 := w.v30) (p1 :=
    w.v31) (p2 := w.v32) (p3 := w.v33) (p4 := w.v34) (p5 := w.v35) (p6 := w.v36) (p7 := w.v37) (k0
    := w.v22) (k1 := w.v23) (k2 := w.v24) (k3 := w.v25) (k4 := w.v26) (k5 := w.v27) (k6 := w.v28)
    (k7 := w.v29) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact!
  have h142 := bit (x := w.v142) fact!
  have h116 := bit (x := w.v116) fact!
  have hu : ((1 - w.v116) * w.v142).val ≤ 1 := by
    rcases h142 with h | h <;> rcases h116 with g | g <;> rw [h, g] <;> decide
  have chain := sum_chain (p0 := w.v30) (p1 := w.v31) (p2 := w.v32) (p3 := w.v33) (p4 := w.v34)
    (p5 := w.v35) (p6 := w.v36) (p7 := w.v37) (r0 := w.v6) (r1 := w.v7) (r2 := w.v8) (r3 := w.v9)
    (n := w.v143) (b0 := w.v106) (b1 := w.v107) (b2 := w.v108) (b3 := w.v109) (a0 := w.v67) (a1 :=
    w.v68) (a2 := w.v69) (a3 := w.v70) (a4 := w.v71) (a5 := w.v72) (a6 := w.v73) (a7 := w.v74) (u
    := (1 - w.v116) * w.v142) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! (bit_val_le fact!) hu (bit_val_le fact!) (bit_val_le fact!)
    (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!) (bit_val_le fact!)
    (bit_val_le fact!) fact! fact! fact! fact! (upper_byte (o := w.v116) (s := w.v142) fact! fact!
    fact! fact! fact!) (upper_byte (o := w.v116) (s := w.v142) fact! fact! fact! fact! fact!)
    (upper_byte (o := w.v116) (s := w.v142) fact! fact! fact! fact! fact!) (upper_byte (o :=
    w.v116) (s := w.v142) fact! fact! fact! fact! fact!)
  have n142 : w.v142 = 0 := by
    have e : (0 : F) - w.v142 = 0 := fact!
    linear_combination -e
  rw [product, n142, n143, show w.v40 = 0 from fact!, show w.v41 = 0 from fact!, mul_zero,
    ZMod.val_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, add_zero,
    ← toNat_word (a := w.v2) (b := w.v3) (c := w.v4) (d := w.v5)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v6) (b := w.v7) (c := w.v8) (d := w.v9)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v106) (b := w.v107) (c := w.v108) (d := w.v109)
    fact! fact! fact! fact!] at chain
  rw [a10, a11, a12, a13, a14, a15, a16, a17, ← toNat_word (a := w.v6) (b := w.v7) (c := w.v8) (d
    := w.v9)
    fact! fact! fact! fact!,
    ← toNat_word (a := w.v111) (b := w.v112) (c := w.v113) (d := w.v114)
    fact! fact! fact! fact!] at less
  obtain ⟨quotient, remainder⟩ := unsigned_division chain less
  refine ⟨nonzero, gated_word (z := w.v96) fact! fact! fact! fact! fun hz => ?_⟩
  · change w.v96 = 0 at hz
    have result {x r : F} (e : (w.v96 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v101) (r := w.v6) fact!, result (x := w.v102) (r := w.v7) fact!,
      result (x := w.v103) (r := w.v8) fact!, result (x := w.v104) (r := w.v9) fact!]
    exact encodes_limbs fact! fact! fact! fact! remainder
end

/-- Columns of one zero test. -/
theorem test_witness (d : F) : ∃ i f : F, 1 - i * d - f = 0 ∧ f * (f - 1) = 0 ∧ f * d = 0 ∧
    f = if d = 0 then 1 else 0 := by
  by_cases h : d = 0
  · exact ⟨0, 1, by simp, by simp, by simp [h], by simp [h]⟩
  · exact ⟨d⁻¹, 0, by rw [inv_mul_cancel₀ h]; simp, by simp, by simp, by simp [h]⟩

private theorem scaled {x s : F} (hx : x.val ≤ 255) (hs : s * (s - 1) = 0) :
    (x * s).val ≤ 255 := by
  rcases bit hs with rfl | rfl
  · rw [mul_zero]
    exact zero_byte
  · rwa [mul_one]

/-- The three gated equations of an upper byte. -/
private theorem upper_gates {o s e : F} (ho : o * (o - 1) = 0) (hs : s * (s - 1) = 0)
    (h : e - (1 - o) * s * 255 = 0) : (1 - o) * (s * (e - 255)) = 0 ∧
      (1 - o) * ((1 - s) * e) = 0 ∧ o * e = 0 := by
  rw [sub_eq_zero.mp h]
  rcases bit ho with rfl | rfl <;> rcases bit hs with rfl | rfl <;> decide

/-- Carries of an exact 64-bit sum. -/
private theorem chain_witness {p0 p1 p2 p3 p4 p5 p6 p7 r0 r1 r2 r3 n b0 b1 b2 b3 u : F} {k : ℕ}
    (hp0 : p0.val ≤ 255) (hp1 : p1.val ≤ 255) (hp2 : p2.val ≤ 255) (hp3 : p3.val ≤ 255) (hp4 :
      p4.val ≤ 255) (hp5 : p5.val ≤ 255) (hp6 : p6.val ≤ 255) (hp7 : p7.val ≤ 255) (hr0 : r0.val ≤
      255) (hr1 : r1.val ≤ 255) (hr2 : r2.val ≤ 255) (hr3 : r3.val ≤ 255) (hb0 : b0.val ≤ 255)
      (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255) (hn : n.val ≤ 1) (hu : u.val
      ≤ 1)
    (h : num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 +
      (num r0 r1 r2 r3 + 2 ^ 32 * (4294967295 * n.val)) =
      num b0 b1 b2 b3 + 2 ^ 32 * (4294967295 * u.val) + 2 ^ 64 * k) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 : F,
      (a0 * (a0 - 1) = 0 ∧ a1 * (a1 - 1) = 0 ∧ a2 * (a2 - 1) = 0 ∧ a3 * (a3 - 1) = 0 ∧ a4 * (a4 -
        1) = 0 ∧ a5 * (a5 - 1) = 0 ∧ a6 * (a6 - 1) = 0 ∧ a7 * (a7 - 1) = 0) ∧
      b0 - (p0 + r0 - a0 * 256) = 0 ∧
      b1 - (p1 + r1 - a1 * 256 + a0) = 0 ∧
      b2 - (p2 + r2 - a2 * 256 + a1) = 0 ∧
      b3 - (p3 + r3 - a3 * 256 + a2) = 0 ∧
      p4 + n * 255 - a4 * 256 + a3 - u * 255 = 0 ∧
      p5 + n * 255 - a5 * 256 + a4 - u * 255 = 0 ∧
      p6 + n * 255 - a6 * 256 + a5 - u * 255 = 0 ∧
      p7 + n * 255 - a7 * 256 + a6 - u * 255 = 0 := by
  have carry (t d A B : ℕ) (ht : t < 512) (hd : d < 256) (h : t + 256 * A = d + 256 * B) :
      ∃ a : F, a * (a - 1) = 0 ∧ a.val ≤ 1 ∧ (t : F) = d + a * 256 ∧ a.val + A = B := by
    have low : t % 256 = d := by omega
    refine ⟨((t / 256 : ℕ) : F), ?_, by rw [val_nat (by omega)]; omega, ?_, ?_⟩
    · have : t / 256 = 0 ∨ t / 256 = 1 := by omega
      rcases this with h | h <;> simp [h]
    · have := congrArg (fun n : ℕ => (n : F)) (Nat.mod_add_div t 256)
      push_cast at this
      rw [← low]
      linear_combination -this
    · rw [val_nat (by omega)]
      omega
  simp only [num] at h
  obtain ⟨a0, h0, v0, e0, g0⟩ := carry (p0.val + r0.val) (b0.val) (p1.val + r1.val + 256 * (p2.val
    + r2.val + 256 * (p3.val + r3.val + 256 * (p4.val + 255 * n.val + 256 * (p5.val + 255 * n.val
    + 256 * (p6.val + 255 * n.val + 256 * (p7.val + 255 * n.val + 256 * (0)))))))) (b1.val + 256 *
    (b2.val + 256 * (b3.val + 256 * (255 * u.val + 256 * (255 * u.val + 256 * (255 * u.val + 256 *
    (255 * u.val + 256 * (k)))))))) (by omega) (by omega) (by omega)
  clear h
  obtain ⟨a1, h1, v1, e1, g1⟩ := carry (p1.val + r1.val + a0.val) (b1.val) (p2.val + r2.val + 256
    * (p3.val + r3.val + 256 * (p4.val + 255 * n.val + 256 * (p5.val + 255 * n.val + 256 * (p6.val
    + 255 * n.val + 256 * (p7.val + 255 * n.val + 256 * (0))))))) (b2.val + 256 * (b3.val + 256 *
    (255 * u.val + 256 * (255 * u.val + 256 * (255 * u.val + 256 * (255 * u.val + 256 * (k)))))))
    (by omega) (by omega) (by omega)
  clear g0
  obtain ⟨a2, h2, v2, e2, g2⟩ := carry (p2.val + r2.val + a1.val) (b2.val) (p3.val + r3.val + 256
    * (p4.val + 255 * n.val + 256 * (p5.val + 255 * n.val + 256 * (p6.val + 255 * n.val + 256 *
    (p7.val + 255 * n.val + 256 * (0)))))) (b3.val + 256 * (255 * u.val + 256 * (255 * u.val + 256
    * (255 * u.val + 256 * (255 * u.val + 256 * (k)))))) (by omega) (by omega) (by omega)
  clear g1
  obtain ⟨a3, h3, v3, e3, g3⟩ := carry (p3.val + r3.val + a2.val) (b3.val) (p4.val + 255 * n.val +
    256 * (p5.val + 255 * n.val + 256 * (p6.val + 255 * n.val + 256 * (p7.val + 255 * n.val + 256
    * (0))))) (255 * u.val + 256 * (255 * u.val + 256 * (255 * u.val + 256 * (255 * u.val + 256 *
    (k))))) (by omega) (by omega) (by omega)
  clear g2
  obtain ⟨a4, h4, v4, e4, g4⟩ := carry (p4.val + 255 * n.val + a3.val) (255 * u.val) (p5.val + 255
    * n.val + 256 * (p6.val + 255 * n.val + 256 * (p7.val + 255 * n.val + 256 * (0)))) (255 *
    u.val + 256 * (255 * u.val + 256 * (255 * u.val + 256 * (k)))) (by omega) (by omega) (by
    omega)
  clear g3
  obtain ⟨a5, h5, v5, e5, g5⟩ := carry (p5.val + 255 * n.val + a4.val) (255 * u.val) (p6.val + 255
    * n.val + 256 * (p7.val + 255 * n.val + 256 * (0))) (255 * u.val + 256 * (255 * u.val + 256 *
    (k))) (by omega) (by omega) (by omega)
  clear g4
  obtain ⟨a6, h6, v6, e6, g6⟩ := carry (p6.val + 255 * n.val + a5.val) (255 * u.val) (p7.val + 255
    * n.val + 256 * (0)) (255 * u.val + 256 * (k)) (by omega) (by omega) (by omega)
  clear g5
  obtain ⟨a7, h7, v7, e7, g7⟩ := carry (p7.val + 255 * n.val + a6.val) (255 * u.val) (0) (k) (by
    omega) (by omega) (by omega)
  clear g6
  push_cast [ZMod.natCast_zmod_val] at e0 e1 e2 e3 e4 e5 e6 e7
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩,
    by linear_combination -e0, by linear_combination -e1, by linear_combination -e2,
      by linear_combination -e3,
    by linear_combination e4, by linear_combination e5, by linear_combination e6,
      by linear_combination e7⟩

/-- Columns of the absolute value of a word. -/
private theorem abs_witness (x : Isa.W) {s : F} (h : s = 0 ∨ s = 1 ∧ x.msb = true) :
    ∃ v0 v1 v2 v3 : F, v0.val ≤ 255 ∧ v1.val ≤ 255 ∧ v2.val ≤ 255 ∧ v3.val ≤ 255 ∧
      (v0 * s).val ≤ 255 ∧ (v1 * s).val ≤ 255 ∧ (v2 * s).val ≤ 255 ∧ (v3 * s).val ≤ 255 ∧
      num v0 v1 v2 v3 = (if s = 0 then x.toNat else magnitude x) ∧
      (s - 1) * (digit x.toNat - v0) = 0 ∧ (s - 1) * (digit (x.toNat / 256) - v1) = 0 ∧
      (s - 1) * (digit (x.toNat / 65536) - v2) = 0 ∧
      (s - 1) * (digit (x.toNat / 16777216) - v3) = 0 ∧
      let k0 := (digit x.toNat + v0 - 0) * (256 : F)⁻¹
      let k1 := (digit (x.toNat / 256) + v1 - 0 + k0) * (256 : F)⁻¹
      let k2 := (digit (x.toNat / 65536) + v2 - 0 + k1) * (256 : F)⁻¹
      let k3 := (digit (x.toNat / 16777216) + v3 - 0 + k2) * (256 : F)⁻¹
      s * (k0 * (k0 - 1)) = 0 ∧ s * (k1 * (k1 - 1)) = 0 ∧ s * (k2 * (k2 - 1)) = 0 ∧
      s * (k3 * (k3 - 1)) = 0 := by
  have hx := encodes_digits x
  rcases h with rfl | ⟨rfl, h⟩
  · refine ⟨_, _, _, _, digit_le _, digit_le _, digit_le _, digit_le _, by simp, by simp, by simp,
      by simp, ?_, by rw [sub_self, mul_zero], by rw [sub_self, mul_zero],
      by rw [sub_self, mul_zero], by rw [sub_self, mul_zero], zero_mul _, zero_mul _,
      zero_mul _, zero_mul _⟩
    rw [ite_eq_left rfl, ← toNat_word (digit_le _) (digit_le _) (digit_le _) (digit_le _), hx.2]
  · obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, k0, k1, k2, k3, sum⟩ :=
      add_witness x.toNat (-x).toNat
    have hn := encodes_digits (-x)
    have zero : Encodes [a0, a1, a2, a3] 0 := by
      refine encodes_limbs h0 h1 h2 h3 (sum.trans ?_)
      rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq,
        BitVec.add_neg_eq_sub, BitVec.sub_self]
      rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs zero
    refine ⟨_, _, _, _, digit_le (-x).toNat, digit_le ((-x).toNat / 256),
      digit_le ((-x).toNat / 65536), digit_le ((-x).toNat / 16777216),
      by rw [mul_one]; exact digit_le _, by rw [mul_one]; exact digit_le _,
      by rw [mul_one]; exact digit_le _, by rw [mul_one]; exact digit_le _, ?_,
      by rw [sub_self, zero_mul], by rw [sub_self, zero_mul], by rw [sub_self, zero_mul],
      by rw [sub_self, zero_mul], by rw [one_mul]; exact k0,
      by rw [one_mul]; exact k1, by rw [one_mul]; exact k2, by rw [one_mul]; exact k3⟩
    rw [ite_eq_right (by decide), ← toNat_word (digit_le _) (digit_le _) (digit_le _) (digit_le _),
      hn.2, magnitude, h, ite_eq_left rfl, BitVec.toNat_neg]
    have := x.isLt
    have := BitVec.msb_eq_decide x
    rw [h] at this
    have := of_decide_eq_true this.symm
    omega

/-- The truncated quotient and remainder satisfy the equation of a signed row. -/
private theorem signed_equation (b c : Isa.W) (hc : c ≠ 0) :
    (∃ k : ℕ, ((b.sdiv c).toNat + 2 ^ 32 * (4294967295 * negative (b.sdiv c))) *
      (c.toNat + 2 ^ 32 * (4294967295 * negative c)) % 2 ^ 64 +
      ((b.srem c).toNat + 2 ^ 32 * (4294967295 * negative (b.srem c))) =
      b.toNat + 2 ^ 32 * (4294967295 * if b = 2147483648#32 ∧ c = 4294967295#32 then 0
        else negative b) + 2 ^ 64 * k) ∧
    magnitude (b.srem c) < magnitude c ∧
    (negative (b.srem c) = 1 → negative b = 1) ∧
    (b.srem c ≠ 0 → negative (b.srem c) = 0 → negative b = 0) := by
  generalize hq : b.sdiv c = q
  generalize hr : b.srem c = r
  obtain ⟨eq, bq, lq, uq, -, -⟩ := signed_split q
  obtain ⟨ec, bc, lc, uc, mc, nc⟩ := signed_split c
  obtain ⟨er, br, lr, ur, mr, nr⟩ := signed_split r
  obtain ⟨eb, bb, lb, ub, -, nb⟩ := signed_split b
  have hc' : c.toInt ≠ 0 := fun z => hc (BitVec.toInt_inj.mp (z.trans rfl))
  have ri : r.toInt = b.toInt.tmod c.toInt := by rw [← hr, BitVec.toInt_srem]
  have qi : q.toInt = (b.toInt.tdiv c.toInt).bmod (2 ^ 32) := by rw [← hq, BitVec.toInt_sdiv]
  have whole := Int.mul_tdiv_add_tmod b.toInt c.toInt
  have small : |r.toInt| < |c.toInt| := by
    rw [ri, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
    rw [Int.natAbs_tmod]
    exact_mod_cast Nat.mod_lt _ (Int.natAbs_pos.mpr hc')
  have down : b.toInt ≤ 0 → r.toInt ≤ 0 := by
    intro h
    have := Int.tmod_nonneg c.toInt (show 0 ≤ -b.toInt by omega)
    rw [Int.neg_tmod] at this
    omega
  have up : 0 ≤ b.toInt → 0 ≤ r.toInt := by
    intro h
    rw [ri]
    exact Int.tmod_nonneg _ h
  have size : |b.toInt.tdiv c.toInt| ≤ 2147483648 := by
    rw [← Int.natCast_natAbs, Int.natAbs_tdiv]
    have := (Nat.div_le_self b.toInt.natAbs c.toInt.natAbs).trans
      (show b.toInt.natAbs ≤ 2147483648 by omega)
    exact_mod_cast this
  rw [← ri] at whole
  obtain ⟨sl, su⟩ := abs_lt.mp small
  obtain ⟨tl, tu⟩ := abs_le.mp size
  have value : q.toInt * c.toInt + r.toInt =
      (b.toNat + 2 ^ 32 * (4294967295 * if b = 2147483648#32 ∧ c = 4294967295#32 then 0
        else negative b) : ℕ) ∨ q.toInt * c.toInt + r.toInt + 2 ^ 64 =
      (b.toNat + 2 ^ 32 * (4294967295 * if b = 2147483648#32 ∧ c = 4294967295#32 then 0
        else negative b) : ℕ) := by
    by_cases o : b = 2147483648#32 ∧ c = 4294967295#32
    · obtain ⟨rfl, rfl⟩ := o
      left
      rw [← hq, ← hr]
      decide
    · have t : q.toInt = b.toInt.tdiv c.toInt := by
        rw [qi]
        refine Int.bmod_eq_of_le (by omega) ?_
        by_contra far
        have top : b.toInt.tdiv c.toInt = 2147483648 := by omega
        rw [top] at whole
        have c1 : c.toInt = -1 := by
          rcases abs_cases c.toInt with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at sl su <;> omega
        apply o
        constructor
        · rw [← BitVec.toInt_inj, show (2147483648#32 : Isa.W).toInt = -2147483648 by decide]
          rw [c1] at sl su whole
          simp only [abs_neg, abs_one] at sl su
          omega
        · rw [← BitVec.toInt_inj, c1]
          decide
      rw [ite_eq_right o, t]
      push_cast
      rw [mul_comm]
      omega
  refine ⟨?_, by rw [← mr, ← mc] at small; exact_mod_cast small, fun h => ?_, fun h g => ?_⟩
  · have d := Nat.mod_add_div ((q.toNat + 2 ^ 32 * (4294967295 * negative q)) *
      (c.toNat + 2 ^ 32 * (4294967295 * negative c))) (2 ^ 64)
    generalize ht : (if b = 2147483648#32 ∧ c = 4294967295#32 then 0 else negative b) = u at *
    have hu : u ≤ 1 := by
      rw [← ht]
      split <;> omega
    have product : ∃ t : ℤ, (((q.toNat + 2 ^ 32 * (4294967295 * negative q)) *
        (c.toNat + 2 ^ 32 * (4294967295 * negative c)) % 2 ^ 64 : ℕ) : ℤ) =
        q.toInt * c.toInt + 2 ^ 64 * t := by
      refine ⟨q.toInt * negative c + c.toInt * negative q + 2 ^ 64 * (negative q * negative c) -
        ((q.toNat + 2 ^ 32 * (4294967295 * negative q)) *
          (c.toNat + 2 ^ 32 * (4294967295 * negative c)) / 2 ^ 64 : ℕ), ?_⟩
      zify at d ⊢
      rw [eq, ec] at d ⊢
      linear_combination d
    obtain ⟨t, ht'⟩ := product
    clear d
    generalize (q.toNat + 2 ^ 32 * (4294967295 * negative q)) *
      (c.toNat + 2 ^ 32 * (4294967295 * negative c)) % 2 ^ 64 = P at *
    generalize q.toInt * c.toInt = z at *
    have sum : ∃ k : ℤ, (P : ℤ) + (r.toNat + 2 ^ 32 * (4294967295 * negative r) : ℕ) =
        (b.toNat + 2 ^ 32 * (4294967295 * u) : ℕ) + 2 ^ 64 * k := by
      rcases value with v | v
      · refine ⟨t + negative r, ?_⟩
        rw [← v, ht']
        push_cast
        rw [er]
        ring
      · refine ⟨t + negative r - 1, ?_⟩
        rw [← v, ht']
        push_cast
        rw [er]
        ring
    obtain ⟨k, hk⟩ := sum
    have := b.isLt
    refine ⟨k.toNat, ?_⟩
    omega
  · exact nb.mpr (by have := nr.mp h; by_contra c; have := up (by omega); omega)
  · by_contra c
    have b1 : b.toInt < 0 := nb.mp (by omega)
    have r1 := down b1.le
    have : ¬ r.toInt < 0 := fun x => by have := nr.mpr x; omega
    exact h (BitVec.toInt_inj.mp ((show r.toInt = 0 by omega).trans rfl))

section
open Chips.DivRem.DivRem_is_div

set_option maxHeartbeats 2000000 in
/-- Every operand pair with a nonzero divisor has a satisfying DIV row. -/
theorem div_exists (b c : Isa.W) (hc : c ≠ 0) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else b.sdiv c) ∧
      Encodes (out_mem_write_3_val w) (b.srem c) := by
  have eb := encodes_digits b
  have ec := encodes_digits c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536), digit
        (b.toNat / 16777216)] ∧
      in_mem_read_1_val w = [digit c.toNat, digit (c.toNat / 256), digit (c.toNat / 65536), digit
        (c.toNat / 16777216)] := by
    obtain ⟨⟨k, equation⟩, small, neg, pos⟩ := signed_equation b c hc
    generalize b.sdiv c = q at *
    generalize b.srem c = r at *
    have eq := encodes_digits q
    have er := encodes_digits r
    obtain ⟨sq, rq, hsq, hrq, dq⟩ := sign_witness (q.toNat / 16777216)
    obtain ⟨sc, rc, hsc, hrc, dc⟩ := sign_witness (c.toNat / 16777216)
    obtain ⟨sb, rb, hsb, hrb, db⟩ := sign_witness (b.toNat / 16777216)
    obtain ⟨sr, rr, hsr, hrr, dr⟩ := sign_witness (r.toNat / 16777216)
    have nq := msb_value (digit_le q.toNat) (digit_le (q.toNat / 256))
      (digit_le (q.toNat / 65536)) (digit_le (q.toNat / 16777216)) hsq hrq dq
    rw [eq.2] at nq
    change sq.val = negative q at nq
    have nc := msb_value (digit_le c.toNat) (digit_le (c.toNat / 256))
      (digit_le (c.toNat / 65536)) (digit_le (c.toNat / 16777216)) hsc hrc dc
    rw [ec.2] at nc
    change sc.val = negative c at nc
    have nb := msb_value (digit_le b.toNat) (digit_le (b.toNat / 256))
      (digit_le (b.toNat / 65536)) (digit_le (b.toNat / 16777216)) hsb hrb db
    rw [eb.2] at nb
    change sb.val = negative b at nb
    have nr := msb_value (digit_le r.toNat) (digit_le (r.toNat / 256))
      (digit_le (r.toNat / 65536)) (digit_le (r.toNat / 16777216)) hsr hrr dr
    rw [er.2] at nr
    change sr.val = negative r at nr
    have gate {s : F} {x : Isa.W} (h : s * (s - 1) = 0) (v : s.val = negative x) :
        s = 0 ∨ s = 1 ∧ x.msb = true := by
      rcases bit h with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr ⟨rfl, ?_⟩
        by_contra c
        rw [negative, ite_eq_right c] at v
        exact absurd v (by decide)
    have plain {s : F} {x : Isa.W} (v : s.val = negative x) :
        (if s = 0 then x.toNat else magnitude x) = magnitude x := by
      split
      · rename_i h
        rw [h, negative] at v
        unfold magnitude
        split at v
        · exact absurd v (by decide)
        · rw [ite_eq_right (by assumption)]
      · rfl
    obtain ⟨vc0, vc1, vc2, vc3, hvc0, hvc1, hvc2, hvc3, absc⟩ := abs_witness c (s := sc) (gate hsc
      nc)
    obtain ⟨vr0, vr1, vr2, vr3, hvr0, hvr1, hvr2, hvr3, absr⟩ := abs_witness r (s := sr) (gate hsr
      nr)
    obtain ⟨f0, f1, f2, f3, i, e, t, x, y, cmp⟩ := compareWitness hvr0 hvr1 hvr2 hvr3 hvc0 hvc1
      hvc2 hvc3
    obtain ⟨m1, h1, m1l, m1s, h1b, h1e, h1m⟩ := maskWitness hvr3
    obtain ⟨m2, h2, m2l, m2s, h2b, h2e, h2m⟩ := maskWitness hvc3
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, bnd, prod⟩ :=
      product_witness (x := sq) (y := sc) (digit_le q.toNat) (digit_le (q.toNat / 256))
        (digit_le (q.toNat / 65536)) (digit_le (q.toNat / 16777216)) (digit_le c.toNat)
        (digit_le (c.toNat / 256)) (digit_le (c.toNat / 65536)) (digit_le (c.toNat / 16777216))
        (bit_val_le hsq) (bit_val_le hsc)
    obtain ⟨j0, u0, ju0, bu0, uu0, vu0⟩ := test_witness (digit b.toNat)
    obtain ⟨j1, u1, ju1, bu1, uu1, vu1⟩ := test_witness (digit (b.toNat / 256))
    obtain ⟨j2, u2, ju2, bu2, uu2, vu2⟩ := test_witness (digit (b.toNat / 65536))
    obtain ⟨j3, u3, ju3, bu3, uu3, vu3⟩ := test_witness (digit (b.toNat / 16777216) - 128)
    obtain ⟨l0, w0, lw0, bw0, ww0, vw0⟩ := test_witness (digit c.toNat - 255)
    obtain ⟨l1, w1, lw1, bw1, ww1, vw1⟩ := test_witness (digit (c.toNat / 256) - 255)
    obtain ⟨l2, w2, lw2, bw2, ww2, vw2⟩ := test_witness (digit (c.toNat / 65536) - 255)
    obtain ⟨l3, w3, lw3, bw3, ww3, vw3⟩ := test_witness (digit (c.toNat / 16777216) - 255)
    obtain ⟨i0, z0, iz0, bz0, zz0, vz0⟩ := test_witness (digit c.toNat)
    obtain ⟨i1, z1, iz1, bz1, zz1, vz1⟩ := test_witness (digit (c.toNat / 256))
    obtain ⟨i2, z2, iz2, bz2, zz2, vz2⟩ := test_witness (digit (c.toNat / 65536))
    obtain ⟨i3, z3, iz3, bz3, zz3, vz3⟩ := test_witness (digit (c.toNat / 16777216))
    have bitmul {a b : F} (ha : a * (a - 1) = 0) (hb : b * (b - 1) = 0) :
        a * b * (a * b - 1) = 0 := by
      rcases bit ha with rfl | rfl <;> rcases bit hb with rfl | rfl <;> decide
    have bu01 := bitmul bu0 bu1
    have bu23 := bitmul bu2 bu3
    have buu := bitmul bu01 bu23
    have bw01 := bitmul bw0 bw1
    have bw23 := bitmul bw2 bw3
    have bww := bitmul bw01 bw23
    have bz01 := bitmul bz0 bz1
    have bz23 := bitmul bz2 bz3
    have nonzero : z0 * z1 * (z2 * z3) = 0 := by
      have all := all_flags vz0 vz1 vz2 vz3 (sub_self _) (sub_self _) (sub_self _)
      rw [all]
      refine ite_eq_right fun h => hc ?_
      have := (word_const (digit_le c.toNat) (digit_le (c.toNat / 256)) (digit_le (c.toNat / 65536))
        (digit_le (c.toNat / 16777216)) zero_byte zero_byte zero_byte zero_byte).mpr
        (by simpa only [sub_zero] using h)
      rw [ec.2] at this
      exact this.trans rfl
    have nonzero' : 0 - z0 * z1 * (z2 * z3) = 0 := by rw [nonzero, sub_self]
    obtain ⟨o, ho, oe⟩ : ∃ o : F, o * (o - 1) = 0 ∧
        o - u0 * u1 * (u2 * u3) * (w0 * w1 * (w2 * w3)) = 0 := ⟨_, bitmul buu bww, sub_self _⟩
    have least := all_flags vu0 vu1 vu2 vu3 (sub_self _) (sub_self _) (sub_self _)
    have minus := all_flags vw0 vw1 vw2 vw3 (sub_self _) (sub_self _) (sub_self _)
    have lb := word_const (digit_le b.toNat) (digit_le (b.toNat / 256)) (digit_le (b.toNat / 65536))
      (digit_le (b.toNat / 16777216)) (x := 0) (y := 0) (z := 0) (t := 128) zero_byte zero_byte
      zero_byte (by decide)
    have lc := word_const (digit_le c.toNat) (digit_le (c.toNat / 256)) (digit_le (c.toNat / 65536))
      (digit_le (c.toNat / 16777216)) (x := 255) (y := 255) (z := 255) (t := 255) (by decide)
      (by decide) (by decide) (by decide)
    simp only [sub_zero] at lb
    rw [eb.2, show toWord [0, 0, 0, 128] = 2147483648#32 from by decide] at lb
    rw [ec.2, show toWord [255, 255, 255, 255] = 4294967295#32 from by decide] at lc
    simp only [← lb] at least
    simp only [← lc] at minus
    have over : ((1 - o) * sb).val =
        if b = 2147483648#32 ∧ c = 4294967295#32 then 0 else negative b := by
      rw [sub_eq_zero.mp oe, least, minus, ← nb]
      by_cases h : b = 2147483648#32 <;> by_cases g : c = 4294967295#32 <;> simp [h, g]
    rw [← over, ← nq, ← nc, ← nr] at equation
    have total := long_product (b0 := digit q.toNat) (b1 := digit (q.toNat / 256))
      (b2 := digit (q.toNat / 65536)) (b3 := digit (q.toNat / 16777216)) (c0 := digit c.toNat)
      (c1 := digit (c.toNat / 256)) (c2 := digit (c.toNat / 65536))
      (c3 := digit (c.toNat / 16777216)) (x := sq) (y := sc) (digit_le _) (digit_le _)
      (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _)
      (bit_val_le hsq) (bit_val_le hsc) bnd.1 bnd.2.1 bnd.2.2.1 bnd.2.2.2.1 bnd.2.2.2.2.1
      bnd.2.2.2.2.2.1 bnd.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 prod.1 prod.2.1
      prod.2.2.1 prod.2.2.2.1 prod.2.2.2.2.1 prod.2.2.2.2.2.1 prod.2.2.2.2.2.2.1
      prod.2.2.2.2.2.2.2
    have num_word (x : Isa.W) : num (digit x.toNat) (digit (x.toNat / 256)) (digit (x.toNat /
      65536))
        (digit (x.toNat / 16777216)) = x.toNat := by
      rw [← toNat_word (digit_le _) (digit_le _) (digit_le _) (digit_le _), (encodes_digits x).2]
    rw [num_word, num_word] at total
    rw [← total, ← num_word r, ← num_word b] at equation
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, abits, s0, s1, s2, s3, s4, s5, s6, s7⟩ :=
      chain_witness (n := sr) (u := (1 - o) * sb) bnd.1 bnd.2.1 bnd.2.2.1 bnd.2.2.2.1 bnd.2.2.2.2.1
        bnd.2.2.2.2.2.1 bnd.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.1 (digit_le _) (digit_le _)
        (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _)
        (bit_val_le hsr)
        (by rcases bit ho with h | h <;> rcases bit hsb with g | g <;> rw [h, g] <;> decide)
          equation
    have g4 := upper_gates ho hsb s4
    have g5 := upper_gates ho hsb s5
    have g6 := upper_gates ho hsb s6
    have g7 := upper_gates ho hsb s7
    have less : t = 1 := by
      obtain ⟨c1, c2, c3, c4, c5, c6, _, d3, _, d2, _, d1, _, d0, _, dx, dy, di, _, _, ht, lt⟩ :=
        cmp
      have order := compared hvr0 hvr1 hvr2 hvc0 hvc1 hvc2 c1 c2 c3 c4 c5 c6 d3 d2 d1 d0 dx dy di
        ht lt
      rw [order, absr.2.2.2.2.1, absc.2.2.2.2.1, plain nr, plain nc, ite_eq_left small]
    have sign1 : sr * (sb - 1) = 0 := by
      rcases bit hsr with h | h
      · rw [h, zero_mul]
      · have : sb = 1 := ZMod.val_injective KB (by rw [nb, neg (by rw [← nr, h]; rfl)]; rfl)
        rw [this, sub_self, mul_zero]
    have sign2 : (digit r.toNat + digit (r.toNat / 256) + digit (r.toNat / 65536) +
        digit (r.toNat / 16777216)) * ((1 - sr) * sb) = 0 := by
      rcases bit hsr with h | h
      · by_cases z : r = 0
        · rw [z]
          simp [digit]
        · have : sb = 0 := (ZMod.val_eq_zero _).mp (by rw [nb, pos z (by rw [← nr, h]; rfl)])
          rw [this, mul_zero, mul_zero]
      · rw [h, sub_self, zero_mul, mul_zero]
    refine ⟨
      { v0 := 0, v1 := 4, v2 := digit q.toNat, v3 := digit (q.toNat / 256),
        v4 := digit (q.toNat / 65536), v5 := digit (q.toNat / 16777216), v6 := digit r.toNat,
        v7 := digit (r.toNat / 256), v8 := digit (r.toNat / 65536),
        v9 := digit (r.toNat / 16777216), v10 := vr0, v11 := vr1, v12 := vr2, v13 := vr3,
        v14 := vc0, v15 := vc1, v16 := vc2, v17 := vc3, v18 := vc0, v19 := vc1, v20 := vc2,
        v21 := vc3, v22 := k0, v23 := k1, v24 := k2, v25 := k3, v26 := k4, v27 := k5, v28 := k6,
        v29 := k7, v30 := p0, v31 := p1, v32 := p2, v33 := p3, v34 := p4, v35 := p5, v36 := p6,
        v37 := p7, v38 := sq, v39 := sc, v40 := sq, v41 := sc, v42 := 0, v43 := 0, v44 := 0,
        v45 := 0, v46 := 0, v47 := 0, v48 := 0, v49 := 0, v50 := m1, v51 := m2, v52 := t,
        v53 := e, v54 := f0, v55 := f1, v56 := f2, v57 := f3, v58 := i, v59 := x, v60 := y,
        v61 := h1, v62 := h2, v63 := 1, v64 := 0, v65 := 0, v66 := 1, v67 := a0, v68 := a1,
        v69 := a2, v70 := a3, v71 := a4, v72 := a5, v73 := a6, v74 := a7, v75 := i0, v76 := z0,
        v77 := i1, v78 := z1, v79 := i2, v80 := z2, v81 := i3, v82 := z3, v83 := z0 * z1,
        v84 := z2 * z3, v85 := 0, v90 := 0, v91 := 0, v92 := 0, v93 := 32, v94 := 2, v95 := 3,
        v96 := flag zero, v97 := 0, v98 := 0, v99 := 0, v100 := 0,
        v101 := limb zero (digit q.toNat), v102 := limb zero (digit (q.toNat / 256)),
        v103 := limb zero (digit (q.toNat / 65536)),
        v104 := limb zero (digit (q.toNat / 16777216)), v105 := 0, v106 := digit b.toNat,
        v107 := digit (b.toNat / 256), v108 := digit (b.toNat / 65536),
        v109 := digit (b.toNat / 16777216), v110 := 0, v111 := digit c.toNat,
        v112 := digit (c.toNat / 256), v113 := digit (c.toNat / 65536),
        v114 := digit (c.toNat / 16777216), v115 := 0, v116 := o, v117 := j0, v118 := u0,
        v119 := j1, v120 := u1, v121 := j2, v122 := u2, v123 := j3, v124 := u3, v125 := u0 * u1,
        v126 := u2 * u3, v127 := u0 * u1 * (u2 * u3), v128 := l0, v129 := w0, v130 := l1,
        v131 := w1, v132 := l2, v133 := w2, v134 := l3, v135 := w3, v136 := w0 * w1,
        v137 := w2 * w3, v138 := w0 * w1 * (w2 * w3), v139 := sb, v140 := sr, v141 := sc,
        v142 := sb, v143 := sr, v144 := sc, v145 := 1, v146 := 0, v147 := 0, v148 := 0, v149 := 0,
        v150 := digit r.toNat, v151 := digit (r.toNat / 256), v152 := digit (r.toNat / 65536),
        v153 := digit (r.toNat / 16777216), v154 := 0, v155 := 0, v156 := 1, v157 := 3, v158 := 0,
        v569 := rq, v570 := rc, v571 := h1, v572 := h2, v573 := rb, v574 := rc, v575 := rr,
        v576 := 5, v577 := 8, v578 := 0 }, ?_, rfl, rfl, rfl⟩
    clear total equation num_word
    subst less
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      constraints_4, constraints_5, constraints_6,
      mul_one, one_mul, sub_zero, zero_mul, mul_zero, zero_add, add_zero, sub_self, true_and,
        and_true]
    simp only [sub_zero, mul_zero, sub_self, true_and] at *
    casesm* _ ∧ _
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact digit_le _ | exact limb_le (digit_le _) | exact result_gate _ _
        | exact flag_limb _ _ | exact mul_eq_zero_of_right _ fact! | exact scaled (digit_le _) fact!
      | decide
  obtain ⟨w, hw, hz, h0, h1⟩ := row
  obtain ⟨_, h, hi⟩ := div_computes w hw
  rw [h0, h1, eb.2, ec.2, hz] at h
  rw [h0, h1, eb.2, ec.2] at hi
  refine ⟨w, hw, hz, h0 ▸ eb, h1 ▸ ec, ?_, hi⟩
  cases zero <;> exact h
end

section
open Chips.DivRem.DivRem_is_divu

set_option maxHeartbeats 2000000 in
/-- Every operand pair with a nonzero divisor has a satisfying DIVU row. -/
theorem divu_exists (b c : Isa.W) (hc : c ≠ 0) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else b.udiv c) ∧
      Encodes (out_mem_write_3_val w) (b.umod c) := by
  have eb := encodes_digits b
  have ec := encodes_digits c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536), digit
        (b.toNat / 16777216)] ∧
      in_mem_read_1_val w = [digit c.toNat, digit (c.toNat / 256), digit (c.toNat / 65536), digit
        (c.toNat / 16777216)] := by
    have equation : (b.udiv c).toNat * c.toNat % 2 ^ 64 + (b.umod c).toNat = b.toNat := by
      rw [show b.udiv c = b / c from rfl, show b.umod c = b % c from rfl, BitVec.toNat_udiv,
        BitVec.toNat_umod, mul_comm, Nat.mod_eq_of_lt, Nat.div_add_mod]
      have := Nat.mul_div_le b.toNat c.toNat
      have := b.isLt
      omega
    have small : (b.umod c).toNat < c.toNat := by
      rw [show b.umod c = b % c from rfl, BitVec.toNat_umod]
      refine Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h))
    generalize b.udiv c = q at *
    generalize b.umod c = r at *
    have eq := encodes_digits q
    have er := encodes_digits r
    obtain ⟨sq, rq, hsq, hrq, dq⟩ := sign_witness (q.toNat / 16777216)
    obtain ⟨sc, rc, hsc, hrc, dc⟩ := sign_witness (c.toNat / 16777216)
    obtain ⟨sb, rb, hsb, hrb, db⟩ := sign_witness (b.toNat / 16777216)
    obtain ⟨sr, rr, hsr, hrr, dr⟩ := sign_witness (r.toNat / 16777216)
    obtain ⟨vc0, vc1, vc2, vc3, hvc0, hvc1, hvc2, hvc3, absc⟩ := abs_witness c (s := 0) (Or.inl rfl)
    obtain ⟨vr0, vr1, vr2, vr3, hvr0, hvr1, hvr2, hvr3, absr⟩ := abs_witness r (s := 0) (Or.inl rfl)
    obtain ⟨f0, f1, f2, f3, i, e, t, x, y, cmp⟩ := compareWitness hvr0 hvr1 hvr2 hvr3 hvc0 hvc1
      hvc2 hvc3
    obtain ⟨m1, h1, m1l, m1s, h1b, h1e, h1m⟩ := maskWitness hvr3
    obtain ⟨m2, h2, m2l, m2s, h2b, h2e, h2m⟩ := maskWitness hvc3
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, bnd, prod⟩ :=
      product_witness (x := 0) (y := 0) (digit_le q.toNat) (digit_le (q.toNat / 256))
        (digit_le (q.toNat / 65536)) (digit_le (q.toNat / 16777216)) (digit_le c.toNat)
        (digit_le (c.toNat / 256)) (digit_le (c.toNat / 65536)) (digit_le (c.toNat / 16777216))
        zero_bit zero_bit
    obtain ⟨j0, u0, ju0, bu0, uu0, vu0⟩ := test_witness (digit b.toNat)
    obtain ⟨j1, u1, ju1, bu1, uu1, vu1⟩ := test_witness (digit (b.toNat / 256))
    obtain ⟨j2, u2, ju2, bu2, uu2, vu2⟩ := test_witness (digit (b.toNat / 65536))
    obtain ⟨j3, u3, ju3, bu3, uu3, vu3⟩ := test_witness (digit (b.toNat / 16777216) - 128)
    obtain ⟨l0, w0, lw0, bw0, ww0, vw0⟩ := test_witness (digit c.toNat - 255)
    obtain ⟨l1, w1, lw1, bw1, ww1, vw1⟩ := test_witness (digit (c.toNat / 256) - 255)
    obtain ⟨l2, w2, lw2, bw2, ww2, vw2⟩ := test_witness (digit (c.toNat / 65536) - 255)
    obtain ⟨l3, w3, lw3, bw3, ww3, vw3⟩ := test_witness (digit (c.toNat / 16777216) - 255)
    obtain ⟨i0, z0, iz0, bz0, zz0, vz0⟩ := test_witness (digit c.toNat)
    obtain ⟨i1, z1, iz1, bz1, zz1, vz1⟩ := test_witness (digit (c.toNat / 256))
    obtain ⟨i2, z2, iz2, bz2, zz2, vz2⟩ := test_witness (digit (c.toNat / 65536))
    obtain ⟨i3, z3, iz3, bz3, zz3, vz3⟩ := test_witness (digit (c.toNat / 16777216))
    have bitmul {a b : F} (ha : a * (a - 1) = 0) (hb : b * (b - 1) = 0) :
        a * b * (a * b - 1) = 0 := by
      rcases bit ha with rfl | rfl <;> rcases bit hb with rfl | rfl <;> decide
    have bu01 := bitmul bu0 bu1
    have bu23 := bitmul bu2 bu3
    have buu := bitmul bu01 bu23
    have bw01 := bitmul bw0 bw1
    have bw23 := bitmul bw2 bw3
    have bww := bitmul bw01 bw23
    have bz01 := bitmul bz0 bz1
    have bz23 := bitmul bz2 bz3
    have nonzero : z0 * z1 * (z2 * z3) = 0 := by
      have all := all_flags vz0 vz1 vz2 vz3 (sub_self _) (sub_self _) (sub_self _)
      rw [all]
      refine ite_eq_right fun h => hc ?_
      have := (word_const (digit_le c.toNat) (digit_le (c.toNat / 256)) (digit_le (c.toNat / 65536))
        (digit_le (c.toNat / 16777216)) zero_byte zero_byte zero_byte zero_byte).mpr
        (by simpa only [sub_zero] using h)
      rw [ec.2] at this
      exact this.trans rfl
    have nonzero' : 0 - z0 * z1 * (z2 * z3) = 0 := by rw [nonzero, sub_self]
    have total := long_product (b0 := digit q.toNat) (b1 := digit (q.toNat / 256))
      (b2 := digit (q.toNat / 65536)) (b3 := digit (q.toNat / 16777216)) (c0 := digit c.toNat)
      (c1 := digit (c.toNat / 256)) (c2 := digit (c.toNat / 65536))
      (c3 := digit (c.toNat / 16777216)) (x := 0) (y := 0) (digit_le _) (digit_le _)
      (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _)
      zero_bit zero_bit bnd.1 bnd.2.1 bnd.2.2.1 bnd.2.2.2.1 bnd.2.2.2.2.1
      bnd.2.2.2.2.2.1 bnd.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 prod.1 prod.2.1
      prod.2.2.1 prod.2.2.2.1 prod.2.2.2.2.1 prod.2.2.2.2.2.1 prod.2.2.2.2.2.2.1
      prod.2.2.2.2.2.2.2
    have num_word (x : Isa.W) : num (digit x.toNat) (digit (x.toNat / 256)) (digit (x.toNat /
      65536))
        (digit (x.toNat / 16777216)) = x.toNat := by
      rw [← toNat_word (digit_le _) (digit_le _) (digit_le _) (digit_le _), (encodes_digits x).2]
    rw [num_word, num_word] at total
    rw [ZMod.val_zero, mul_zero, mul_zero, add_zero, add_zero] at total
    replace equation : num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 +
        (r.toNat + 2 ^ 32 * (4294967295 * (0 : F).val)) =
        b.toNat + 2 ^ 32 * (4294967295 * (0 : F).val) + 2 ^ 64 * 0 := by
      rw [total, ZMod.val_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero]
      exact equation
    rw [← num_word r, ← num_word b] at equation
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, abits, s0, s1, s2, s3, s4, s5, s6, s7⟩ :=
      chain_witness (n := 0) (u := 0) bnd.1 bnd.2.1 bnd.2.2.1 bnd.2.2.2.1 bnd.2.2.2.2.1
        bnd.2.2.2.2.2.1 bnd.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.1 (digit_le _) (digit_le _)
        (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _)
        zero_bit
        zero_bit equation
    have less : t = 1 := by
      obtain ⟨c1, c2, c3, c4, c5, c6, _, d3, _, d2, _, d1, _, d0, _, dx, dy, di, _, _, ht, lt⟩ :=
        cmp
      have order := compared hvr0 hvr1 hvr2 hvc0 hvc1 hvc2 c1 c2 c3 c4 c5 c6 d3 d2 d1 d0 dx dy di
        ht lt
      rw [order, absr.2.2.2.2.1, absc.2.2.2.2.1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left
        small]
    refine ⟨
      { v0 := 0, v1 := 4, v2 := digit q.toNat, v3 := digit (q.toNat / 256),
        v4 := digit (q.toNat / 65536), v5 := digit (q.toNat / 16777216), v6 := digit r.toNat,
        v7 := digit (r.toNat / 256), v8 := digit (r.toNat / 65536),
        v9 := digit (r.toNat / 16777216), v10 := vr0, v11 := vr1, v12 := vr2, v13 := vr3,
        v14 := vc0, v15 := vc1, v16 := vc2, v17 := vc3, v18 := vc0, v19 := vc1, v20 := vc2,
        v21 := vc3, v22 := k0, v23 := k1, v24 := k2, v25 := k3, v26 := k4, v27 := k5, v28 := k6,
        v29 := k7, v30 := p0, v31 := p1, v32 := p2, v33 := p3, v34 := p4, v35 := p5, v36 := p6,
        v37 := p7, v38 := sq, v39 := sc, v40 := 0, v41 := 0, v42 := 0, v43 := 0, v44 := 0,
        v45 := 0, v46 := 0, v47 := 0, v48 := 0, v49 := 0, v50 := m1, v51 := m2, v52 := t,
        v53 := e, v54 := f0, v55 := f1, v56 := f2, v57 := f3, v58 := i, v59 := x, v60 := y,
        v61 := h1, v62 := h2, v63 := 1, v64 := 0, v65 := 0, v66 := 1, v67 := a0, v68 := a1,
        v69 := a2, v70 := a3, v71 := a4, v72 := a5, v73 := a6, v74 := a7, v75 := i0, v76 := z0,
        v77 := i1, v78 := z1, v79 := i2, v80 := z2, v81 := i3, v82 := z3, v83 := z0 * z1,
        v84 := z2 * z3, v85 := 0, v90 := 0, v91 := 0, v92 := 0, v93 := 32, v94 := 2, v95 := 3,
        v96 := flag zero, v97 := 0, v98 := 0, v99 := 0, v100 := 0,
        v101 := limb zero (digit q.toNat), v102 := limb zero (digit (q.toNat / 256)),
        v103 := limb zero (digit (q.toNat / 65536)),
        v104 := limb zero (digit (q.toNat / 16777216)), v105 := 0, v106 := digit b.toNat,
        v107 := digit (b.toNat / 256), v108 := digit (b.toNat / 65536),
        v109 := digit (b.toNat / 16777216), v110 := 0, v111 := digit c.toNat,
        v112 := digit (c.toNat / 256), v113 := digit (c.toNat / 65536),
        v114 := digit (c.toNat / 16777216), v115 := 0, v116 := 0, v117 := j0, v118 := u0,
        v119 := j1, v120 := u1, v121 := j2, v122 := u2, v123 := j3, v124 := u3, v125 := u0 * u1,
        v126 := u2 * u3, v127 := u0 * u1 * (u2 * u3), v128 := l0, v129 := w0, v130 := l1,
        v131 := w1, v132 := l2, v133 := w2, v134 := l3, v135 := w3, v136 := w0 * w1,
        v137 := w2 * w3, v138 := w0 * w1 * (w2 * w3), v139 := sb, v140 := sr, v141 := sc,
        v142 := 0, v143 := 0, v144 := 0, v145 := 1, v146 := 0, v147 := 0, v148 := 0, v149 := 0,
        v150 := digit r.toNat, v151 := digit (r.toNat / 256), v152 := digit (r.toNat / 65536),
        v153 := digit (r.toNat / 16777216), v154 := 0, v155 := 0, v156 := 1, v157 := 3, v158 := 0,
        v579 := rq, v580 := rc, v581 := h1, v582 := h2, v583 := rb, v584 := rc, v585 := rr,
        v586 := 5, v587 := 8, v588 := 0 }, ?_, rfl, rfl, rfl⟩
    clear total equation num_word
    subst less
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      constraints_4, constraints_5, constraints_6,
      mul_one, one_mul, sub_zero, zero_mul, mul_zero, zero_add, add_zero, sub_self, true_and,
        and_true]
    simp only [sub_zero, zero_mul, mul_zero, zero_add, add_zero, sub_self, true_and, and_true] at *
    casesm* _ ∧ _
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact digit_le _ | exact limb_le (digit_le _) | exact result_gate _ _
        | exact flag_limb _ _
      | decide
  obtain ⟨w, hw, hz, h0, h1⟩ := row
  obtain ⟨_, h, hi⟩ := divu_computes w hw
  rw [h0, h1, eb.2, ec.2, hz] at h
  rw [h0, h1, eb.2, ec.2] at hi
  refine ⟨w, hw, hz, h0 ▸ eb, h1 ▸ ec, ?_, hi⟩
  cases zero <;> exact h
end

section
open Chips.DivRem.DivRem_is_mod

set_option maxHeartbeats 2000000 in
/-- Every operand pair with a nonzero divisor has a satisfying MOD row. -/
theorem mod_exists (b c : Isa.W) (hc : c ≠ 0) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else b.srem c) := by
  have eb := encodes_digits b
  have ec := encodes_digits c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536), digit
        (b.toNat / 16777216)] ∧
      in_mem_read_1_val w = [digit c.toNat, digit (c.toNat / 256), digit (c.toNat / 65536), digit
        (c.toNat / 16777216)] := by
    obtain ⟨⟨k, equation⟩, small, neg, pos⟩ := signed_equation b c hc
    generalize b.sdiv c = q at *
    generalize b.srem c = r at *
    have eq := encodes_digits q
    have er := encodes_digits r
    obtain ⟨sq, rq, hsq, hrq, dq⟩ := sign_witness (q.toNat / 16777216)
    obtain ⟨sc, rc, hsc, hrc, dc⟩ := sign_witness (c.toNat / 16777216)
    obtain ⟨sb, rb, hsb, hrb, db⟩ := sign_witness (b.toNat / 16777216)
    obtain ⟨sr, rr, hsr, hrr, dr⟩ := sign_witness (r.toNat / 16777216)
    have nq := msb_value (digit_le q.toNat) (digit_le (q.toNat / 256))
      (digit_le (q.toNat / 65536)) (digit_le (q.toNat / 16777216)) hsq hrq dq
    rw [eq.2] at nq
    change sq.val = negative q at nq
    have nc := msb_value (digit_le c.toNat) (digit_le (c.toNat / 256))
      (digit_le (c.toNat / 65536)) (digit_le (c.toNat / 16777216)) hsc hrc dc
    rw [ec.2] at nc
    change sc.val = negative c at nc
    have nb := msb_value (digit_le b.toNat) (digit_le (b.toNat / 256))
      (digit_le (b.toNat / 65536)) (digit_le (b.toNat / 16777216)) hsb hrb db
    rw [eb.2] at nb
    change sb.val = negative b at nb
    have nr := msb_value (digit_le r.toNat) (digit_le (r.toNat / 256))
      (digit_le (r.toNat / 65536)) (digit_le (r.toNat / 16777216)) hsr hrr dr
    rw [er.2] at nr
    change sr.val = negative r at nr
    have gate {s : F} {x : Isa.W} (h : s * (s - 1) = 0) (v : s.val = negative x) :
        s = 0 ∨ s = 1 ∧ x.msb = true := by
      rcases bit h with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr ⟨rfl, ?_⟩
        by_contra c
        rw [negative, ite_eq_right c] at v
        exact absurd v (by decide)
    have plain {s : F} {x : Isa.W} (v : s.val = negative x) :
        (if s = 0 then x.toNat else magnitude x) = magnitude x := by
      split
      · rename_i h
        rw [h, negative] at v
        unfold magnitude
        split at v
        · exact absurd v (by decide)
        · rw [ite_eq_right (by assumption)]
      · rfl
    obtain ⟨vc0, vc1, vc2, vc3, hvc0, hvc1, hvc2, hvc3, absc⟩ := abs_witness c (s := sc) (gate hsc
      nc)
    obtain ⟨vr0, vr1, vr2, vr3, hvr0, hvr1, hvr2, hvr3, absr⟩ := abs_witness r (s := sr) (gate hsr
      nr)
    obtain ⟨f0, f1, f2, f3, i, e, t, x, y, cmp⟩ := compareWitness hvr0 hvr1 hvr2 hvr3 hvc0 hvc1
      hvc2 hvc3
    obtain ⟨m1, h1, m1l, m1s, h1b, h1e, h1m⟩ := maskWitness hvr3
    obtain ⟨m2, h2, m2l, m2s, h2b, h2e, h2m⟩ := maskWitness hvc3
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, bnd, prod⟩ :=
      product_witness (x := sq) (y := sc) (digit_le q.toNat) (digit_le (q.toNat / 256))
        (digit_le (q.toNat / 65536)) (digit_le (q.toNat / 16777216)) (digit_le c.toNat)
        (digit_le (c.toNat / 256)) (digit_le (c.toNat / 65536)) (digit_le (c.toNat / 16777216))
        (bit_val_le hsq) (bit_val_le hsc)
    obtain ⟨j0, u0, ju0, bu0, uu0, vu0⟩ := test_witness (digit b.toNat)
    obtain ⟨j1, u1, ju1, bu1, uu1, vu1⟩ := test_witness (digit (b.toNat / 256))
    obtain ⟨j2, u2, ju2, bu2, uu2, vu2⟩ := test_witness (digit (b.toNat / 65536))
    obtain ⟨j3, u3, ju3, bu3, uu3, vu3⟩ := test_witness (digit (b.toNat / 16777216) - 128)
    obtain ⟨l0, w0, lw0, bw0, ww0, vw0⟩ := test_witness (digit c.toNat - 255)
    obtain ⟨l1, w1, lw1, bw1, ww1, vw1⟩ := test_witness (digit (c.toNat / 256) - 255)
    obtain ⟨l2, w2, lw2, bw2, ww2, vw2⟩ := test_witness (digit (c.toNat / 65536) - 255)
    obtain ⟨l3, w3, lw3, bw3, ww3, vw3⟩ := test_witness (digit (c.toNat / 16777216) - 255)
    obtain ⟨i0, z0, iz0, bz0, zz0, vz0⟩ := test_witness (digit c.toNat)
    obtain ⟨i1, z1, iz1, bz1, zz1, vz1⟩ := test_witness (digit (c.toNat / 256))
    obtain ⟨i2, z2, iz2, bz2, zz2, vz2⟩ := test_witness (digit (c.toNat / 65536))
    obtain ⟨i3, z3, iz3, bz3, zz3, vz3⟩ := test_witness (digit (c.toNat / 16777216))
    have bitmul {a b : F} (ha : a * (a - 1) = 0) (hb : b * (b - 1) = 0) :
        a * b * (a * b - 1) = 0 := by
      rcases bit ha with rfl | rfl <;> rcases bit hb with rfl | rfl <;> decide
    have bu01 := bitmul bu0 bu1
    have bu23 := bitmul bu2 bu3
    have buu := bitmul bu01 bu23
    have bw01 := bitmul bw0 bw1
    have bw23 := bitmul bw2 bw3
    have bww := bitmul bw01 bw23
    have bz01 := bitmul bz0 bz1
    have bz23 := bitmul bz2 bz3
    have nonzero : z0 * z1 * (z2 * z3) = 0 := by
      have all := all_flags vz0 vz1 vz2 vz3 (sub_self _) (sub_self _) (sub_self _)
      rw [all]
      refine ite_eq_right fun h => hc ?_
      have := (word_const (digit_le c.toNat) (digit_le (c.toNat / 256)) (digit_le (c.toNat / 65536))
        (digit_le (c.toNat / 16777216)) zero_byte zero_byte zero_byte zero_byte).mpr
        (by simpa only [sub_zero] using h)
      rw [ec.2] at this
      exact this.trans rfl
    have nonzero' : 0 - z0 * z1 * (z2 * z3) = 0 := by rw [nonzero, sub_self]
    obtain ⟨o, ho, oe⟩ : ∃ o : F, o * (o - 1) = 0 ∧
        o - u0 * u1 * (u2 * u3) * (w0 * w1 * (w2 * w3)) = 0 := ⟨_, bitmul buu bww, sub_self _⟩
    have least := all_flags vu0 vu1 vu2 vu3 (sub_self _) (sub_self _) (sub_self _)
    have minus := all_flags vw0 vw1 vw2 vw3 (sub_self _) (sub_self _) (sub_self _)
    have lb := word_const (digit_le b.toNat) (digit_le (b.toNat / 256)) (digit_le (b.toNat / 65536))
      (digit_le (b.toNat / 16777216)) (x := 0) (y := 0) (z := 0) (t := 128) zero_byte zero_byte
      zero_byte (by decide)
    have lc := word_const (digit_le c.toNat) (digit_le (c.toNat / 256)) (digit_le (c.toNat / 65536))
      (digit_le (c.toNat / 16777216)) (x := 255) (y := 255) (z := 255) (t := 255) (by decide)
      (by decide) (by decide) (by decide)
    simp only [sub_zero] at lb
    rw [eb.2, show toWord [0, 0, 0, 128] = 2147483648#32 from by decide] at lb
    rw [ec.2, show toWord [255, 255, 255, 255] = 4294967295#32 from by decide] at lc
    simp only [← lb] at least
    simp only [← lc] at minus
    have over : ((1 - o) * sb).val =
        if b = 2147483648#32 ∧ c = 4294967295#32 then 0 else negative b := by
      rw [sub_eq_zero.mp oe, least, minus, ← nb]
      by_cases h : b = 2147483648#32 <;> by_cases g : c = 4294967295#32 <;> simp [h, g]
    rw [← over, ← nq, ← nc, ← nr] at equation
    have total := long_product (b0 := digit q.toNat) (b1 := digit (q.toNat / 256))
      (b2 := digit (q.toNat / 65536)) (b3 := digit (q.toNat / 16777216)) (c0 := digit c.toNat)
      (c1 := digit (c.toNat / 256)) (c2 := digit (c.toNat / 65536))
      (c3 := digit (c.toNat / 16777216)) (x := sq) (y := sc) (digit_le _) (digit_le _)
      (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _)
      (bit_val_le hsq) (bit_val_le hsc) bnd.1 bnd.2.1 bnd.2.2.1 bnd.2.2.2.1 bnd.2.2.2.2.1
      bnd.2.2.2.2.2.1 bnd.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 prod.1 prod.2.1
      prod.2.2.1 prod.2.2.2.1 prod.2.2.2.2.1 prod.2.2.2.2.2.1 prod.2.2.2.2.2.2.1
      prod.2.2.2.2.2.2.2
    have num_word (x : Isa.W) : num (digit x.toNat) (digit (x.toNat / 256)) (digit (x.toNat /
      65536))
        (digit (x.toNat / 16777216)) = x.toNat := by
      rw [← toNat_word (digit_le _) (digit_le _) (digit_le _) (digit_le _), (encodes_digits x).2]
    rw [num_word, num_word] at total
    rw [← total, ← num_word r, ← num_word b] at equation
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, abits, s0, s1, s2, s3, s4, s5, s6, s7⟩ :=
      chain_witness (n := sr) (u := (1 - o) * sb) bnd.1 bnd.2.1 bnd.2.2.1 bnd.2.2.2.1 bnd.2.2.2.2.1
        bnd.2.2.2.2.2.1 bnd.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.1 (digit_le _) (digit_le _)
        (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _)
        (bit_val_le hsr)
        (by rcases bit ho with h | h <;> rcases bit hsb with g | g <;> rw [h, g] <;> decide)
          equation
    have g4 := upper_gates ho hsb s4
    have g5 := upper_gates ho hsb s5
    have g6 := upper_gates ho hsb s6
    have g7 := upper_gates ho hsb s7
    have less : t = 1 := by
      obtain ⟨c1, c2, c3, c4, c5, c6, _, d3, _, d2, _, d1, _, d0, _, dx, dy, di, _, _, ht, lt⟩ :=
        cmp
      have order := compared hvr0 hvr1 hvr2 hvc0 hvc1 hvc2 c1 c2 c3 c4 c5 c6 d3 d2 d1 d0 dx dy di
        ht lt
      rw [order, absr.2.2.2.2.1, absc.2.2.2.2.1, plain nr, plain nc, ite_eq_left small]
    have sign1 : sr * (sb - 1) = 0 := by
      rcases bit hsr with h | h
      · rw [h, zero_mul]
      · have : sb = 1 := ZMod.val_injective KB (by rw [nb, neg (by rw [← nr, h]; rfl)]; rfl)
        rw [this, sub_self, mul_zero]
    have sign2 : (digit r.toNat + digit (r.toNat / 256) + digit (r.toNat / 65536) +
        digit (r.toNat / 16777216)) * ((1 - sr) * sb) = 0 := by
      rcases bit hsr with h | h
      · by_cases z : r = 0
        · rw [z]
          simp [digit]
        · have : sb = 0 := (ZMod.val_eq_zero _).mp (by rw [nb, pos z (by rw [← nr, h]; rfl)])
          rw [this, mul_zero, mul_zero]
      · rw [h, sub_self, zero_mul, mul_zero]
    refine ⟨
      { v0 := 0, v1 := 4, v2 := digit q.toNat, v3 := digit (q.toNat / 256),
        v4 := digit (q.toNat / 65536), v5 := digit (q.toNat / 16777216), v6 := digit r.toNat,
        v7 := digit (r.toNat / 256), v8 := digit (r.toNat / 65536),
        v9 := digit (r.toNat / 16777216), v10 := vr0, v11 := vr1, v12 := vr2, v13 := vr3,
        v14 := vc0, v15 := vc1, v16 := vc2, v17 := vc3, v18 := vc0, v19 := vc1, v20 := vc2,
        v21 := vc3, v22 := k0, v23 := k1, v24 := k2, v25 := k3, v26 := k4, v27 := k5, v28 := k6,
        v29 := k7, v30 := p0, v31 := p1, v32 := p2, v33 := p3, v34 := p4, v35 := p5, v36 := p6,
        v37 := p7, v38 := sq, v39 := sc, v40 := sq, v41 := sc, v42 := 0, v43 := 0, v44 := 0,
        v45 := 0, v46 := 0, v47 := 0, v48 := 0, v49 := 0, v50 := m1, v51 := m2, v52 := t,
        v53 := e, v54 := f0, v55 := f1, v56 := f2, v57 := f3, v58 := i, v59 := x, v60 := y,
        v61 := h1, v62 := h2, v63 := 1, v64 := 0, v65 := 0, v66 := 1, v67 := a0, v68 := a1,
        v69 := a2, v70 := a3, v71 := a4, v72 := a5, v73 := a6, v74 := a7, v75 := i0, v76 := z0,
        v77 := i1, v78 := z1, v79 := i2, v80 := z2, v81 := i3, v82 := z3, v83 := z0 * z1,
        v84 := z2 * z3, v85 := 0, v90 := 0, v91 := 0, v92 := 0, v93 := 1, v94 := 2, v95 := 3,
        v96 := flag zero, v97 := 0, v98 := 0, v99 := 0, v100 := 0,
        v101 := limb zero (digit r.toNat), v102 := limb zero (digit (r.toNat / 256)),
        v103 := limb zero (digit (r.toNat / 65536)),
        v104 := limb zero (digit (r.toNat / 16777216)), v105 := 0, v106 := digit b.toNat,
        v107 := digit (b.toNat / 256), v108 := digit (b.toNat / 65536),
        v109 := digit (b.toNat / 16777216), v110 := 0, v111 := digit c.toNat,
        v112 := digit (c.toNat / 256), v113 := digit (c.toNat / 65536),
        v114 := digit (c.toNat / 16777216), v115 := 0, v116 := o, v117 := j0, v118 := u0,
        v119 := j1, v120 := u1, v121 := j2, v122 := u2, v123 := j3, v124 := u3, v125 := u0 * u1,
        v126 := u2 * u3, v127 := u0 * u1 * (u2 * u3), v128 := l0, v129 := w0, v130 := l1,
        v131 := w1, v132 := l2, v133 := w2, v134 := l3, v135 := w3, v136 := w0 * w1,
        v137 := w2 * w3, v138 := w0 * w1 * (w2 * w3), v139 := sb, v140 := sr, v141 := sc,
        v142 := sb, v143 := sr, v144 := sc, v145 := 1, v589 := rq, v590 := rc, v591 := h1,
        v592 := h2, v593 := rb, v594 := rc, v595 := rr, v596 := 5, v597 := 8, v598 := 0 }, ?_, rfl,
          rfl, rfl⟩
    clear total equation num_word
    subst less
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      constraints_4, constraints_5,
      mul_one, one_mul, sub_zero, zero_mul, mul_zero, zero_add, add_zero, sub_self, true_and,
        and_true]
    simp only [sub_zero, mul_zero, sub_self, true_and] at *
    casesm* _ ∧ _
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact digit_le _ | exact limb_le (digit_le _) | exact result_gate _ _
        | exact flag_limb _ _ | exact mul_eq_zero_of_right _ fact! | exact scaled (digit_le _) fact!
      | decide
  obtain ⟨w, hw, hz, h0, h1⟩ := row
  obtain ⟨_, h⟩ := mod_computes w hw
  rw [h0, h1, eb.2, ec.2, hz] at h
  refine ⟨w, hw, hz, h0 ▸ eb, h1 ▸ ec, ?_⟩
  cases zero <;> exact h
end

section
open Chips.DivRem.DivRem_is_modu

set_option maxHeartbeats 2000000 in
/-- Every operand pair with a nonzero divisor has a satisfying MODU row. -/
theorem modu_exists (b c : Isa.W) (hc : c ≠ 0) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else b.umod c) := by
  have eb := encodes_digits b
  have ec := encodes_digits c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536), digit
        (b.toNat / 16777216)] ∧
      in_mem_read_1_val w = [digit c.toNat, digit (c.toNat / 256), digit (c.toNat / 65536), digit
        (c.toNat / 16777216)] := by
    have equation : (b.udiv c).toNat * c.toNat % 2 ^ 64 + (b.umod c).toNat = b.toNat := by
      rw [show b.udiv c = b / c from rfl, show b.umod c = b % c from rfl, BitVec.toNat_udiv,
        BitVec.toNat_umod, mul_comm, Nat.mod_eq_of_lt, Nat.div_add_mod]
      have := Nat.mul_div_le b.toNat c.toNat
      have := b.isLt
      omega
    have small : (b.umod c).toNat < c.toNat := by
      rw [show b.umod c = b % c from rfl, BitVec.toNat_umod]
      refine Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h))
    generalize b.udiv c = q at *
    generalize b.umod c = r at *
    have eq := encodes_digits q
    have er := encodes_digits r
    obtain ⟨sq, rq, hsq, hrq, dq⟩ := sign_witness (q.toNat / 16777216)
    obtain ⟨sc, rc, hsc, hrc, dc⟩ := sign_witness (c.toNat / 16777216)
    obtain ⟨sb, rb, hsb, hrb, db⟩ := sign_witness (b.toNat / 16777216)
    obtain ⟨sr, rr, hsr, hrr, dr⟩ := sign_witness (r.toNat / 16777216)
    obtain ⟨vc0, vc1, vc2, vc3, hvc0, hvc1, hvc2, hvc3, absc⟩ := abs_witness c (s := 0) (Or.inl rfl)
    obtain ⟨vr0, vr1, vr2, vr3, hvr0, hvr1, hvr2, hvr3, absr⟩ := abs_witness r (s := 0) (Or.inl rfl)
    obtain ⟨f0, f1, f2, f3, i, e, t, x, y, cmp⟩ := compareWitness hvr0 hvr1 hvr2 hvr3 hvc0 hvc1
      hvc2 hvc3
    obtain ⟨m1, h1, m1l, m1s, h1b, h1e, h1m⟩ := maskWitness hvr3
    obtain ⟨m2, h2, m2l, m2s, h2b, h2e, h2m⟩ := maskWitness hvc3
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, bnd, prod⟩ :=
      product_witness (x := 0) (y := 0) (digit_le q.toNat) (digit_le (q.toNat / 256))
        (digit_le (q.toNat / 65536)) (digit_le (q.toNat / 16777216)) (digit_le c.toNat)
        (digit_le (c.toNat / 256)) (digit_le (c.toNat / 65536)) (digit_le (c.toNat / 16777216))
        zero_bit zero_bit
    obtain ⟨j0, u0, ju0, bu0, uu0, vu0⟩ := test_witness (digit b.toNat)
    obtain ⟨j1, u1, ju1, bu1, uu1, vu1⟩ := test_witness (digit (b.toNat / 256))
    obtain ⟨j2, u2, ju2, bu2, uu2, vu2⟩ := test_witness (digit (b.toNat / 65536))
    obtain ⟨j3, u3, ju3, bu3, uu3, vu3⟩ := test_witness (digit (b.toNat / 16777216) - 128)
    obtain ⟨l0, w0, lw0, bw0, ww0, vw0⟩ := test_witness (digit c.toNat - 255)
    obtain ⟨l1, w1, lw1, bw1, ww1, vw1⟩ := test_witness (digit (c.toNat / 256) - 255)
    obtain ⟨l2, w2, lw2, bw2, ww2, vw2⟩ := test_witness (digit (c.toNat / 65536) - 255)
    obtain ⟨l3, w3, lw3, bw3, ww3, vw3⟩ := test_witness (digit (c.toNat / 16777216) - 255)
    obtain ⟨i0, z0, iz0, bz0, zz0, vz0⟩ := test_witness (digit c.toNat)
    obtain ⟨i1, z1, iz1, bz1, zz1, vz1⟩ := test_witness (digit (c.toNat / 256))
    obtain ⟨i2, z2, iz2, bz2, zz2, vz2⟩ := test_witness (digit (c.toNat / 65536))
    obtain ⟨i3, z3, iz3, bz3, zz3, vz3⟩ := test_witness (digit (c.toNat / 16777216))
    have bitmul {a b : F} (ha : a * (a - 1) = 0) (hb : b * (b - 1) = 0) :
        a * b * (a * b - 1) = 0 := by
      rcases bit ha with rfl | rfl <;> rcases bit hb with rfl | rfl <;> decide
    have bu01 := bitmul bu0 bu1
    have bu23 := bitmul bu2 bu3
    have buu := bitmul bu01 bu23
    have bw01 := bitmul bw0 bw1
    have bw23 := bitmul bw2 bw3
    have bww := bitmul bw01 bw23
    have bz01 := bitmul bz0 bz1
    have bz23 := bitmul bz2 bz3
    have nonzero : z0 * z1 * (z2 * z3) = 0 := by
      have all := all_flags vz0 vz1 vz2 vz3 (sub_self _) (sub_self _) (sub_self _)
      rw [all]
      refine ite_eq_right fun h => hc ?_
      have := (word_const (digit_le c.toNat) (digit_le (c.toNat / 256)) (digit_le (c.toNat / 65536))
        (digit_le (c.toNat / 16777216)) zero_byte zero_byte zero_byte zero_byte).mpr
        (by simpa only [sub_zero] using h)
      rw [ec.2] at this
      exact this.trans rfl
    have nonzero' : 0 - z0 * z1 * (z2 * z3) = 0 := by rw [nonzero, sub_self]
    have total := long_product (b0 := digit q.toNat) (b1 := digit (q.toNat / 256))
      (b2 := digit (q.toNat / 65536)) (b3 := digit (q.toNat / 16777216)) (c0 := digit c.toNat)
      (c1 := digit (c.toNat / 256)) (c2 := digit (c.toNat / 65536))
      (c3 := digit (c.toNat / 16777216)) (x := 0) (y := 0) (digit_le _) (digit_le _)
      (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _)
      zero_bit zero_bit bnd.1 bnd.2.1 bnd.2.2.1 bnd.2.2.2.1 bnd.2.2.2.2.1
      bnd.2.2.2.2.2.1 bnd.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 prod.1 prod.2.1
      prod.2.2.1 prod.2.2.2.1 prod.2.2.2.2.1 prod.2.2.2.2.2.1 prod.2.2.2.2.2.2.1
      prod.2.2.2.2.2.2.2
    have num_word (x : Isa.W) : num (digit x.toNat) (digit (x.toNat / 256)) (digit (x.toNat /
      65536))
        (digit (x.toNat / 16777216)) = x.toNat := by
      rw [← toNat_word (digit_le _) (digit_le _) (digit_le _) (digit_le _), (encodes_digits x).2]
    rw [num_word, num_word] at total
    rw [ZMod.val_zero, mul_zero, mul_zero, add_zero, add_zero] at total
    replace equation : num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 +
        (r.toNat + 2 ^ 32 * (4294967295 * (0 : F).val)) =
        b.toNat + 2 ^ 32 * (4294967295 * (0 : F).val) + 2 ^ 64 * 0 := by
      rw [total, ZMod.val_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero]
      exact equation
    rw [← num_word r, ← num_word b] at equation
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, abits, s0, s1, s2, s3, s4, s5, s6, s7⟩ :=
      chain_witness (n := 0) (u := 0) bnd.1 bnd.2.1 bnd.2.2.1 bnd.2.2.2.1 bnd.2.2.2.2.1
        bnd.2.2.2.2.2.1 bnd.2.2.2.2.2.2.1 bnd.2.2.2.2.2.2.2.1 (digit_le _) (digit_le _)
        (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _)
        zero_bit
        zero_bit equation
    have less : t = 1 := by
      obtain ⟨c1, c2, c3, c4, c5, c6, _, d3, _, d2, _, d1, _, d0, _, dx, dy, di, _, _, ht, lt⟩ :=
        cmp
      have order := compared hvr0 hvr1 hvr2 hvc0 hvc1 hvc2 c1 c2 c3 c4 c5 c6 d3 d2 d1 d0 dx dy di
        ht lt
      rw [order, absr.2.2.2.2.1, absc.2.2.2.2.1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left
        small]
    refine ⟨
      { v0 := 0, v1 := 4, v2 := digit q.toNat, v3 := digit (q.toNat / 256),
        v4 := digit (q.toNat / 65536), v5 := digit (q.toNat / 16777216), v6 := digit r.toNat,
        v7 := digit (r.toNat / 256), v8 := digit (r.toNat / 65536),
        v9 := digit (r.toNat / 16777216), v10 := vr0, v11 := vr1, v12 := vr2, v13 := vr3,
        v14 := vc0, v15 := vc1, v16 := vc2, v17 := vc3, v18 := vc0, v19 := vc1, v20 := vc2,
        v21 := vc3, v22 := k0, v23 := k1, v24 := k2, v25 := k3, v26 := k4, v27 := k5, v28 := k6,
        v29 := k7, v30 := p0, v31 := p1, v32 := p2, v33 := p3, v34 := p4, v35 := p5, v36 := p6,
        v37 := p7, v38 := sq, v39 := sc, v40 := 0, v41 := 0, v42 := 0, v43 := 0, v44 := 0,
        v45 := 0, v46 := 0, v47 := 0, v48 := 0, v49 := 0, v50 := m1, v51 := m2, v52 := t,
        v53 := e, v54 := f0, v55 := f1, v56 := f2, v57 := f3, v58 := i, v59 := x, v60 := y,
        v61 := h1, v62 := h2, v63 := 1, v64 := 0, v65 := 0, v66 := 1, v67 := a0, v68 := a1,
        v69 := a2, v70 := a3, v71 := a4, v72 := a5, v73 := a6, v74 := a7, v75 := i0, v76 := z0,
        v77 := i1, v78 := z1, v79 := i2, v80 := z2, v81 := i3, v82 := z3, v83 := z0 * z1,
        v84 := z2 * z3, v85 := 0, v90 := 0, v91 := 0, v92 := 0, v93 := 1, v94 := 2, v95 := 3,
        v96 := flag zero, v97 := 0, v98 := 0, v99 := 0, v100 := 0,
        v101 := limb zero (digit r.toNat), v102 := limb zero (digit (r.toNat / 256)),
        v103 := limb zero (digit (r.toNat / 65536)),
        v104 := limb zero (digit (r.toNat / 16777216)), v105 := 0, v106 := digit b.toNat,
        v107 := digit (b.toNat / 256), v108 := digit (b.toNat / 65536),
        v109 := digit (b.toNat / 16777216), v110 := 0, v111 := digit c.toNat,
        v112 := digit (c.toNat / 256), v113 := digit (c.toNat / 65536),
        v114 := digit (c.toNat / 16777216), v115 := 0, v116 := 0, v117 := j0, v118 := u0,
        v119 := j1, v120 := u1, v121 := j2, v122 := u2, v123 := j3, v124 := u3, v125 := u0 * u1,
        v126 := u2 * u3, v127 := u0 * u1 * (u2 * u3), v128 := l0, v129 := w0, v130 := l1,
        v131 := w1, v132 := l2, v133 := w2, v134 := l3, v135 := w3, v136 := w0 * w1,
        v137 := w2 * w3, v138 := w0 * w1 * (w2 * w3), v139 := sb, v140 := sr, v141 := sc,
        v142 := 0, v143 := 0, v144 := 0, v145 := 1, v599 := rq, v600 := rc, v601 := h1,
        v602 := h2, v603 := rb, v604 := rc, v605 := rr, v606 := 5, v607 := 8, v608 := 0 }, ?_, rfl,
          rfl, rfl⟩
    clear total equation num_word
    subst less
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      constraints_4, constraints_5,
      mul_one, one_mul, sub_zero, zero_mul, mul_zero, zero_add, add_zero, sub_self, true_and,
        and_true]
    simp only [sub_zero, zero_mul, mul_zero, zero_add, add_zero, sub_self, true_and, and_true] at *
    casesm* _ ∧ _
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact digit_le _ | exact limb_le (digit_le _) | exact result_gate _ _
        | exact flag_limb _ _
      | decide
  obtain ⟨w, hw, hz, h0, h1⟩ := row
  obtain ⟨_, h⟩ := modu_computes w hw
  rw [h0, h1, eb.2, ec.2, hz] at h
  refine ⟨w, hw, hz, h0 ▸ eb, h1 ▸ ec, ?_⟩
  cases zero <;> exact h
end

end ZirenDet.Bridge.Integer
