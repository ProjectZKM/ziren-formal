import Projects.Ziren.ZkmCoreMachine.Integer.Lift
import Projects.Ziren.ZkmCoreMachine.Lookup.Bytes
import Mathlib.Tactic.IntervalCases

/-! The byte and bit stages of a right shift over an eight-byte extension. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu
open Ziren.Lookup (InTable Message)
open private byte8 from Projects.Ziren.ZkmCoreMachine.Alu.ShiftLeft

/-- Table membership of the message `(ShrCarry, a, r, b, c)`. -/
theorem shr_table (a r b c : F) :
    InTable ⟨5, a.val, r.val, b.val, c.val⟩ ↔ b.val ≤ 255 ∧ c.val ≤ 255 ∧
      a.val = b.val / 2 ^ (c.val % 8) ∧ r.val = b.val % 2 ^ (c.val % 8) := by
  constructor
  · rintro (⟨x, y, op, h⟩ | ⟨v, width, _, _, h⟩)
    · have s := Ziren.Lookup.shr_carry x y
      cases op <;> simp only [Ziren.Lookup.byte, Message.mk.injEq] at h s <;> try omega
      obtain ⟨_, ha, hr, hb, hc⟩ := h
      have := x.isLt
      have := y.isLt
      rw [hb, hc, ha, hr]
      exact ⟨by omega, by omega, s.1, s.2⟩
    · simp [Ziren.Lookup.rangeRow] at h
  · rintro ⟨hb, hc, ha, hr⟩
    refine Or.inl ⟨.ofNat 8 b.val, .ofNat 8 c.val, .ShrCarry, ?_⟩
    have s := Ziren.Lookup.shr_carry (.ofNat 8 b.val) (.ofNat 8 c.val)
    have xb : (BitVec.ofNat 8 b.val).toNat = b.val := by simp; omega
    have xc : (BitVec.ofNat 8 c.val).toNat = c.val := by simp; omega
    rw [xb, xc] at s
    simp only [Ziren.Lookup.byte, Message.mk.injEq, xb, xc, true_and, and_true] at s ⊢
    exact ⟨ha.trans s.1.symm, hr.trans s.2.symm⟩

/-- A flag that marks one position. -/
def hot (k i : ℕ) : F := if k = i then 1 else 0

theorem hot_bit (k i : ℕ) : hot k i * (hot k i - 1) = 0 := by
  unfold hot
  split <;> decide

private theorem as_nat {f : F} (h : f * (f - 1) = 0) : ∃ n : ℕ, n ≤ 1 ∧ f = (n : F) :=
  ⟨f.val, bit_val_le h, (ZMod.natCast_zmod_val f).symm⟩

/-- Four bits with sum one mark one position. -/
theorem one_hot4 {f0 f1 f2 f3 : F} (h0 : f0 * (f0 - 1) = 0) (h1 : f1 * (f1 - 1) = 0)
    (h2 : f2 * (f2 - 1) = 0) (h3 : f3 * (f3 - 1) = 0) (one : f0 + f1 + f2 + f3 - 1 = 0) :
    ∃ k ≤ 3, f0 = hot k 0 ∧ f1 = hot k 1 ∧ f2 = hot k 2 ∧ f3 = hot k 3 := by
  obtain ⟨n0, l0, rfl⟩ := as_nat h0
  obtain ⟨n1, l1, rfl⟩ := as_nat h1
  obtain ⟨n2, l2, rfl⟩ := as_nat h2
  obtain ⟨n3, l3, rfl⟩ := as_nat h3
  have s : ((n0 + n1 + n2 + n3 : ℤ)) = 1 := by
    refine exact ?_ (by omega) (by omega)
    push_cast
    linear_combination one
  have c : (n0 = 1 ∧ n1 = 0 ∧ n2 = 0 ∧ n3 = 0) ∨ (n0 = 0 ∧ n1 = 1 ∧ n2 = 0 ∧ n3 = 0) ∨
      (n0 = 0 ∧ n1 = 0 ∧ n2 = 1 ∧ n3 = 0) ∨ (n0 = 0 ∧ n1 = 0 ∧ n2 = 0 ∧ n3 = 1) := by omega
  clear h0 h1 h2 h3 one s l0 l1 l2 l3
  rcases c with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨0, by simp [hot]⟩
  · exact ⟨1, by simp [hot]⟩
  · exact ⟨2, by simp [hot]⟩
  · exact ⟨3, by simp [hot]⟩

/-- Eight bits with sum one mark one position. -/
theorem one_hot8 {f0 f1 f2 f3 f4 f5 f6 f7 : F} (h0 : f0 * (f0 - 1) = 0) (h1 : f1 * (f1 - 1) = 0)
    (h2 : f2 * (f2 - 1) = 0) (h3 : f3 * (f3 - 1) = 0) (h4 : f4 * (f4 - 1) = 0)
    (h5 : f5 * (f5 - 1) = 0) (h6 : f6 * (f6 - 1) = 0) (h7 : f7 * (f7 - 1) = 0)
    (one : f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 - 1 = 0) :
    ∃ k ≤ 7, f0 = hot k 0 ∧ f1 = hot k 1 ∧ f2 = hot k 2 ∧ f3 = hot k 3 ∧
      f4 = hot k 4 ∧ f5 = hot k 5 ∧ f6 = hot k 6 ∧ f7 = hot k 7 := by
  obtain ⟨n0, l0, rfl⟩ := as_nat h0
  obtain ⟨n1, l1, rfl⟩ := as_nat h1
  obtain ⟨n2, l2, rfl⟩ := as_nat h2
  obtain ⟨n3, l3, rfl⟩ := as_nat h3
  obtain ⟨n4, l4, rfl⟩ := as_nat h4
  obtain ⟨n5, l5, rfl⟩ := as_nat h5
  obtain ⟨n6, l6, rfl⟩ := as_nat h6
  obtain ⟨n7, l7, rfl⟩ := as_nat h7
  have s : ((n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 : ℤ)) = 1 := by
    refine exact ?_ (by omega) (by omega)
    push_cast
    linear_combination one
  clear h0 h1 h2 h3 h4 h5 h6 h7 one
  rcases (by omega : n0 = 1 ∨ n0 = 0) with rfl | rfl
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 ∧ n5 = 0 ∧ n6 =
    0 ∧ n7 = 0 := by omega
    exact ⟨0, by simp [hot]⟩
  rcases (by omega : n1 = 1 ∨ n1 = 0) with rfl | rfl
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : n2 = 0 ∧ n3 = 0 ∧ n4 = 0 ∧ n5 = 0 ∧ n6 = 0 ∧ n7 = 0 :=
    by omega
    exact ⟨1, by simp [hot]⟩
  rcases (by omega : n2 = 1 ∨ n2 = 0) with rfl | rfl
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : n3 = 0 ∧ n4 = 0 ∧ n5 = 0 ∧ n6 = 0 ∧ n7 = 0 := by omega
    exact ⟨2, by simp [hot]⟩
  rcases (by omega : n3 = 1 ∨ n3 = 0) with rfl | rfl
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : n4 = 0 ∧ n5 = 0 ∧ n6 = 0 ∧ n7 = 0 := by omega
    exact ⟨3, by simp [hot]⟩
  rcases (by omega : n4 = 1 ∨ n4 = 0) with rfl | rfl
  · obtain ⟨rfl, rfl, rfl⟩ : n5 = 0 ∧ n6 = 0 ∧ n7 = 0 := by omega
    exact ⟨4, by simp [hot]⟩
  rcases (by omega : n5 = 1 ∨ n5 = 0) with rfl | rfl
  · obtain ⟨rfl, rfl⟩ : n6 = 0 ∧ n7 = 0 := by omega
    exact ⟨5, by simp [hot]⟩
  rcases (by omega : n6 = 1 ∨ n6 = 0) with rfl | rfl
  · obtain rfl : n7 = 0 := by omega
    exact ⟨6, by simp [hot]⟩
  obtain rfl : n7 = 1 := by omega
  exact ⟨7, by simp [hot]⟩

/-- The low bits of the amount select the marked position. -/
private theorem amount {a b c : F} {k : ℕ} (ha : a * (a - 1) = 0) (hb : b * (b - 1) = 0)
    (hc : c * (c - 1) = 0) (hk : k ≤ 7) (e : a + b * 2 + c * 4 = (k : F)) :
    a.val + 2 * b.val + 4 * c.val = k := by
  have := bit_val_le ha
  have := bit_val_le hb
  have := bit_val_le hc
  have : (a.val + 2 * b.val + 4 * c.val : ℤ) = k := by
    refine exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e
  omega

/-- One result byte of the bit stage. -/
private theorem join {r s c y z : F} {k : ℕ} (hk : k ≤ 7) (hr : r.val ≤ 255)
    (hy : y.val ≤ 255) (hs : s.val = y.val / 2 ^ k) (hc : c.val = z.val % 2 ^ k)
    (e : s + c * ((2 ^ (8 - k) : ℕ) : F) - r = 0) :
    r.val = y.val / 2 ^ k + z.val % 2 ^ k * 2 ^ (8 - k) := by
  have pow : 2 ^ k * 2 ^ (8 - k) = 256 := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]; rfl
  have lt : z.val % 2 ^ k * 2 ^ (8 - k) ≤ 256 := by
    rw [← pow]
    exact Nat.mul_le_mul_right _ (Nat.mod_lt _ (Nat.two_pow_pos k)).le
  have le : y.val / 2 ^ k ≤ 255 := (Nat.div_le_self _ _).trans hy
  have : (r.val : ℤ) = (y.val / 2 ^ k + z.val % 2 ^ k * 2 ^ (8 - k) : ℕ) := by
    refine exact ?_ (by omega) (by omega)
    rw [← hs, ← hc]
    push_cast [ZMod.natCast_zmod_val] at e ⊢
    linear_combination -e
  exact_mod_cast this

/-- The bit stage divides the five low bytes by a power of two. -/
private theorem bit_stage {y0 y1 y2 y3 y4 r0 r1 r2 r3 k : ℕ} (hk : k ≤ 7)
    (h0 : y0 ≤ 255) (h1 : y1 ≤ 255) (h2 : y2 ≤ 255) (h3 : y3 ≤ 255)
    (e0 : r0 = y0 / 2 ^ k + y1 % 2 ^ k * 2 ^ (8 - k))
    (e1 : r1 = y1 / 2 ^ k + y2 % 2 ^ k * 2 ^ (8 - k))
    (e2 : r2 = y2 / 2 ^ k + y3 % 2 ^ k * 2 ^ (8 - k))
    (e3 : r3 = y3 / 2 ^ k + y4 % 2 ^ k * 2 ^ (8 - k)) :
    r0 + 256 * (r1 + 256 * (r2 + 256 * r3)) =
      (y0 + 256 * (y1 + 256 * (y2 + 256 * (y3 + 256 * y4)))) / 2 ^ k % 2 ^ 32 := by
  interval_cases k <;> simp only [Nat.reducePow, Nat.reduceSub] at * <;> omega

/-- The four low result limbs of the two shift stages. The extension bytes above the
operand are `e4` to `e7`. -/
theorem shift_right {q0 q1 q2 q3 q4 f0 f1 f2 f3 f4 f5 f6 f7 g0 g1 g2 g3 e0 e1 e2 e3 e4 e5 e6 e7
    y0 y1 y2 y3 y4 r0 r1 r2 r3 s0 s1 s2 s3 c1 c2 c3 c4 c0 s4 : F}
    (hq0 : q0 * (q0 - 1) = 0) (hq1 : q1 * (q1 - 1) = 0) (hq2 : q2 * (q2 - 1) = 0)
    (hq3 : q3 * (q3 - 1) = 0) (hq4 : q4 * (q4 - 1) = 0)
    (hf0 : f0 * (f0 - 1) = 0) (hf1 : f1 * (f1 - 1) = 0) (hf2 : f2 * (f2 - 1) = 0)
    (hf3 : f3 * (f3 - 1) = 0) (hf4 : f4 * (f4 - 1) = 0) (hf5 : f5 * (f5 - 1) = 0)
    (hf6 : f6 * (f6 - 1) = 0) (hf7 : f7 * (f7 - 1) = 0)
    (fone : f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 - 1 = 0)
    (m0 : f0 * (q0 + q1 * 2 + q2 * 4) = 0) (m1 : f1 * (q0 + q1 * 2 + q2 * 4 - 1) = 0)
    (m2 : f2 * (q0 + q1 * 2 + q2 * 4 - 2) = 0) (m3 : f3 * (q0 + q1 * 2 + q2 * 4 - 3) = 0)
    (m4 : f4 * (q0 + q1 * 2 + q2 * 4 - 4) = 0) (m5 : f5 * (q0 + q1 * 2 + q2 * 4 - 5) = 0)
    (m6 : f6 * (q0 + q1 * 2 + q2 * 4 - 6) = 0) (m7 : f7 * (q0 + q1 * 2 + q2 * 4 - 7) = 0)
    (hg0 : g0 * (g0 - 1) = 0) (hg1 : g1 * (g1 - 1) = 0) (hg2 : g2 * (g2 - 1) = 0)
    (hg3 : g3 * (g3 - 1) = 0) (gone : g0 + g1 + g2 + g3 - 1 = 0)
    (n0 : g0 * (q3 + q4 * 2) = 0) (n1 : g1 * (q3 + q4 * 2 - 1) = 0)
    (n2 : g2 * (q3 + q4 * 2 - 2) = 0) (n3 : g3 * (q3 + q4 * 2 - 3) = 0)
    (b00 : g0 * (y0 - e0) = 0) (b01 : g0 * (y1 - e1) = 0) (b02 : g0 * (y2 - e2) = 0)
    (b03 : g0 * (y3 - e3) = 0) (b04 : g0 * (y4 - e4) = 0)
    (b10 : g1 * (y0 - e1) = 0) (b11 : g1 * (y1 - e2) = 0) (b12 : g1 * (y2 - e3) = 0)
    (b13 : g1 * (y3 - e4) = 0) (b14 : g1 * (y4 - e5) = 0)
    (b20 : g2 * (y0 - e2) = 0) (b21 : g2 * (y1 - e3) = 0) (b22 : g2 * (y2 - e4) = 0)
    (b23 : g2 * (y3 - e5) = 0) (b24 : g2 * (y4 - e6) = 0)
    (b30 : g3 * (y0 - e3) = 0) (b31 : g3 * (y1 - e4) = 0) (b32 : g3 * (y2 - e5) = 0)
    (b33 : g3 * (y3 - e6) = 0) (b34 : g3 * (y4 - e7) = 0)
    (he0 : e0.val ≤ 255) (he1 : e1.val ≤ 255) (he2 : e2.val ≤ 255) (he3 : e3.val ≤ 255)
    (he4 : e4.val ≤ 255) (he5 : e5.val ≤ 255) (he6 : e6.val ≤ 255) (he7 : e7.val ≤ 255)
    (hr0 : r0.val ≤ 255) (hr1 : r1.val ≤ 255) (hr2 : r2.val ≤ 255) (hr3 : r3.val ≤ 255)
    (t0 : InTable ⟨5, s0.val, c0.val, y0.val, (q0 + q1 * 2 + q2 * 4).val⟩)
    (t1 : InTable ⟨5, s1.val, c1.val, y1.val, (q0 + q1 * 2 + q2 * 4).val⟩)
    (t2 : InTable ⟨5, s2.val, c2.val, y2.val, (q0 + q1 * 2 + q2 * 4).val⟩)
    (t3 : InTable ⟨5, s3.val, c3.val, y3.val, (q0 + q1 * 2 + q2 * 4).val⟩)
    (t4 : InTable ⟨5, s4.val, c4.val, y4.val, (q0 + q1 * 2 + q2 * 4).val⟩)
    (v0 : s0 + c1 * (f0 * 256 + f1 * 128 + f2 * 64 + f3 * 32 + f4 * 16 + f5 * 8 + f6 * 4 +
      f7 * 2) - r0 = 0)
    (v1 : s1 + c2 * (f0 * 256 + f1 * 128 + f2 * 64 + f3 * 32 + f4 * 16 + f5 * 8 + f6 * 4 +
      f7 * 2) - r1 = 0)
    (v2 : s2 + c3 * (f0 * 256 + f1 * 128 + f2 * 64 + f3 * 32 + f4 * 16 + f5 * 8 + f6 * 4 +
      f7 * 2) - r2 = 0)
    (v3 : s3 + c4 * (f0 * 256 + f1 * 128 + f2 * 64 + f3 * 32 + f4 * 16 + f5 * 8 + f6 * 4 +
      f7 * 2) - r3 = 0) :
    num r0 r1 r2 r3 = (num e0 e1 e2 e3 + 2 ^ 32 * num e4 e5 e6 e7) /
      2 ^ (q0.val + 2 * q1.val + 4 * q2.val + 8 * (q3.val + 2 * q4.val)) % 2 ^ 32 := by
  obtain ⟨k, hk, k0, k1, k2, k3, k4, k5, k6, k7⟩ :=
    one_hot8 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 fone
  obtain ⟨j, hj, j0, j1, j2, j3⟩ := one_hot4 hg0 hg1 hg2 hg3 gone
  have low : q0 + q1 * 2 + q2 * 4 = (k : F) := by
    clear v0 v1 v2 v3 t0 t1 t2 t3 t4 fone
    subst k0 k1 k2 k3 k4 k5 k6 k7
    interval_cases k <;> simp [hot, sub_eq_zero] at m0 m1 m2 m3 m4 m5 m6 m7 ⊢ <;> assumption
  have mult : f0 * 256 + f1 * 128 + f2 * 64 + f3 * 32 + f4 * 16 + f5 * 8 + f6 * 4 + f7 * 2 =
      ((2 ^ (8 - k) : ℕ) : F) := by
    subst k0 k1 k2 k3 k4 k5 k6 k7
    clear * - hk
    interval_cases k <;> simp [hot]
  have high : q3 + q4 * 2 + 0 * 4 = (j : F) := by
    subst j0 j1 j2 j3
    clear * - n0 n1 n2 n3 hj
    interval_cases j <;> simp [hot, sub_eq_zero] at n0 n1 n2 n3 ⊢ <;> assumption
  have klow := amount hq0 hq1 hq2 hk low
  have jhigh := amount hq3 hq4 (c := 0) (by decide) (hj.trans (by decide)) high
  rw [ZMod.val_zero, mul_zero, add_zero] at jhigh
  have kv : ((k : ℕ) : F).val = k := val_nat (by omega)
  rw [low, shr_table, kv, Nat.mod_eq_of_lt (by omega)] at t0 t1 t2 t3 t4
  rw [mult] at v0 v1 v2 v3
  have u0 := join hk hr0 t0.1 t0.2.2.1 t1.2.2.2 v0
  have u1 := join hk hr1 t1.1 t1.2.2.1 t2.2.2.2 v1
  have u2 := join hk hr2 t2.1 t2.2.2.1 t3.2.2.2 v2
  have u3 := join hk hr3 t3.1 t3.2.2.1 t4.2.2.2 v3
  rw [klow, jhigh, pow_add, mul_comm (2 ^ k), ← Nat.div_div_eq_div_mul]
  have stage := bit_stage hk t0.1 t1.1 t2.1 t3.1 u0 u1 u2 u3
  refine stage.trans ?_
  have cut {m n : ℕ} (h : m % 2 ^ 40 = n % 2 ^ 40) :
      m / 2 ^ k % 2 ^ 32 = n / 2 ^ k % 2 ^ 32 := by
    clear * - h hk
    interval_cases k <;> simp only [Nat.reducePow] at * <;> omega
  apply cut
  subst j0 j1 j2 j3
  clear * - hj he0 he1 he2 he3 he4 he5 he6 he7 b00 b01 b02 b03 b04 b10 b11 b12 b13 b14 b20 b21 b22
    b23 b24 b30 b31 b32 b33 b34
  unfold num
  interval_cases j <;> simp only [hot, Nat.reduceEqDiff, ite_true, ite_false, zero_mul, one_mul,
    sub_eq_zero, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one,
    zero_ne_one, one_ne_zero] at * <;>
    subst_vars <;> norm_num only <;> omega

/-- The logical shift as an integer quotient. -/
theorem srl_value (b : Isa.W) (n : ℕ) :
    (b.toNat + 2 ^ 32 * 0) / 2 ^ n % 2 ^ 32 = (b >>> n).toNat := by
  rw [mul_zero, add_zero, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  exact (Nat.div_le_self _ _).trans_lt b.isLt

/-- The arithmetic shift as a quotient of the operand below 32 sign bits. -/
theorem sra_value (b : Isa.W) (n : ℕ) (hn : n < 32) :
    (b.toNat + 2 ^ 32 * (if b.msb then 2 ^ 32 - 1 else 0)) / 2 ^ n % 2 ^ 32 =
      (b.sshiftRight n).toNat := by
  cases h : b.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false h]
    exact srl_value b n
  · rw [BitVec.sshiftRight_eq_of_msb_true h, BitVec.toNat_not, BitVec.toNat_ushiftRight,
      BitVec.toNat_not, Nat.shiftRight_eq_div_pow]
    have := b.isLt
    simp only [ite_true]
    interval_cases n <;> simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at * <;> omega

/-- The rotation as a quotient of the doubled operand. -/
theorem ror_value (b : Isa.W) (n : ℕ) (hn : n < 32) :
    (b.toNat + 2 ^ 32 * b.toNat) / 2 ^ n % 2 ^ 32 = (b.rotateRight n).toNat := by
  have := b.isLt
  have cut : b.toNat <<< (32 - n) % 2 ^ 32 = (b.toNat % 2 ^ n) <<< (32 - n) := by
    simp only [Nat.shiftLeft_eq]
    interval_cases n <;> simp only [Nat.reducePow, Nat.reduceSub] at * <;> omega
  have small : b.toNat >>> n < 2 ^ (32 - n) := by
    simp only [Nat.shiftRight_eq_div_pow]
    interval_cases n <;> simp only [Nat.reducePow, Nat.reduceSub] at * <;> omega
  rw [BitVec.toNat_rotateRight, Nat.mod_eq_of_lt hn, cut, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt small]
  have high : (b.toNat + 2 ^ 32 * b.toNat) / 2 ^ n =
      b.toNat / 2 ^ n + 2 ^ (32 - n) * b.toNat := by
    rw [show 2 ^ 32 * b.toNat = 2 ^ n * (2 ^ (32 - n) * b.toNat) by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn.le]]
    exact Nat.add_mul_div_left _ _ (Nat.two_pow_pos n)
  rw [high]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  interval_cases n <;> simp only [Nat.reducePow, Nat.reduceSub] at * <;> omega

/-- The low five bits of a word are those of its first limb. -/
theorem low_amount {q0 q1 q2 q3 q4 q5 q6 q7 s r1 r2 r3 : F} (h0 : q0 * (q0 - 1) = 0)
    (h1 : q1 * (q1 - 1) = 0) (h2 : q2 * (q2 - 1) = 0) (h3 : q3 * (q3 - 1) = 0)
    (h4 : q4 * (q4 - 1) = 0) (h5 : q5 * (q5 - 1) = 0) (h6 : q6 * (q6 - 1) = 0)
    (h7 : q7 * (q7 - 1) = 0)
    (eq : q0 + q1 * 2 + q2 * 4 + q3 * 8 + q4 * 16 + q5 * 32 + q6 * 64 + q7 * 128 - s = 0) :
    ((toWord [s, r1, r2, r3]).extractLsb' 0 5).toNat =
      q0.val + 2 * q1.val + 4 * q2.val + 8 * (q3.val + 2 * q4.val) := by
  rw [← byte8 h0 h1 h2 h3 h4 h5 h6 h7 eq]
  simp only [toWord, List.foldr_cons, List.foldr_nil, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_zero]
  omega

/-- The bytes of the operand extended by zeros, by its sign or by itself. -/
theorem extension {e0 e1 e2 e3 : F} (h0 : e0.val ≤ 255) (h1 : e1.val ≤ 255) (h2 : e2.val ≤ 255)
    (h3 : e3.val ≤ 255) {r0 r1 r2 r3 : F} (hr0 : r0.val ≤ 255) (hr1 : r1.val ≤ 255)
    (hr2 : r2.val ≤ 255) (hr3 : r3.val ≤ 255) {n : ℕ} {x : Isa.W} {e : ℕ}
    (value : num r0 r1 r2 r3 = (num e0 e1 e2 e3 + 2 ^ 32 * e) / 2 ^ n % 2 ^ 32)
    (word : ((toWord [e0,e1,e2,e3]).toNat + 2 ^ 32 * e) / 2 ^ n % 2 ^ 32 = x.toNat) :
    Encodes [r0,r1,r2,r3] x := by
  refine encodes_limbs hr0 hr1 hr2 hr3 (BitVec.eq_of_toNat_eq ?_)
  rw [toNat_word hr0 hr1 hr2 hr3, value, ← word, toNat_word h0 h1 h2 h3]

/-- Four copies of the sign byte. -/
theorem sign_bytes {e0 e1 e2 e3 m r : F} (h0 : e0.val ≤ 255) (h1 : e1.val ≤ 255)
    (h2 : e2.val ≤ 255) (h3 : e3.val ≤ 255) (hm : m * (m - 1) = 0) (hr : r.val ≤ 127)
    (e : e3 - (m * 128 + r) = 0) :
    num (m * 255) (m * 255) (m * 255) (m * 255) =
      if (toWord [e0,e1,e2,e3]).msb then 2 ^ 32 - 1 else 0 := by
  have v : e3.val = m.val * 128 + r.val := by
    have := bit_val_le hm
    have : (e3.val : ℤ) = m.val * 128 + r.val := by
      refine exact ?_ (by omega) (by omega)
      push_cast [ZMod.natCast_zmod_val]
      linear_combination e
    omega
  rw [BitVec.msb_eq_decide, toNat_word h0 h1 h2 h3]
  rcases bit hm with rfl | rfl
  · rw [ZMod.val_zero] at v
    have : ¬ 2 ^ (32 - 1) ≤ num e0 e1 e2 e3 := by unfold num; omega
    simp only [this, decide_false]
    decide
  · rw [show (1 : F).val = 1 from rfl] at v
    have : 2 ^ (32 - 1) ≤ num e0 e1 e2 e3 := by unfold num; omega
    simp only [this, decide_true]
    decide

/-- A five-bit amount in the low limb of the instruction operand. -/
theorem amount5 (c : BitVec 5) : toWord [(c.toNat : F), 0, 0, 0] = c.setWidth 32 := by
  have := c.isLt
  apply BitVec.eq_of_toNat_eq
  rw [toNat_word (by rw [val_nat (by omega)]; omega) (by decide) (by decide) (by decide),
    BitVec.toNat_setWidth, num, val_nat (by omega)]
  simp only [ZMod.val_zero]
  omega

end ZirenDet.Bridge.Integer
