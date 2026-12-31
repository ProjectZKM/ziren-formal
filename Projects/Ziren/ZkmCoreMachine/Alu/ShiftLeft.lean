import Projects.Ziren.ZkmCoreMachine.Alu.Tables
import ZirenDet.Chips.AluAIR

/-! SLL rows shift by the low five bits of the second operand. -/

namespace ZirenDet.Bridge.Alu
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)

/-- One limb of the multiplication by a power of two, lifted to the integers. -/
private theorem product {r b m c p : F} (hr : r.val ≤ 255) (hb : b.val ≤ 255) (hm : m.val ≤ 128)
    (hc : c.val ≤ 255) (hp : p.val ≤ 255) (e : r - (b * m - c * 256 + p) = 0) :
    r.val + 256 * c.val = b.val * m.val + p.val := by
  have le : b.val * m.val ≤ 255 * 128 := Nat.mul_le_mul hb hm
  have h : ((r.val + 256 * c.val : ℕ) : F) = ((b.val * m.val + p.val : ℕ) : F) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    linear_combination e
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by unfold KB; omega),
    Nat.mod_eq_of_lt (by unfold KB; omega)] at h

/-- The carry chain computes a shift by fewer than eight bits. -/
theorem shifted {b0 b1 b2 b3 r0 r1 r2 r3 c0 c1 c2 c3 m : F} {k : ℕ} (hk : k ≤ 7)
    (hm : m = ((2 ^ k : ℕ) : F))
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255)
    (hr0 : r0.val ≤ 255) (hr1 : r1.val ≤ 255) (hr2 : r2.val ≤ 255) (hr3 : r3.val ≤ 255)
    (hc0 : c0.val ≤ 255) (hc1 : c1.val ≤ 255) (hc2 : c2.val ≤ 255) (hc3 : c3.val ≤ 255)
    (e0 : r0 - (b0 * m - c0 * 256) = 0) (e1 : r1 - (b1 * m - c1 * 256 + c0) = 0)
    (e2 : r2 - (b2 * m - c2 * 256 + c1) = 0) (e3 : r3 - (b3 * m - c3 * 256 + c2) = 0) :
    toWord [r0,r1,r2,r3] = toWord [b0,b1,b2,b3] <<< k := by
  have pow : 2 ^ k ≤ 128 := Nat.pow_le_pow_right (n := 2) (by decide) hk
  have mv : m.val = 2 ^ k := by rw [hm, ZMod.val_natCast_of_lt (by unfold KB; omega)]
  have hm' : m.val ≤ 128 := mv ▸ pow
  have p0 := product hr0 hb0 hm' hc0 (p := 0) (by decide) (by rwa [add_zero])
  have p1 := product hr1 hb1 hm' hc1 hc0 e1
  have p2 := product hr2 hb2 hm' hc2 hc1 e2
  have p3 := product hr3 hb3 hm' hc3 hc2 e3
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_word hr0 hr1 hr2 hr3,
    toNat_word hb0 hb1 hb2 hb3, ← mv]
  have total : num b0 b1 b2 b3 * m.val = num r0 r1 r2 r3 + 2 ^ 32 * c3.val := by
    simp only [ZMod.val_zero, add_zero] at p0
    simp only [num, Nat.add_mul, Nat.mul_assoc, ← p0]
    omega
  rw [total, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  unfold num
  omega

private theorem low3 {a b c : F} {k : ℕ} (ha : a * (a - 1) = 0) (hb : b * (b - 1) = 0)
    (hc : c * (c - 1) = 0) (hk : k ≤ 7) (e : a + b * 2 + c * 4 = (k : F)) :
    a.val + 2 * b.val + 4 * c.val = k := by
  have := bit_val_le ha
  have := bit_val_le hb
  have := bit_val_le hc
  have h : ((a.val + 2 * b.val + 4 * c.val : ℕ) : F) = (k : F) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    linear_combination e
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by unfold KB; omega),
    Nat.mod_eq_of_lt (by unfold KB; omega)] at h

private theorem byte8 {a b c d e f g h s : F} (ha : a * (a - 1) = 0) (hb : b * (b - 1) = 0)
    (hc : c * (c - 1) = 0) (hd : d * (d - 1) = 0) (he : e * (e - 1) = 0) (hf : f * (f - 1) = 0)
    (hg : g * (g - 1) = 0) (hh : h * (h - 1) = 0)
    (eq : a + b * 2 + c * 4 + d * 8 + e * 16 + f * 32 + g * 64 + h * 128 - s = 0) :
    s.val % 32 = a.val + 2 * b.val + 4 * c.val + 8 * (d.val + 2 * e.val) := by
  have := bit_val_le ha
  have := bit_val_le hb
  have := bit_val_le hc
  have := bit_val_le hd
  have := bit_val_le he
  have := bit_val_le hf
  have := bit_val_le hg
  have := bit_val_le hh
  have v : s = ((a.val + 2 * b.val + 4 * c.val + 8 * d.val + 16 * e.val + 32 * f.val +
      64 * g.val + 128 * h.val : ℕ) : F) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    linear_combination -eq
  rw [v, ZMod.val_natCast_of_lt (by unfold KB; omega)]
  omega

/-- The eight bit flags fix the partial shift and its multiplier. -/
private theorem bitFlags {f0 f1 f2 f3 f4 f5 f6 f7 s m : F}
    (h0 : f0 * (f0 - 1) = 0) (h1 : f1 * (f1 - 1) = 0) (h2 : f2 * (f2 - 1) = 0)
    (h3 : f3 * (f3 - 1) = 0) (h4 : f4 * (f4 - 1) = 0) (h5 : f5 * (f5 - 1) = 0)
    (h6 : f6 * (f6 - 1) = 0) (h7 : f7 * (f7 - 1) = 0)
    (one : f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 - 1 = 0)
    (s0 : f0 * s = 0) (s1 : f1 * (s - 1) = 0) (s2 : f2 * (s - 2) = 0) (s3 : f3 * (s - 3) = 0)
    (s4 : f4 * (s - 4) = 0) (s5 : f5 * (s - 5) = 0) (s6 : f6 * (s - 6) = 0) (s7 : f7 * (s - 7) = 0)
    (m0 : f0 * (m - 1) = 0) (m1 : f1 * (m - 2) = 0) (m2 : f2 * (m - 4) = 0) (m3 : f3 * (m - 8) = 0)
    (m4 : f4 * (m - 16) = 0) (m5 : f5 * (m - 32) = 0) (m6 : f6 * (m - 64) = 0)
    (m7 : f7 * (m - 128) = 0) :
    ∃ k : ℕ, k ≤ 7 ∧ s = (k : F) ∧ m = ((2 ^ k : ℕ) : F) := by
  have pick {f a b : F} (o : f = 1) (x : f * a = 0) (y : f * b = 0) : a = 0 ∧ b = 0 := by
    rw [o, one_mul] at x y
    exact ⟨x, y⟩
  rcases bit h0 with z0 | o
  · rcases bit h1 with z1 | o
    · rcases bit h2 with z2 | o
      · rcases bit h3 with z3 | o
        · rcases bit h4 with z4 | o
          · rcases bit h5 with z5 | o
            · rcases bit h6 with z6 | o
              · rcases bit h7 with z7 | o
                · rw [z0, z1, z2, z3, z4, z5, z6, z7] at one
                  exact absurd one (by decide)
                · exact ⟨7, by decide, sub_eq_zero.mp (pick o s7 m7).1, sub_eq_zero.mp (pick o s7 m7).2⟩
              · exact ⟨6, by decide, sub_eq_zero.mp (pick o s6 m6).1, sub_eq_zero.mp (pick o s6 m6).2⟩
            · exact ⟨5, by decide, sub_eq_zero.mp (pick o s5 m5).1, sub_eq_zero.mp (pick o s5 m5).2⟩
          · exact ⟨4, by decide, sub_eq_zero.mp (pick o s4 m4).1, sub_eq_zero.mp (pick o s4 m4).2⟩
        · exact ⟨3, by decide, sub_eq_zero.mp (pick o s3 m3).1, sub_eq_zero.mp (pick o s3 m3).2⟩
      · exact ⟨2, by decide, sub_eq_zero.mp (pick o s2 m2).1, sub_eq_zero.mp (pick o s2 m2).2⟩
    · refine ⟨1, by decide, ?_, sub_eq_zero.mp (pick o s1 m1).2⟩
      rw [Nat.cast_one]
      exact sub_eq_zero.mp (pick o s1 m1).1
  · refine ⟨0, by decide, ?_, ?_⟩
    · rw [Nat.cast_zero]
      exact (pick o s0 m0).1
    · rw [pow_zero, Nat.cast_one]
      exact sub_eq_zero.mp (pick o s0 m0).2

private theorem two_bits {d e : F} {j : ℕ} (hd : d * (d - 1) = 0) (he : e * (e - 1) = 0)
    (hj : j ≤ 3) (h : d + e * 2 = (j : F)) : d.val + 2 * e.val = j := by
  have := low3 (c := 0) hd he (by decide) (show j ≤ 7 by omega) (by rwa [zero_mul, add_zero])
  simpa using this

/-- The four byte flags fix the limb offset. -/
private theorem byteFlags {g0 g1 g2 g3 d e z a0 a1 a2 a3 r0 r1 r2 r3 : F}
    (hd : d * (d - 1) = 0) (he : e * (e - 1) = 0)
    (h0 : g0 * (g0 - 1) = 0) (h1 : g1 * (g1 - 1) = 0) (h2 : g2 * (g2 - 1) = 0)
    (h3 : g3 * (g3 - 1) = 0) (one : g0 + g1 + g2 + g3 - 1 = 0)
    (s0 : g0 * (d + e * 2) = 0) (s1 : g1 * (d + e * 2 - 1) = 0) (s2 : g2 * (d + e * 2 - 2) = 0)
    (s3 : g3 * (d + e * 2 - 3) = 0)
    (e00 : g0 * (a0 - (1 - z) * r0) = 0) (e01 : g0 * (a1 - (1 - z) * r1) = 0)
    (e02 : g0 * (a2 - (1 - z) * r2) = 0) (e03 : g0 * (a3 - (1 - z) * r3) = 0)
    (e10 : g1 * a0 = 0) (e11 : g1 * (a1 - (1 - z) * r0) = 0)
    (e12 : g1 * (a2 - (1 - z) * r1) = 0) (e13 : g1 * (a3 - (1 - z) * r2) = 0)
    (e20 : g2 * a0 = 0) (e21 : g2 * a1 = 0)
    (e22 : g2 * (a2 - (1 - z) * r0) = 0) (e23 : g2 * (a3 - (1 - z) * r1) = 0)
    (e30 : g3 * a0 = 0) (e31 : g3 * a1 = 0) (e32 : g3 * a2 = 0)
    (e33 : g3 * (a3 - (1 - z) * r0) = 0)
    (hr0 : r0.val ≤ 255) (hr1 : r1.val ≤ 255) (hr2 : r2.val ≤ 255) (hr3 : r3.val ≤ 255)
    (hz : z = 0) :
    Encodes [a0,a1,a2,a3] (toWord [r0,r1,r2,r3] <<< (8 * (d.val + 2 * e.val))) := by
  subst hz
  have zero : (0 : F).val ≤ 255 := by decide
  have shift (j : ℕ) (hj : d.val + 2 * e.val = j) {x0 x1 x2 x3 : F}
      (hx0 : x0.val ≤ 255) (hx1 : x1.val ≤ 255) (hx2 : x2.val ≤ 255) (hx3 : x3.val ≤ 255)
      (v : num x0 x1 x2 x3 = num r0 r1 r2 r3 * 2 ^ (8 * j) % 2 ^ 32) :
      Encodes [x0,x1,x2,x3] (toWord [r0,r1,r2,r3] <<< (8 * (d.val + 2 * e.val))) := by
    refine encodes_limbs hx0 hx1 hx2 hx3 (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_word hx0 hx1 hx2 hx3,
      toNat_word hr0 hr1 hr2 hr3, hj, v]
  rcases bit h0 with z0 | o
  · rcases bit h1 with z1 | o
    · rcases bit h2 with z2 | o
      · rcases bit h3 with z3 | o
        · rw [z0, z1, z2, z3] at one
          exact absurd one (by decide)
        · simp only [o, one_mul, sub_zero, sub_eq_zero] at s3 e30 e31 e32 e33
          subst_vars
          refine shift 3 (two_bits hd he (by decide) s3) zero zero zero hr0 ?_
          simp only [num, ZMod.val_zero]
          omega
      · simp only [o, one_mul, sub_zero, sub_eq_zero] at s2 e20 e21 e22 e23
        subst_vars
        refine shift 2 (two_bits hd he (by decide) s2) zero zero hr0 hr1 ?_
        simp only [num, ZMod.val_zero]
        omega
    · simp only [o, one_mul, sub_zero, sub_eq_zero] at s1 e10 e11 e12 e13
      subst_vars
      refine shift 1 (two_bits hd he (by decide) (s1.trans Nat.cast_one.symm)) zero hr0 hr1 hr2 ?_
      simp only [num, ZMod.val_zero]
      omega
  · simp only [o, one_mul, sub_zero, sub_eq_zero] at s0 e00 e01 e02 e03
    subst_vars
    refine shift 0 (two_bits hd he (by decide) (s0.trans Nat.cast_zero.symm)) hr0 hr1 hr2 hr3 ?_
    simp only [num]
    omega

open Chips.ShiftLeft.ShiftLeft

set_option maxRecDepth 4096 in
/-- An SLL row writes the first operand shifted left by the low five bits of
the second operand, or zero for register zero. -/
theorem sll_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SLL (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2] at hw
  casesm* _ ∧ _
  by_cases hz : w.v38 = 0
  · obtain ⟨k, hk, hs, hm⟩ := bitFlags (f0 := w.v10) (f1 := w.v11) (f2 := w.v12) (f3 := w.v13)
      (f4 := w.v14) (f5 := w.v15) (f6 := w.v16) (f7 := w.v17) (s := w.v2 + w.v3 * 2 + w.v4 * 4)
      (m := w.v18) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    have bits := low3 (a := w.v2) (b := w.v3) (c := w.v4) ‹_› ‹_› ‹_› hk hs
    have amount := byte8 (a := w.v2) (b := w.v3) (c := w.v4) (d := w.v5) (e := w.v6) (f := w.v7)
      (g := w.v8) (h := w.v9) (s := w.v53) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    have part : toWord [w.v19, w.v20, w.v21, w.v22] =
        toWord [w.v48, w.v49, w.v50, w.v51] <<< k := by
      apply shifted (m := w.v18) (c0 := w.v23) (c1 := w.v24) (c2 := w.v25) (c3 := w.v26) hk hm <;>
        assumption
    have whole : Encodes [w.v43, w.v44, w.v45, w.v46]
        (toWord [w.v19, w.v20, w.v21, w.v22] <<< (8 * (w.v5.val + 2 * w.v6.val))) := by
      apply byteFlags (g0 := w.v27) (g1 := w.v28) (g2 := w.v29) (g3 := w.v30) (z := w.v38) <;>
        assumption
    have low : ((toWord [w.v53, w.v54, w.v55, w.v56]).extractLsb' 0 5).toNat =
        k + 8 * (w.v5.val + 2 * w.v6.val) := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, toNat_word ‹_› ‹_› ‹_› ‹_›, ← bits,
        ← amount]
      unfold num
      omega
    rw [part, ← BitVec.shiftLeft_add, ← low] at whole
    rw [show in_program_op_a_0 w = 0 from hz, ite_eq_left rfl]
    exact whole
  · have z0 : w.v38 * w.v43 = 0 := by assumption
    have z1 : w.v38 * w.v44 = 0 := by assumption
    have z2 : w.v38 * w.v45 = 0 := by assumption
    have z3 : w.v38 * w.v46 = 0 := by assumption
    unfold out_mem_write_2_val in_program_op_a_0
    rw [ite_eq_right hz, (mul_eq_zero.mp z0).resolve_left hz, (mul_eq_zero.mp z1).resolve_left hz,
      (mul_eq_zero.mp z2).resolve_left hz, (mul_eq_zero.mp z3).resolve_left hz]
    exact encodes_zero

end ZirenDet.Bridge.Alu
