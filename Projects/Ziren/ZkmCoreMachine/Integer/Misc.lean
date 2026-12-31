import Projects.Ziren.ZkmCoreMachine.Integer.DivRem
import ZirenDet.Chips.MiscInstrs

/-! SEB, SEH, TEQ and the four multiply-accumulate instructions. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu
open private liftCarry from Projects.Ziren.ZkmCoreMachine.AddSub.Carry
open private maskWitness from Projects.Ziren.ZkmCoreMachine.Alu.Existence

/-- Sign extension of the low byte. -/
private theorem extend_byte {b0 b1 b2 b3 m r : F} (h0 : b0.val ≤ 255) (h1 : b1.val ≤ 255)
    (h2 : b2.val ≤ 255) (h3 : b3.val ≤ 255) (hm : m * (m - 1) = 0) (hr : r.val ≤ 127)
    (e : b0 - (m * 128 + r) = 0) : Encodes [b0, m * 255, m * 255, m * 255]
      (((toWord [b0,b1,b2,b3]).extractLsb' 0 8).signExtend 32) := by
  have v : b0.val = m.val * 128 + r.val := by
    have := bit_val_le hm
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e
  have low : ((toWord [b0,b1,b2,b3]).extractLsb' 0 8).toNat = b0.val := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, toNat_word h0 h1 h2 h3]
    unfold num
    omega
  have small : (m * 255).val ≤ 255 := by rcases bit hm with h | h <;> rw [h] <;> decide
  refine encodes_limbs h0 small small small (BitVec.eq_of_toNat_eq ?_)
  rw [toNat_word h0 small small small, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    BitVec.msb_eq_decide, low]
  rcases bit hm with rfl | rfl
  · rw [ZMod.val_zero] at v
    rw [zero_mul, ite_eq_right (by rw [decide_eq_true_eq]; omega)]
    simp only [num, ZMod.val_zero]
    omega
  · rw [show (1 : F).val = 1 from rfl] at v
    rw [one_mul, ite_eq_left (by rw [decide_eq_true_eq]; omega)]
    simp only [num, show (255 : F).val = 255 from rfl]
    omega

/-- Sign extension of the low half. -/
private theorem extend_half {b0 b1 b2 b3 m r : F} (h0 : b0.val ≤ 255) (h1 : b1.val ≤ 255)
    (h2 : b2.val ≤ 255) (h3 : b3.val ≤ 255) (hm : m * (m - 1) = 0) (hr : r.val ≤ 127)
    (e : b1 - (m * 128 + r) = 0) : Encodes [b0, b1, m * 255, m * 255]
      (((toWord [b0,b1,b2,b3]).extractLsb' 0 16).signExtend 32) := by
  have v : b1.val = m.val * 128 + r.val := by
    have := bit_val_le hm
    refine nat_exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e
  have low : ((toWord [b0,b1,b2,b3]).extractLsb' 0 16).toNat = b0.val + 256 * b1.val := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, toNat_word h0 h1 h2 h3]
    unfold num
    omega
  have small : (m * 255).val ≤ 255 := by rcases bit hm with h | h <;> rw [h] <;> decide
  refine encodes_limbs h0 h1 small small (BitVec.eq_of_toNat_eq ?_)
  rw [toNat_word h0 h1 small small, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    BitVec.msb_eq_decide, low]
  rcases bit hm with rfl | rfl
  · rw [ZMod.val_zero] at v
    rw [zero_mul, ite_eq_right (by rw [decide_eq_true_eq]; omega)]
    simp only [num, ZMod.val_zero]
    omega
  · rw [show (1 : F).val = 1 from rfl] at v
    rw [one_mul, ite_eq_left (by rw [decide_eq_true_eq]; omega)]
    simp only [num, show (255 : F).val = 255 from rfl]
    omega

section
open Chips.MiscInstrs.MiscInstrs_is_sext

set_option maxHeartbeats 1000000 in
/-- A SEB or SEH row extends the low byte or half of its operand, or writes zero for register
zero. The decoder encodes the two instructions by the immediates zero and one. -/
theorem sext_computes_alu (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0)
    (ic : in_program_imm_c w = 1)
    (hc : toWord (in_program_op_c w) = 0 ∨ toWord (in_program_op_c w) = 1) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SEXT (toWord (in_mem_read_0_val w)) (toWord (in_program_op_c w)) else 0) := by
  change w.v13 = 0 at ib
  change w.v14 = 1 at ic
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, ib, ic, sub_zero, mul_one, one_mul] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v12) fact! fact! fact! fact! fun hz => ?_
  change w.v12 = 0 at hz
  have r0 : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have result {x r : F} (e : (w.v12 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [r0, result (x := w.v19) (r := w.v36) fact!, result (x := w.v20) (r := w.v37) fact!,
    result (x := w.v21) (r := w.v38) fact!, result (x := w.v22) (r := w.v39) fact!,
    sub_eq_zero.mp (show w.v36 - w.v24 = 0 from fact!),
    sub_eq_zero.mp (show w.v38 - w.v44 * 255 = 0 from fact!),
    sub_eq_zero.mp (show w.v39 - w.v44 * 255 = 0 from fact!)]
  have amount : w.v29.val = (toWord (in_program_op_c w)).toNat % 256 := by
    have h := bit_val_le (k := w.v29) fact!
    rw [show w.v29 = w.v8 from sub_eq_zero.mp fact!] at h ⊢
    simp only [in_program_op_c, toWord, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
    omega
  have pick : w.v58 + w.v57 - 1 = 0 := fact!
  rcases bit (x := w.v57) fact! with s | s
  · have t : w.v58 = 1 := by
      rw [s] at pick
      linear_combination pick
    have c1 : toWord (in_program_op_c w) = 1 := by
      refine hc.resolve_left fun h => ?_
      have e : w.v58 * (w.v29 - 1) = 0 := fact!
      rw [t, one_mul, sub_eq_zero] at e
      rw [e, h] at amount
      exact absurd amount (by decide)
    have e1 : w.v58 * (w.v37 - w.v25) = 0 := fact!
    have e2 : w.v58 * (w.v25 - w.v45) = 0 := fact!
    rw [t, one_mul] at e1 e2
    rw [sub_eq_zero.mp e1, c1]
    exact extend_half (r := w.v1120) fact! fact! fact! fact! fact! fact! (sub_eq_zero.mp e2 ▸ fact!)
  · have c0 : toWord (in_program_op_c w) = 0 := by
      refine hc.resolve_right fun h => ?_
      have e : w.v57 * w.v29 = 0 := fact!
      rw [s, one_mul] at e
      rw [e, h] at amount
      exact absurd amount (by decide)
    have e1 : w.v57 * (w.v37 - w.v44 * 255) = 0 := fact!
    have e2 : w.v57 * (w.v24 - w.v45) = 0 := fact!
    rw [s, one_mul] at e1 e2
    rw [sub_eq_zero.mp e1, c0]
    exact extend_byte (r := w.v1120) fact! fact! fact! fact! fact! fact! (sub_eq_zero.mp e2 ▸ fact!)
end

section
open Chips.MiscInstrs.MiscInstrs_is_teq

set_option maxHeartbeats 1000000 in
/-- A TEQ row exists only for unequal operands and leaves both registers unchanged. Equal
operands trap in the executor. -/
theorem teq_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0) :
    toWord (in_mem_read_2_val w) ≠ toWord (in_mem_read_0_val w) ∧
    out_mem_write_2_val w = in_mem_read_2_val w ∧
    out_mem_write_0_val w = in_mem_read_0_val w := by
  change w.v13 = 0 at ib
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, ib, sub_zero, mul_one, one_mul] at hw
  casesm* _ ∧ _
  have r0 : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have same : w.v36 = w.v19 ∧ w.v37 = w.v20 ∧ w.v38 = w.v21 ∧ w.v39 = w.v22 := by
    have pick {z x y : F} (a : (z - 1) * (x - y) = 0) (b : z * x = 0) (c : z * y = 0) : x = y := by
      linear_combination b - c - a
    exact ⟨pick (z := w.v12) fact! fact! fact!, pick (z := w.v12) fact! fact! fact!,
      pick (z := w.v12) fact! fact! fact!, pick (z := w.v12) fact! fact! fact!⟩
  obtain ⟨s0, s1, s2, s3⟩ := same
  have r2 : in_mem_read_2_val w = [w.v19, w.v20, w.v21, w.v22] := by
    simp only [in_mem_read_2_val, List.cons.injEq, and_true]
    exact ⟨(sub_eq_zero.mp fact!).symm, (sub_eq_zero.mp fact!).symm, (sub_eq_zero.mp fact!).symm,
      (sub_eq_zero.mp fact!).symm⟩
  refine ⟨?_, r2.symm, ?_⟩
  · rw [r2, r0]
    intro h
    have all := all_flags (r := w.v56) (flag_test (d := w.v36 - w.v24) (i := w.v46) (f := w.v47)
      fact! fact!)
      (flag_test (d := w.v37 - w.v25) (i := w.v48) (f := w.v49) fact! fact!)
      (flag_test (d := w.v38 - w.v26) (i := w.v50) (f := w.v51) fact! fact!)
      (flag_test (d := w.v39 - w.v27) (i := w.v52) (f := w.v53) fact! fact!) (l := w.v54)
      (h := w.v55) fact! fact! fact!
    rw [s0, s1, s2, s3, ite_eq_left ((word_const fact! fact! fact! fact! fact! fact! fact!
      fact!).mp h),
      show w.v56 = 0 from fact!] at all
    exact absurd all (by decide)
  · rw [r0]
    simp only [out_mem_write_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
end

/-- A 64-bit addition with eight byte carries. -/
theorem wide_sum {m0 m1 m2 m3 m4 m5 m6 m7 s0 s1 s2 s3 s4 s5 s6 s7 a0 a1 a2 a3 a4 a5 a6 a7 k0
      k1 k2 k3 k4 k5 k6 k7 : F}
    (hm0 : m0.val ≤ 255) (hm1 : m1.val ≤ 255) (hm2 : m2.val ≤ 255) (hm3 : m3.val ≤ 255) (hm4 :
      m4.val ≤ 255) (hm5 : m5.val ≤ 255) (hm6 : m6.val ≤ 255) (hm7 : m7.val ≤ 255) (hs0 : s0.val ≤
      255) (hs1 : s1.val ≤ 255) (hs2 : s2.val ≤ 255) (hs3 : s3.val ≤ 255) (hs4 : s4.val ≤ 255)
      (hs5 : s5.val ≤ 255) (hs6 : s6.val ≤ 255) (hs7 : s7.val ≤ 255) (ha0 : a0.val ≤ 255) (ha1 :
      a1.val ≤ 255) (ha2 : a2.val ≤ 255) (ha3 : a3.val ≤ 255) (ha4 : a4.val ≤ 255) (ha5 : a5.val ≤
      255) (ha6 : a6.val ≤ 255) (ha7 : a7.val ≤ 255) (hk0 : k0 * (k0 - 1) = 0) (hk1 : k1 * (k1 -
      1) = 0) (hk2 : k2 * (k2 - 1) = 0) (hk3 : k3 * (k3 - 1) = 0) (hk4 : k4 * (k4 - 1) = 0) (hk5 :
      k5 * (k5 - 1) = 0) (hk6 : k6 * (k6 - 1) = 0) (hk7 : k7 * (k7 - 1) = 0) (e0 : (m0 + s0 - a0)
      * (256 : F)⁻¹ = k0) (e1 : (m1 + s1 - a1 + k0) * (256 : F)⁻¹ = k1) (e2 : (m2 + s2 - a2 + k1)
      * (256 : F)⁻¹ = k2) (e3 : (m3 + s3 - a3 + k2) * (256 : F)⁻¹ = k3) (e4 : (m4 + s4 - a4 + k3)
      * (256 : F)⁻¹ = k4) (e5 : (m5 + s5 - a5 + k4) * (256 : F)⁻¹ = k5) (e6 : (m6 + s6 - a6 + k5)
      * (256 : F)⁻¹ = k6) (e7 : (m7 + s7 - a7 + k6) * (256 : F)⁻¹ = k7) :
    num m0 m1 m2 m3 + 2 ^ 32 * num m4 m5 m6 m7 + (num s0 s1 s2 s3 + 2 ^ 32 * num s4 s5 s6 s7) =
      num a0 a1 a2 a3 + 2 ^ 32 * num a4 a5 a6 a7 + 2 ^ 64 * k7.val := by
  have p0 := liftCarry hm0 hs0 ha0 (i := 0) (by decide) hk0 (by rwa [add_zero])
  have p1 := liftCarry hm1 hs1 ha1 (bit_val_le hk0) hk1 e1
  have p2 := liftCarry hm2 hs2 ha2 (bit_val_le hk1) hk2 e2
  have p3 := liftCarry hm3 hs3 ha3 (bit_val_le hk2) hk3 e3
  have p4 := liftCarry hm4 hs4 ha4 (bit_val_le hk3) hk4 e4
  have p5 := liftCarry hm5 hs5 ha5 (bit_val_le hk4) hk5 e5
  have p6 := liftCarry hm6 hs6 ha6 (bit_val_le hk5) hk6 e6
  have p7 := liftCarry hm7 hs7 ha7 (bit_val_le hk6) hk7 e7
  rw [ZMod.val_zero] at p0
  simp only [num]
  omega

/-- The 64-bit accumulator in HI and LO. -/
def accumulator (hi lo : Isa.W) : BitVec 64 := hi ++ lo

theorem accumulator_value (hi lo : Isa.W) :
    (accumulator hi lo).toNat = lo.toNat + 2 ^ 32 * hi.toNat := by
  rw [accumulator, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
  omega

section
open Chips.MiscInstrs.MiscInstrs_is_maddu

set_option maxHeartbeats 2000000 in
/-- A MADDU row adds the unsigned 64-bit product to the accumulator. It writes
the low word to its destination and the high word to HI. -/
theorem maddu_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0)
    (ic : in_program_imm_c w = 0) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (accumulator (toWord (in_mem_read_3_val w)) (toWord (in_mem_read_2_val w)) +
        Isa.mul64u (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 0 32
      else 0) ∧
    Encodes (out_mem_write_3_val w)
      ((accumulator (toWord (in_mem_read_3_val w)) (toWord (in_mem_read_2_val w)) +
        Isa.mul64u (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 32
          32) := by
  change w.v13 = 0 at ib
  change w.v14 = 0 at ic
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, constraints_13, ib, ic, sub_zero, mul_one,
    one_mul, zero_mul] at hw
  casesm* _ ∧ _
  have r0 : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have r1 : in_mem_read_1_val w = [w.v29, w.v30, w.v31, w.v32] := by
    simp only [in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have hx : w.v91.val ≤ 1 := by rw [show w.v91 = 0 from fact!]; decide
  have hy : w.v92.val ≤ 1 := by rw [show w.v92 = 0 from fact!]; decide
  have product := long_product (b0 := w.v24) (b1 := w.v25) (b2 := w.v26) (b3 := w.v27) (c0 :=
    w.v29) (c1 := w.v30) (c2 := w.v31) (c3 := w.v32) (x := w.v91) (y := w.v92) (p0 := w.v81) (p1
    := w.v82) (p2 := w.v83) (p3 := w.v84) (p4 := w.v85) (p5 := w.v86) (p6 := w.v87) (p7 := w.v88)
    (k0 := w.v73) (k1 := w.v74) (k2 := w.v75) (k3 := w.v76) (k4 := w.v77) (k5 := w.v78) (k6 :=
    w.v79) (k7 := w.v80) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact!
  have last {k : F} (e : w.v1185 - k * (k - 1) = 0 := by with_reducible assumption) :
      k * (k - 1) = 0 := (sub_eq_zero.mp e).symm.trans fact!
  have sum := wide_sum (m0 := w.v81) (m1 := w.v82) (m2 := w.v83) (m3 := w.v84) (m4 := w.v85) (m5
    := w.v86) (m6 := w.v87) (m7 := w.v88) (s0 := w.v56) (s1 := w.v57) (s2 := w.v58) (s3 := w.v59)
    (s4 := w.v52) (s5 := w.v53) (s6 := w.v54) (s7 := w.v55) (a0 := w.v44) (a1 := w.v45) (a2 :=
    w.v46) (a3 := w.v47) (a4 := w.v48) (a5 := w.v49) (a6 := w.v50) (a7 := w.v51) fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! last rfl rfl rfl
    rfl rfl rfl rfl rfl
  have q52 : w.v52 = w.v60 := sub_eq_zero.mp fact!
  have q53 : w.v53 = w.v61 := sub_eq_zero.mp fact!
  have q54 : w.v54 = w.v62 := sub_eq_zero.mp fact!
  have q55 : w.v55 = w.v63 := sub_eq_zero.mp fact!
  have q56 : w.v56 = w.v40 := sub_eq_zero.mp fact!
  have q57 : w.v57 = w.v41 := sub_eq_zero.mp fact!
  have q58 : w.v58 = w.v42 := sub_eq_zero.mp fact!
  have q59 : w.v59 = w.v43 := sub_eq_zero.mp fact!
  have q40 : w.v40 = w.v15 := sub_eq_zero.mp fact!
  have q41 : w.v41 = w.v16 := sub_eq_zero.mp fact!
  have q42 : w.v42 = w.v17 := sub_eq_zero.mp fact!
  have q43 : w.v43 = w.v18 := sub_eq_zero.mp fact!
  have q36 : w.v36 = w.v44 := sub_eq_zero.mp fact!
  have q37 : w.v37 = w.v45 := sub_eq_zero.mp fact!
  have q38 : w.v38 = w.v46 := sub_eq_zero.mp fact!
  have q39 : w.v39 = w.v47 := sub_eq_zero.mp fact!
  have q64 : w.v64 = w.v48 := sub_eq_zero.mp fact!
  have q65 : w.v65 = w.v49 := sub_eq_zero.mp fact!
  have q66 : w.v66 = w.v50 := sub_eq_zero.mp fact!
  have q67 : w.v67 = w.v51 := sub_eq_zero.mp fact!
  rw [show w.v91 = 0 from fact!, show w.v92 = 0 from fact!, ZMod.val_zero, mul_zero, mul_zero,
    add_zero, add_zero, ← toNat_word (a := w.v24) (b := w.v25) (c := w.v26) (d := w.v27)
    fact! fact! fact! fact!, ← toNat_word (a := w.v29) (b := w.v30) (c := w.v31) (d := w.v32)
    fact! fact! fact! fact!,
    ← unsigned_words] at product
  rw [product, q52, q53, q54, q55,
    q56, q57, q58, q59, q40, q41, q42, q43,
    ← toNat_word (a := w.v15) (b := w.v16) (c := w.v17) (d := w.v18)
    fact! fact! fact! fact!, ← toNat_word (a := w.v60) (b := w.v61) (c := w.v62) (d := w.v63)
    fact! fact! fact! fact!,
    ← accumulator_value] at sum
  have low {a b c d : F} (h0 : a.val ≤ 255) (h1 : b.val ≤ 255) (h2 : c.val ≤ 255) (h3 : d.val ≤
    255) :
      num a b c d < 2 ^ 32 := by unfold num; omega
  have value : num w.v44 w.v45 w.v46 w.v47 + 2 ^ 32 * num w.v48 w.v49 w.v50 w.v51 =
      (accumulator (toWord [w.v60, w.v61, w.v62, w.v63]) (toWord [w.v15, w.v16, w.v17, w.v18]) +
        Isa.mul64u (toWord [w.v24, w.v25, w.v26, w.v27]) (toWord [w.v29, w.v30, w.v31,
          w.v32])).toNat := by
    rw [BitVec.toNat_add]
    have h0 := low (a := w.v44) (b := w.v45) (c := w.v46) (d := w.v47) fact! fact! fact! fact!
    have h1 := low (a := w.v48) (b := w.v49) (c := w.v50) (d := w.v51)
      fact! fact! fact! fact!
    clear * - sum h0 h1
    omega
  have parts := halves fact! fact! fact! fact! fact! fact! fact! fact! value
  rw [r0, r1, show in_mem_read_2_val w = [w.v15, w.v16, w.v17, w.v18] from rfl,
    show in_mem_read_3_val w = [w.v60, w.v61, w.v62, w.v63] from rfl]
  refine ⟨gated_word (z := w.v12) fact! fact! fact! fact! fun hz => ?_, ?_⟩
  · change w.v12 = 0 at hz
    have result {x r : F} (e : (w.v12 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v19) (r := w.v36) fact!, result (x := w.v20) (r := w.v37) fact!,
      result (x := w.v21) (r := w.v38) fact!, result (x := w.v22) (r := w.v39) fact!, q36, q37,
        q38, q39]
    exact parts.1
  · rw [show out_mem_write_3_val w = [w.v64, w.v65, w.v66, w.v67] from rfl, q64, q65, q66, q67]
    exact parts.2
end

section
open Chips.MiscInstrs.MiscInstrs_is_madd

set_option maxHeartbeats 2000000 in
/-- A MADD row adds the signed 64-bit product to the accumulator. It writes
the low word to its destination and the high word to HI. -/
theorem madd_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0)
    (ic : in_program_imm_c w = 0) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (accumulator (toWord (in_mem_read_3_val w)) (toWord (in_mem_read_2_val w)) +
        Isa.mul64s (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 0 32
      else 0) ∧
    Encodes (out_mem_write_3_val w)
      ((accumulator (toWord (in_mem_read_3_val w)) (toWord (in_mem_read_2_val w)) +
        Isa.mul64s (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 32
          32) := by
  change w.v13 = 0 at ib
  change w.v14 = 0 at ic
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, constraints_13, ib, ic, sub_zero, mul_one,
    one_mul, zero_mul] at hw
  casesm* _ ∧ _
  have r0 : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have r1 : in_mem_read_1_val w = [w.v29, w.v30, w.v31, w.v32] := by
    simp only [in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have xb : w.v91 = w.v89 := sub_eq_zero.mp fact!
  have xc : w.v92 = w.v90 := sub_eq_zero.mp fact!
  have hx : w.v91.val ≤ 1 := bit_val_le fact!
  have hy : w.v92.val ≤ 1 := bit_val_le fact!
  have mb := msb_value (e0 := w.v24) (e1 := w.v25) (e2 := w.v26) (e3 := w.v27) (m := w.v89) (r :=
    w.v1250)
    fact! fact! fact! fact! fact! fact! fact!
  have mc := msb_value (e0 := w.v29) (e1 := w.v30) (e2 := w.v31) (e3 := w.v32) (m := w.v90) (r :=
    w.v1251)
    fact! fact! fact! fact! fact! fact! fact!
  have product := long_product (b0 := w.v24) (b1 := w.v25) (b2 := w.v26) (b3 := w.v27) (c0 :=
    w.v29) (c1 := w.v30) (c2 := w.v31) (c3 := w.v32) (x := w.v91) (y := w.v92) (p0 := w.v81) (p1
    := w.v82) (p2 := w.v83) (p3 := w.v84) (p4 := w.v85) (p5 := w.v86) (p6 := w.v87) (p7 := w.v88)
    (k0 := w.v73) (k1 := w.v74) (k2 := w.v75) (k3 := w.v76) (k4 := w.v77) (k5 := w.v78) (k6 :=
    w.v79) (k7 := w.v80) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact!
  have last {k : F} (e : w.v1237 - k * (k - 1) = 0 := by with_reducible assumption) :
      k * (k - 1) = 0 := (sub_eq_zero.mp e).symm.trans fact!
  have sum := wide_sum (m0 := w.v81) (m1 := w.v82) (m2 := w.v83) (m3 := w.v84) (m4 := w.v85) (m5
    := w.v86) (m6 := w.v87) (m7 := w.v88) (s0 := w.v56) (s1 := w.v57) (s2 := w.v58) (s3 := w.v59)
    (s4 := w.v52) (s5 := w.v53) (s6 := w.v54) (s7 := w.v55) (a0 := w.v44) (a1 := w.v45) (a2 :=
    w.v46) (a3 := w.v47) (a4 := w.v48) (a5 := w.v49) (a6 := w.v50) (a7 := w.v51) fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! last rfl rfl rfl
    rfl rfl rfl rfl rfl
  have q52 : w.v52 = w.v60 := sub_eq_zero.mp fact!
  have q53 : w.v53 = w.v61 := sub_eq_zero.mp fact!
  have q54 : w.v54 = w.v62 := sub_eq_zero.mp fact!
  have q55 : w.v55 = w.v63 := sub_eq_zero.mp fact!
  have q56 : w.v56 = w.v40 := sub_eq_zero.mp fact!
  have q57 : w.v57 = w.v41 := sub_eq_zero.mp fact!
  have q58 : w.v58 = w.v42 := sub_eq_zero.mp fact!
  have q59 : w.v59 = w.v43 := sub_eq_zero.mp fact!
  have q40 : w.v40 = w.v15 := sub_eq_zero.mp fact!
  have q41 : w.v41 = w.v16 := sub_eq_zero.mp fact!
  have q42 : w.v42 = w.v17 := sub_eq_zero.mp fact!
  have q43 : w.v43 = w.v18 := sub_eq_zero.mp fact!
  have q36 : w.v36 = w.v44 := sub_eq_zero.mp fact!
  have q37 : w.v37 = w.v45 := sub_eq_zero.mp fact!
  have q38 : w.v38 = w.v46 := sub_eq_zero.mp fact!
  have q39 : w.v39 = w.v47 := sub_eq_zero.mp fact!
  have q64 : w.v64 = w.v48 := sub_eq_zero.mp fact!
  have q65 : w.v65 = w.v49 := sub_eq_zero.mp fact!
  have q66 : w.v66 = w.v50 := sub_eq_zero.mp fact!
  have q67 : w.v67 = w.v51 := sub_eq_zero.mp fact!
  rw [xb, xc, mb, mc, ← toNat_word (a := w.v24) (b := w.v25) (c := w.v26) (d := w.v27)
    fact! fact! fact! fact!, ← toNat_word (a := w.v29) (b := w.v30) (c := w.v31) (d := w.v32)
    fact! fact! fact! fact!,
    ← signed_words] at product
  rw [product, q52, q53, q54, q55,
    q56, q57, q58, q59, q40, q41, q42, q43,
    ← toNat_word (a := w.v15) (b := w.v16) (c := w.v17) (d := w.v18)
    fact! fact! fact! fact!, ← toNat_word (a := w.v60) (b := w.v61) (c := w.v62) (d := w.v63)
    fact! fact! fact! fact!,
    ← accumulator_value] at sum
  have low {a b c d : F} (h0 : a.val ≤ 255) (h1 : b.val ≤ 255) (h2 : c.val ≤ 255) (h3 : d.val ≤
    255) :
      num a b c d < 2 ^ 32 := by unfold num; omega
  have value : num w.v44 w.v45 w.v46 w.v47 + 2 ^ 32 * num w.v48 w.v49 w.v50 w.v51 =
      (accumulator (toWord [w.v60, w.v61, w.v62, w.v63]) (toWord [w.v15, w.v16, w.v17, w.v18]) +
        Isa.mul64s (toWord [w.v24, w.v25, w.v26, w.v27]) (toWord [w.v29, w.v30, w.v31,
          w.v32])).toNat := by
    rw [BitVec.toNat_add]
    have h0 := low (a := w.v44) (b := w.v45) (c := w.v46) (d := w.v47) fact! fact! fact! fact!
    have h1 := low (a := w.v48) (b := w.v49) (c := w.v50) (d := w.v51)
      fact! fact! fact! fact!
    clear * - sum h0 h1
    omega
  have parts := halves fact! fact! fact! fact! fact! fact! fact! fact! value
  rw [r0, r1, show in_mem_read_2_val w = [w.v15, w.v16, w.v17, w.v18] from rfl,
    show in_mem_read_3_val w = [w.v60, w.v61, w.v62, w.v63] from rfl]
  refine ⟨gated_word (z := w.v12) fact! fact! fact! fact! fun hz => ?_, ?_⟩
  · change w.v12 = 0 at hz
    have result {x r : F} (e : (w.v12 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v19) (r := w.v36) fact!, result (x := w.v20) (r := w.v37) fact!,
      result (x := w.v21) (r := w.v38) fact!, result (x := w.v22) (r := w.v39) fact!, q36, q37,
        q38, q39]
    exact parts.1
  · rw [show out_mem_write_3_val w = [w.v64, w.v65, w.v66, w.v67] from rfl, q64, q65, q66, q67]
    exact parts.2
end

section
open Chips.MiscInstrs.MiscInstrs_is_msubu

set_option maxHeartbeats 2000000 in
/-- A MSUBU row subtracts the unsigned 64-bit product from the accumulator. It writes
the low word to its destination and the high word to HI. -/
theorem msubu_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0)
    (ic : in_program_imm_c w = 0) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (accumulator (toWord (in_mem_read_3_val w)) (toWord (in_mem_read_2_val w)) -
        Isa.mul64u (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 0 32
      else 0) ∧
    Encodes (out_mem_write_3_val w)
      ((accumulator (toWord (in_mem_read_3_val w)) (toWord (in_mem_read_2_val w)) -
        Isa.mul64u (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 32
          32) := by
  change w.v13 = 0 at ib
  change w.v14 = 0 at ic
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, constraints_13, ib, ic, sub_zero, mul_one,
    one_mul, zero_mul] at hw
  casesm* _ ∧ _
  have r0 : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have r1 : in_mem_read_1_val w = [w.v29, w.v30, w.v31, w.v32] := by
    simp only [in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have hx : w.v91.val ≤ 1 := by rw [show w.v91 = 0 from fact!]; decide
  have hy : w.v92.val ≤ 1 := by rw [show w.v92 = 0 from fact!]; decide
  have product := long_product (b0 := w.v24) (b1 := w.v25) (b2 := w.v26) (b3 := w.v27) (c0 :=
    w.v29) (c1 := w.v30) (c2 := w.v31) (c3 := w.v32) (x := w.v91) (y := w.v92) (p0 := w.v81) (p1
    := w.v82) (p2 := w.v83) (p3 := w.v84) (p4 := w.v85) (p5 := w.v86) (p6 := w.v87) (p7 := w.v88)
    (k0 := w.v73) (k1 := w.v74) (k2 := w.v75) (k3 := w.v76) (k4 := w.v77) (k5 := w.v78) (k6 :=
    w.v79) (k7 := w.v80) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact!
  have last {k : F} (e : w.v1211 - k * (k - 1) = 0 := by with_reducible assumption) :
      k * (k - 1) = 0 := (sub_eq_zero.mp e).symm.trans fact!
  have sum := wide_sum (m0 := w.v81) (m1 := w.v82) (m2 := w.v83) (m3 := w.v84) (m4 := w.v85) (m5
    := w.v86) (m6 := w.v87) (m7 := w.v88) (s0 := w.v56) (s1 := w.v57) (s2 := w.v58) (s3 := w.v59)
    (s4 := w.v52) (s5 := w.v53) (s6 := w.v54) (s7 := w.v55) (a0 := w.v44) (a1 := w.v45) (a2 :=
    w.v46) (a3 := w.v47) (a4 := w.v48) (a5 := w.v49) (a6 := w.v50) (a7 := w.v51) fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! last rfl rfl rfl
    rfl rfl rfl rfl rfl
  have q52 : w.v52 = w.v64 := sub_eq_zero.mp fact!
  have q53 : w.v53 = w.v65 := sub_eq_zero.mp fact!
  have q54 : w.v54 = w.v66 := sub_eq_zero.mp fact!
  have q55 : w.v55 = w.v67 := sub_eq_zero.mp fact!
  have q56 : w.v56 = w.v36 := sub_eq_zero.mp fact!
  have q57 : w.v57 = w.v37 := sub_eq_zero.mp fact!
  have q58 : w.v58 = w.v38 := sub_eq_zero.mp fact!
  have q59 : w.v59 = w.v39 := sub_eq_zero.mp fact!
  have q40 : w.v40 = w.v15 := sub_eq_zero.mp fact!
  have q41 : w.v41 = w.v16 := sub_eq_zero.mp fact!
  have q42 : w.v42 = w.v17 := sub_eq_zero.mp fact!
  have q43 : w.v43 = w.v18 := sub_eq_zero.mp fact!
  have q60 : w.v60 = w.v48 := sub_eq_zero.mp fact!
  have q61 : w.v61 = w.v49 := sub_eq_zero.mp fact!
  have q62 : w.v62 = w.v50 := sub_eq_zero.mp fact!
  have q63 : w.v63 = w.v51 := sub_eq_zero.mp fact!
  rw [show w.v91 = 0 from fact!, show w.v92 = 0 from fact!, ZMod.val_zero, mul_zero, mul_zero,
    add_zero, add_zero, ← toNat_word (a := w.v24) (b := w.v25) (c := w.v26) (d := w.v27)
    fact! fact! fact! fact!, ← toNat_word (a := w.v29) (b := w.v30) (c := w.v31) (d := w.v32)
    fact! fact! fact! fact!,
    ← unsigned_words] at product
  have p44 : w.v44 = w.v15 := by rw [← q40]; exact (sub_eq_zero.mp fact!).symm
  have p45 : w.v45 = w.v16 := by rw [← q41]; exact (sub_eq_zero.mp fact!).symm
  have p46 : w.v46 = w.v17 := by rw [← q42]; exact (sub_eq_zero.mp fact!).symm
  have p47 : w.v47 = w.v18 := by rw [← q43]; exact (sub_eq_zero.mp fact!).symm
  rw [product, q52, q53, q54, q55,
    q56, q57, q58, q59, p44, p45, p46, p47, ← q60, ← q61, ← q62, ← q63,
    ← toNat_word (a := w.v15) (b := w.v16) (c := w.v17) (d := w.v18)
    fact! fact! fact! fact!, ← toNat_word (a := w.v60) (b := w.v61) (c := w.v62) (d := w.v63)
    fact! fact! fact! fact!,
    ← accumulator_value] at sum
  have low {a b c d : F} (h0 : a.val ≤ 255) (h1 : b.val ≤ 255) (h2 : c.val ≤ 255) (h3 : d.val ≤
    255) :
      num a b c d < 2 ^ 32 := by unfold num; omega
  have value : num w.v36 w.v37 w.v38 w.v39 + 2 ^ 32 * num w.v64 w.v65 w.v66 w.v67 =
      (accumulator (toWord [w.v60, w.v61, w.v62, w.v63]) (toWord [w.v15, w.v16, w.v17, w.v18]) -
        Isa.mul64u (toWord [w.v24, w.v25, w.v26, w.v27]) (toWord [w.v29, w.v30, w.v31,
          w.v32])).toNat := by
    rw [BitVec.toNat_sub]
    have h0 := low (a := w.v36) (b := w.v37) (c := w.v38) (d := w.v39)
      (q56 ▸ fact!) (q57 ▸ fact!) (q58 ▸ fact!) (q59 ▸ fact!)
    have h1 := low (a := w.v64) (b := w.v65) (c := w.v66) (d := w.v67)
      fact! fact! fact! fact!
    have h2 := (accumulator (toWord [w.v60, w.v61, w.v62, w.v63])
      (toWord [w.v15, w.v16, w.v17, w.v18])).isLt
    have h3 := (Isa.mul64u (toWord [w.v24, w.v25, w.v26, w.v27])
      (toWord [w.v29, w.v30, w.v31, w.v32])).isLt
    clear * - sum h0 h1 h2 h3
    omega
  have parts := halves (q56 ▸ fact!) (q57 ▸ fact!) (q58 ▸ fact!) (q59 ▸ fact!) fact! fact! fact!
    fact! value
  rw [r0, r1, show in_mem_read_2_val w = [w.v15, w.v16, w.v17, w.v18] from rfl,
    show in_mem_read_3_val w = [w.v60, w.v61, w.v62, w.v63] from rfl]
  refine ⟨gated_word (z := w.v12) fact! fact! fact! fact! fun hz => ?_, ?_⟩
  · change w.v12 = 0 at hz
    have result {x r : F} (e : (w.v12 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v19) (r := w.v36) fact!, result (x := w.v20) (r := w.v37) fact!,
      result (x := w.v21) (r := w.v38) fact!, result (x := w.v22) (r := w.v39) fact!]
    exact parts.1
  · rw [show out_mem_write_3_val w = [w.v64, w.v65, w.v66, w.v67] from rfl]
    exact parts.2
end

section
open Chips.MiscInstrs.MiscInstrs_is_msub

set_option maxHeartbeats 2000000 in
/-- A MSUB row subtracts the signed 64-bit product from the accumulator. It writes
the low word to its destination and the high word to HI. -/
theorem msub_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0)
    (ic : in_program_imm_c w = 0) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (accumulator (toWord (in_mem_read_3_val w)) (toWord (in_mem_read_2_val w)) -
        Isa.mul64s (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 0 32
      else 0) ∧
    Encodes (out_mem_write_3_val w)
      ((accumulator (toWord (in_mem_read_3_val w)) (toWord (in_mem_read_2_val w)) -
        Isa.mul64s (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))).extractLsb' 32
          32) := by
  change w.v13 = 0 at ib
  change w.v14 = 0 at ic
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, constraints_12, constraints_13, ib, ic, sub_zero, mul_one,
    one_mul, zero_mul] at hw
  casesm* _ ∧ _
  have r0 : in_mem_read_0_val w = [w.v24, w.v25, w.v26, w.v27] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have r1 : in_mem_read_1_val w = [w.v29, w.v30, w.v31, w.v32] := by
    simp only [in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have xb : w.v91 = w.v89 := sub_eq_zero.mp fact!
  have xc : w.v92 = w.v90 := sub_eq_zero.mp fact!
  have hx : w.v91.val ≤ 1 := bit_val_le fact!
  have hy : w.v92.val ≤ 1 := bit_val_le fact!
  have mb := msb_value (e0 := w.v24) (e1 := w.v25) (e2 := w.v26) (e3 := w.v27) (m := w.v89) (r :=
    w.v1276)
    fact! fact! fact! fact! fact! fact! fact!
  have mc := msb_value (e0 := w.v29) (e1 := w.v30) (e2 := w.v31) (e3 := w.v32) (m := w.v90) (r :=
    w.v1277)
    fact! fact! fact! fact! fact! fact! fact!
  have product := long_product (b0 := w.v24) (b1 := w.v25) (b2 := w.v26) (b3 := w.v27) (c0 :=
    w.v29) (c1 := w.v30) (c2 := w.v31) (c3 := w.v32) (x := w.v91) (y := w.v92) (p0 := w.v81) (p1
    := w.v82) (p2 := w.v83) (p3 := w.v84) (p4 := w.v85) (p5 := w.v86) (p6 := w.v87) (p7 := w.v88)
    (k0 := w.v73) (k1 := w.v74) (k2 := w.v75) (k3 := w.v76) (k4 := w.v77) (k5 := w.v78) (k6 :=
    w.v79) (k7 := w.v80) fact! fact! fact! fact! fact! fact! fact! fact! hx hy fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact!
  have last {k : F} (e : w.v1263 - k * (k - 1) = 0 := by with_reducible assumption) :
      k * (k - 1) = 0 := (sub_eq_zero.mp e).symm.trans fact!
  have sum := wide_sum (m0 := w.v81) (m1 := w.v82) (m2 := w.v83) (m3 := w.v84) (m4 := w.v85) (m5
    := w.v86) (m6 := w.v87) (m7 := w.v88) (s0 := w.v56) (s1 := w.v57) (s2 := w.v58) (s3 := w.v59)
    (s4 := w.v52) (s5 := w.v53) (s6 := w.v54) (s7 := w.v55) (a0 := w.v44) (a1 := w.v45) (a2 :=
    w.v46) (a3 := w.v47) (a4 := w.v48) (a5 := w.v49) (a6 := w.v50) (a7 := w.v51) fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! last rfl rfl rfl
    rfl rfl rfl rfl rfl
  have q52 : w.v52 = w.v64 := sub_eq_zero.mp fact!
  have q53 : w.v53 = w.v65 := sub_eq_zero.mp fact!
  have q54 : w.v54 = w.v66 := sub_eq_zero.mp fact!
  have q55 : w.v55 = w.v67 := sub_eq_zero.mp fact!
  have q56 : w.v56 = w.v36 := sub_eq_zero.mp fact!
  have q57 : w.v57 = w.v37 := sub_eq_zero.mp fact!
  have q58 : w.v58 = w.v38 := sub_eq_zero.mp fact!
  have q59 : w.v59 = w.v39 := sub_eq_zero.mp fact!
  have q40 : w.v40 = w.v15 := sub_eq_zero.mp fact!
  have q41 : w.v41 = w.v16 := sub_eq_zero.mp fact!
  have q42 : w.v42 = w.v17 := sub_eq_zero.mp fact!
  have q43 : w.v43 = w.v18 := sub_eq_zero.mp fact!
  have q60 : w.v60 = w.v48 := sub_eq_zero.mp fact!
  have q61 : w.v61 = w.v49 := sub_eq_zero.mp fact!
  have q62 : w.v62 = w.v50 := sub_eq_zero.mp fact!
  have q63 : w.v63 = w.v51 := sub_eq_zero.mp fact!
  rw [xb, xc, mb, mc, ← toNat_word (a := w.v24) (b := w.v25) (c := w.v26) (d := w.v27)
    fact! fact! fact! fact!, ← toNat_word (a := w.v29) (b := w.v30) (c := w.v31) (d := w.v32)
    fact! fact! fact! fact!,
    ← signed_words] at product
  have p44 : w.v44 = w.v15 := by rw [← q40]; exact (sub_eq_zero.mp fact!).symm
  have p45 : w.v45 = w.v16 := by rw [← q41]; exact (sub_eq_zero.mp fact!).symm
  have p46 : w.v46 = w.v17 := by rw [← q42]; exact (sub_eq_zero.mp fact!).symm
  have p47 : w.v47 = w.v18 := by rw [← q43]; exact (sub_eq_zero.mp fact!).symm
  rw [product, q52, q53, q54, q55,
    q56, q57, q58, q59, p44, p45, p46, p47, ← q60, ← q61, ← q62, ← q63,
    ← toNat_word (a := w.v15) (b := w.v16) (c := w.v17) (d := w.v18)
    fact! fact! fact! fact!, ← toNat_word (a := w.v60) (b := w.v61) (c := w.v62) (d := w.v63)
    fact! fact! fact! fact!,
    ← accumulator_value] at sum
  have low {a b c d : F} (h0 : a.val ≤ 255) (h1 : b.val ≤ 255) (h2 : c.val ≤ 255) (h3 : d.val ≤
    255) :
      num a b c d < 2 ^ 32 := by unfold num; omega
  have value : num w.v36 w.v37 w.v38 w.v39 + 2 ^ 32 * num w.v64 w.v65 w.v66 w.v67 =
      (accumulator (toWord [w.v60, w.v61, w.v62, w.v63]) (toWord [w.v15, w.v16, w.v17, w.v18]) -
        Isa.mul64s (toWord [w.v24, w.v25, w.v26, w.v27]) (toWord [w.v29, w.v30, w.v31,
          w.v32])).toNat := by
    rw [BitVec.toNat_sub]
    have h0 := low (a := w.v36) (b := w.v37) (c := w.v38) (d := w.v39)
      (q56 ▸ fact!) (q57 ▸ fact!) (q58 ▸ fact!) (q59 ▸ fact!)
    have h1 := low (a := w.v64) (b := w.v65) (c := w.v66) (d := w.v67)
      fact! fact! fact! fact!
    have h2 := (accumulator (toWord [w.v60, w.v61, w.v62, w.v63])
      (toWord [w.v15, w.v16, w.v17, w.v18])).isLt
    have h3 := (Isa.mul64s (toWord [w.v24, w.v25, w.v26, w.v27])
      (toWord [w.v29, w.v30, w.v31, w.v32])).isLt
    clear * - sum h0 h1 h2 h3
    omega
  have parts := halves (q56 ▸ fact!) (q57 ▸ fact!) (q58 ▸ fact!) (q59 ▸ fact!) fact! fact! fact!
    fact! value
  rw [r0, r1, show in_mem_read_2_val w = [w.v15, w.v16, w.v17, w.v18] from rfl,
    show in_mem_read_3_val w = [w.v60, w.v61, w.v62, w.v63] from rfl]
  refine ⟨gated_word (z := w.v12) fact! fact! fact! fact! fun hz => ?_, ?_⟩
  · change w.v12 = 0 at hz
    have result {x r : F} (e : (w.v12 - 1) * (r - x) = 0) : x = r := by
      rw [hz] at e
      linear_combination e
    rw [result (x := w.v19) (r := w.v36) fact!, result (x := w.v20) (r := w.v37) fact!,
      result (x := w.v21) (r := w.v38) fact!, result (x := w.v22) (r := w.v39) fact!]
    exact parts.1
  · rw [show out_mem_write_3_val w = [w.v64, w.v65, w.v66, w.v67] from rfl]
    exact parts.2
end

section
open Chips.MiscInstrs.MiscInstrs_is_sext

set_option maxHeartbeats 1000000 in
/-- Every operand has a satisfying SEB row and a satisfying SEH row. -/
theorem sext_exists (b : Isa.W) (half zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 1 ∧
      in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (in_program_op_c w) (if half then 1 else 0) ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else
        Isa.alu Isa.Opc.SEXT b (if half then 1 else 0)) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  have row : ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 1 ∧
      in_program_op_a_0 w = flag zero ∧ in_mem_read_0_val w = [x0, x1, x2, x3] ∧
      in_program_op_c w = [flag half, 0, 0, 0] := by
    cases half
    · obtain ⟨r, m, _, hr, hm, er, _⟩ := maskWitness hx0
      replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
      have small : (m * 255).val ≤ 255 := by rcases bit hm with h | h <;> rw [h] <;> decide
      refine ⟨
        { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := 0, v6 := 0, v7 := 0, v8 := 0,
          v9 := 0, v10 := 0, v11 := 0, v12 := flag zero, v13 := 0, v14 := 1, v15 := 0, v16 := 0,
          v17 := 0, v18 := 0, v19 := limb zero x0, v20 := limb zero (m * 255),
          v21 := limb zero (m * 255), v22 := limb zero (m * 255), v23 := 0, v24 := x0, v25 := x1,
          v26 := x2, v27 := x3, v28 := 0, v29 := 0, v30 := 0, v31 := 0, v32 := 0, v33 := 0,
          v34 := 0, v35 := 4, v36 := x0, v37 := m * 255, v38 := m * 255, v39 := m * 255, v40 := 0,
          v41 := 0, v42 := 0, v43 := 0, v44 := m, v45 := x0, v46 := 0, v47 := 0, v48 := 0,
          v49 := 0, v50 := 0, v51 := 0, v52 := 0, v53 := 0, v54 := 0, v55 := 0, v56 := 0,
          v57 := 1, v58 := 0, v59 := 0, v81 := 0, v82 := 0, v83 := 0, v84 := 0, v85 := 0,
          v86 := 0, v87 := 0, v88 := 0, v89 := 0, v90 := 0, v91 := 0, v92 := 0, v93 := 0,
          v94 := 0, v95 := 0, v96 := 0, v97 := 0, v98 := 0, v99 := 0, v100 := 0, v101 := 0,
          v102 := 0, v103 := 0, v104 := 0, v105 := 0, v106 := 0, v107 := 0, v108 := 0, v109 := 0,
          v110 := 0, v111 := 0, v112 := 0, v113 := 0, v114 := 0, v115 := 0, v116 := 0, v117 := 0,
          v118 := 0, v119 := 0, v120 := 0, v122 := 0, v123 := 0, v124 := 0, v125 := 0, v126 := 0,
          v127 := 0, v128 := 0, v129 := 0, v130 := 0, v131 := 0, v132 := 0, v133 := 0, v134 := 0,
          v135 := 0, v136 := 0, v137 := 0, v138 := 0, v139 := 0, v140 := 0, v141 := 0, v142 := 0,
          v143 := 0, v144 := 0, v145 := 0, v146 := 0, v147 := 0, v148 := 0, v149 := 0, v150 := 0,
          v151 := 0, v152 := 0, v153 := 0, v154 := 0, v155 := 0, v156 := 0, v157 := 0, v158 := 0,
          v159 := 0, v160 := 0, v161 := 0, v162 := 0, v163 := 0, v164 := 0, v165 := 0, v166 := 0,
          v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171 := 0, v172 := 0, v173 := 0, v175 := 0,
          v176 := 0, v177 := 0, v178 := 0, v179 := 0, v180 := 0, v181 := 0, v182 := 0, v183 := 0,
          v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188 := 0, v189 := 0, v190 := 0, v191 := 0,
          v192 := 0, v193 := 0, v194 := 0, v195 := 0, v196 := 0, v197 := 0, v198 := 0, v199 := 0,
          v200 := 0, v201 := 0, v202 := 0, v203 := 0, v204 := 0, v205 := 0, v206 := 0, v207 := 0,
          v208 := 0, v209 := 0, v210 := 0, v211 := 0, v212 := 0, v213 := 0, v214 := 0, v215 := 0,
          v216 := 0, v217 := 0, v218 := 0, v219 := 0, v220 := 0, v221 := 0, v222 := 0, v223 := 0,
          v224 := 0, v225 := 0, v226 := 0, v228 := 0, v229 := 0, v230 := 0, v231 := 0, v232 := 0,
          v233 := 0, v234 := 0, v235 := 0, v236 := 0, v237 := 0, v238 := 0, v239 := 0, v240 := 0,
          v241 := 0, v242 := 0, v243 := 0, v244 := 0, v245 := 0, v246 := 0, v247 := 0, v248 := 0,
          v249 := 0, v250 := 0, v251 := 0, v252 := 0, v253 := 0, v254 := 0, v255 := 0, v256 := 0,
          v257 := 0, v258 := 0, v259 := 0, v260 := 0, v261 := 0, v262 := 0, v263 := 0, v264 := 0,
          v265 := 0, v266 := 0, v267 := 0, v268 := 0, v269 := 0, v270 := 0, v271 := 0, v272 := 0,
          v273 := 0, v274 := 0, v275 := 0, v276 := 0, v277 := 0, v278 := 0, v279 := 0, v280 := 0,
          v281 := 0, v282 := 0, v283 := 0, v284 := 0, v285 := 0, v286 := 0, v287 := 0, v288 := 0,
          v289 := 0, v290 := 0, v291 := 0, v292 := 0, v293 := 0, v294 := 0, v295 := 0, v296 := 0,
          v297 := 0, v298 := 0, v299 := 0, v300 := 0, v301 := 0, v302 := 0, v303 := 0, v304 := 0,
          v305 := 0, v306 := 0, v307 := 0, v308 := 0, v309 := 0, v310 := 0, v311 := 0, v312 := 0,
          v314 := 0, v315 := 0, v316 := 0, v317 := 0, v318 := 0, v319 := 0, v320 := 0, v321 := 0,
          v322 := 0, v323 := 0, v324 := 0, v325 := 0, v326 := 0, v327 := 0, v328 := 0, v329 := 0,
          v330 := 0, v331 := 0, v332 := 0, v333 := 0, v334 := 0, v335 := 0, v336 := 0, v337 := 0,
          v338 := 0, v339 := 0, v340 := 0, v341 := 0, v342 := 0, v343 := 0, v344 := 0, v345 := 0,
          v346 := 0, v347 := 0, v348 := 0, v349 := 0, v350 := 0, v351 := 0, v352 := 0, v353 := 0,
          v354 := 0, v355 := 0, v356 := 0, v357 := 0, v358 := 0, v359 := 0, v360 := 0, v361 := 0,
          v362 := 0, v363 := 0, v364 := 0, v365 := 0, v366 := 0, v367 := 0, v368 := 0, v369 := 0,
          v370 := 0, v371 := 0, v372 := 0, v373 := 0, v374 := 0, v375 := 0, v376 := 0, v377 := 0,
          v378 := 0, v379 := 0, v380 := 0, v381 := 0, v382 := 0, v383 := 0, v384 := 0, v385 := 0,
          v386 := 0, v387 := 0, v388 := 0, v389 := 0, v390 := 0, v391 := 0, v392 := 0, v393 := 0,
          v394 := 0, v396 := 0, v397 := 0, v398 := 0, v399 := 0, v400 := 0, v401 := 0, v402 := 0,
          v403 := 0, v404 := 0, v405 := 0, v406 := 0, v407 := 0, v408 := 0, v409 := 0, v410 := 0,
          v411 := 0, v412 := 0, v413 := 0, v414 := 0, v415 := 0, v416 := 0, v417 := 0, v418 := 0,
          v419 := 0,
          v1107 := (((0 + ((0 + ((0 + ((0 + ((0 + ((0 + (((1 - x0) + ((0 - m) * (256⁻¹))) *
            (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹)) * (((0
            + ((0 + ((0 + ((0 + ((0 + ((0 + (((1 - x0) + ((0 - m) * (256⁻¹))) * (256⁻¹))) *
            (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹)) - 1)),
          v1108 := 2, v1109 := x0, v1110 := x1, v1111 := x2, v1112 := x3, v1113 := 0, v1114 := 0,
          v1115 := 0, v1116 := 0, v1117 := 0, v1118 := 5, v1119 := 8, v1120 := r, v1121 := 2,
          v1122 := x0, v1123 := x1, v1124 := x2, v1125 := x3, v1126 := 0, v1127 := 0, v1128 := 0,
          v1129 := 0, v1130 := 0, v1131 := 0 }, ?_, rfl, rfl, rfl, rfl, rfl⟩
      simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
        constraints_10, constraints_11, sub_zero, mul_one, zero_mul, mul_zero, sub_self,
        add_zero, zero_add, true_and]
      repeat' apply And.intro
      all_goals first
        | with_reducible first
          | assumption | exact zero_byte | exact limb_le fact! | exact result_gate _ _ |
            exact flag_limb _ _
        | decide
    · obtain ⟨r, m, _, hr, hm, er, _⟩ := maskWitness hx1
      replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
      have small : (m * 255).val ≤ 255 := by rcases bit hm with h | h <;> rw [h] <;> decide
      refine ⟨
        { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := 0, v6 := 0, v7 := 0, v8 := 1,
          v9 := 0, v10 := 0, v11 := 0, v12 := flag zero, v13 := 0, v14 := 1, v15 := 0, v16 := 0,
          v17 := 0, v18 := 0, v19 := limb zero x0, v20 := limb zero x1,
          v21 := limb zero (m * 255), v22 := limb zero (m * 255), v23 := 0, v24 := x0, v25 := x1,
          v26 := x2, v27 := x3, v28 := 0, v29 := 1, v30 := 0, v31 := 0, v32 := 0, v33 := 0,
          v34 := 0, v35 := 4, v36 := x0, v37 := x1, v38 := m * 255, v39 := m * 255, v40 := 0,
          v41 := 0, v42 := 0, v43 := 0, v44 := m, v45 := x1, v46 := 0, v47 := 0, v48 := 0,
          v49 := 0, v50 := 0, v51 := 0, v52 := 0, v53 := 0, v54 := 0, v55 := 0, v56 := 0,
          v57 := 0, v58 := 1, v59 := 0, v81 := 0, v82 := 0, v83 := 0, v84 := 0, v85 := 0,
          v86 := 0, v87 := 0, v88 := 0, v89 := 0, v90 := 0, v91 := 0, v92 := 0, v93 := 0,
          v94 := 0, v95 := 0, v96 := 0, v97 := 0, v98 := 0, v99 := 0, v100 := 0, v101 := 0,
          v102 := 0, v103 := 0, v104 := 0, v105 := 0, v106 := 0, v107 := 0, v108 := 0, v109 := 0,
          v110 := 0, v111 := 0, v112 := 0, v113 := 0, v114 := 0, v115 := 0, v116 := 0, v117 := 0,
          v118 := 0, v119 := 0, v120 := 0, v122 := 0, v123 := 0, v124 := 0, v125 := 0, v126 := 0,
          v127 := 0, v128 := 0, v129 := 0, v130 := 0, v131 := 0, v132 := 0, v133 := 0, v134 := 0,
          v135 := 0, v136 := 0, v137 := 0, v138 := 0, v139 := 0, v140 := 0, v141 := 0, v142 := 0,
          v143 := 0, v144 := 0, v145 := 0, v146 := 0, v147 := 0, v148 := 0, v149 := 0, v150 := 0,
          v151 := 0, v152 := 0, v153 := 0, v154 := 0, v155 := 0, v156 := 0, v157 := 0, v158 := 0,
          v159 := 0, v160 := 0, v161 := 0, v162 := 0, v163 := 0, v164 := 0, v165 := 0, v166 := 0,
          v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171 := 0, v172 := 0, v173 := 0, v175 := 0,
          v176 := 0, v177 := 0, v178 := 0, v179 := 0, v180 := 0, v181 := 0, v182 := 0, v183 := 0,
          v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188 := 0, v189 := 0, v190 := 0, v191 := 0,
          v192 := 0, v193 := 0, v194 := 0, v195 := 0, v196 := 0, v197 := 0, v198 := 0, v199 := 0,
          v200 := 0, v201 := 0, v202 := 0, v203 := 0, v204 := 0, v205 := 0, v206 := 0, v207 := 0,
          v208 := 0, v209 := 0, v210 := 0, v211 := 0, v212 := 0, v213 := 0, v214 := 0, v215 := 0,
          v216 := 0, v217 := 0, v218 := 0, v219 := 0, v220 := 0, v221 := 0, v222 := 0, v223 := 0,
          v224 := 0, v225 := 0, v226 := 0, v228 := 0, v229 := 0, v230 := 0, v231 := 0, v232 := 0,
          v233 := 0, v234 := 0, v235 := 0, v236 := 0, v237 := 0, v238 := 0, v239 := 0, v240 := 0,
          v241 := 0, v242 := 0, v243 := 0, v244 := 0, v245 := 0, v246 := 0, v247 := 0, v248 := 0,
          v249 := 0, v250 := 0, v251 := 0, v252 := 0, v253 := 0, v254 := 0, v255 := 0, v256 := 0,
          v257 := 0, v258 := 0, v259 := 0, v260 := 0, v261 := 0, v262 := 0, v263 := 0, v264 := 0,
          v265 := 0, v266 := 0, v267 := 0, v268 := 0, v269 := 0, v270 := 0, v271 := 0, v272 := 0,
          v273 := 0, v274 := 0, v275 := 0, v276 := 0, v277 := 0, v278 := 0, v279 := 0, v280 := 0,
          v281 := 0, v282 := 0, v283 := 0, v284 := 0, v285 := 0, v286 := 0, v287 := 0, v288 := 0,
          v289 := 0, v290 := 0, v291 := 0, v292 := 0, v293 := 0, v294 := 0, v295 := 0, v296 := 0,
          v297 := 0, v298 := 0, v299 := 0, v300 := 0, v301 := 0, v302 := 0, v303 := 0, v304 := 0,
          v305 := 0, v306 := 0, v307 := 0, v308 := 0, v309 := 0, v310 := 0, v311 := 0, v312 := 0,
          v314 := 0, v315 := 0, v316 := 0, v317 := 0, v318 := 0, v319 := 0, v320 := 0, v321 := 0,
          v322 := 0, v323 := 0, v324 := 0, v325 := 0, v326 := 0, v327 := 0, v328 := 0, v329 := 0,
          v330 := 0, v331 := 0, v332 := 0, v333 := 0, v334 := 0, v335 := 0, v336 := 0, v337 := 0,
          v338 := 0, v339 := 0, v340 := 0, v341 := 0, v342 := 0, v343 := 0, v344 := 0, v345 := 0,
          v346 := 0, v347 := 0, v348 := 0, v349 := 0, v350 := 0, v351 := 0, v352 := 0, v353 := 0,
          v354 := 0, v355 := 0, v356 := 0, v357 := 0, v358 := 0, v359 := 0, v360 := 0, v361 := 0,
          v362 := 0, v363 := 0, v364 := 0, v365 := 0, v366 := 0, v367 := 0, v368 := 0, v369 := 0,
          v370 := 0, v371 := 0, v372 := 0, v373 := 0, v374 := 0, v375 := 0, v376 := 0, v377 := 0,
          v378 := 0, v379 := 0, v380 := 0, v381 := 0, v382 := 0, v383 := 0, v384 := 0, v385 := 0,
          v386 := 0, v387 := 0, v388 := 0, v389 := 0, v390 := 0, v391 := 0, v392 := 0, v393 := 0,
          v394 := 0, v396 := 0, v397 := 0, v398 := 0, v399 := 0, v400 := 0, v401 := 0, v402 := 0,
          v403 := 0, v404 := 0, v405 := 0, v406 := 0, v407 := 0, v408 := 0, v409 := 0, v410 := 0,
          v411 := 0, v412 := 0, v413 := 0, v414 := 0, v415 := 0, v416 := 0, v417 := 0, v418 := 0,
          v419 := 0,
          v1107 := (((0 + ((0 + ((0 + ((0 + ((0 + ((1 + (((0 - x1) + ((0 - m) * (256⁻¹))) *
            (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹)) * (((0
            + ((0 + ((0 + ((0 + ((0 + ((1 + (((0 - x1) + ((0 - m) * (256⁻¹))) * (256⁻¹))) *
            (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹)) - 1)),
          v1108 := 2, v1109 := x0, v1110 := x1, v1111 := x2, v1112 := x3, v1113 := 0, v1114 := 0,
          v1115 := 0, v1116 := 0, v1117 := 0, v1118 := 5, v1119 := 8, v1120 := r, v1121 := 2,
          v1122 := x0, v1123 := x1, v1124 := x2, v1125 := x3, v1126 := 0, v1127 := 0, v1128 := 0,
          v1129 := 0, v1130 := 0, v1131 := 0 }, ?_, rfl, rfl, rfl, rfl, rfl⟩
      simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
        constraints_10, constraints_11, sub_zero, mul_one, zero_mul, mul_zero, sub_self,
        add_zero, zero_add, true_and]
      repeat' apply And.intro
      all_goals first
        | with_reducible first
          | assumption | exact zero_byte | exact limb_le fact! | exact result_gate _ _ |
            exact flag_limb _ _
        | decide
  obtain ⟨w, hw, ib, ic, hz, r0, r1⟩ := row
  have hc : Encodes (in_program_op_c w) (if half then 1 else 0) := by
    rw [r1]
    cases half
    · exact encodes_zero
    · exact encodes_limbs (by decide) zero_byte zero_byte zero_byte (by decide)
  have h := sext_computes_alu w hw ib ic (by rw [hc.2]; cases half <;> decide)
  rw [r0, hb.2, hc.2, hz] at h
  refine ⟨w, hw, ib, ic, hz, r0 ▸ hb, hc, ?_⟩
  cases zero <;> exact h
end

section
open Chips.MiscInstrs.MiscInstrs_is_teq

set_option maxHeartbeats 1000000 in
/-- Every pair of unequal operands has a satisfying TEQ row. Register zero holds zero. -/
theorem teq_exists (a b : Isa.W) (h : a ≠ b) (zero : Bool) (ha0 : zero = true → a = 0) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_2_val w) a ∧ Encodes (in_mem_read_0_val w) b := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, ha⟩ := limbs a
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds ha
  obtain ⟨i0, f0, t0, b0, z0, v0⟩ := test_witness (y0 - x0)
  obtain ⟨i1, f1, t1, b1, z1, v1⟩ := test_witness (y1 - x1)
  obtain ⟨i2, f2, t2, b2, z2, v2⟩ := test_witness (y2 - x2)
  obtain ⟨i3, f3, t3, b3, z3, v3⟩ := test_witness (y3 - x3)
  have bitmul {a b : F} (ha : a * (a - 1) = 0) (hb : b * (b - 1) = 0) :
      a * b * (a * b - 1) = 0 := by
    rcases bit ha with rfl | rfl <;> rcases bit hb with rfl | rfl <;> decide
  have b01 := bitmul b0 b1
  have b23 := bitmul b2 b3
  have differ : 0 - f0 * f1 * (f2 * f3) = 0 := by
    rw [all_flags v0 v1 v2 v3 (sub_self _) (sub_self _) (sub_self _), ite_eq_right, sub_self]
    intro e
    apply h
    rw [← ha.2, ← hb.2]
    exact (word_const hy0 hy1 hy2 hy3 hx0 hx1 hx2 hx3).mpr e
  have g : flag zero * y0 = 0 ∧ flag zero * y1 = 0 ∧ flag zero * y2 = 0 ∧ flag zero * y3 = 0 := by
    cases zero
    · simp [flag]
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs (ha0 rfl ▸ ha)
      simp
  obtain ⟨g0, g1, g2, g3⟩ := g
  refine ⟨
    { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := 0, v6 := 0, v7 := 0, v8 := 0, v9 := 0,
      v10 := 0, v11 := 0, v12 := flag zero, v13 := 0, v14 := 1, v15 := y0, v16 := y1, v17 := y2,
      v18 := y3, v19 := y0, v20 := y1, v21 := y2, v22 := y3, v23 := 0, v24 := x0, v25 := x1,
      v26 := x2, v27 := x3, v28 := 0, v29 := 0, v30 := 0, v31 := 0, v32 := 0, v33 := 0, v34 := 0,
      v35 := 4, v36 := y0, v37 := y1, v38 := y2, v39 := y3, v40 := 0, v41 := 0, v42 := 0,
      v43 := 0, v44 := 0, v45 := 0, v46 := i0, v47 := f0, v48 := i1, v49 := f1, v50 := i2,
      v51 := f2, v52 := i3, v53 := f3, v54 := f0 * f1, v55 := f2 * f3, v56 := 0, v57 := 0,
      v58 := 0, v59 := 0, v81 := 0, v82 := 0, v83 := 0, v84 := 0, v85 := 0, v86 := 0, v87 := 0,
      v88 := 0, v89 := 0, v90 := 0, v91 := 0, v92 := 0, v93 := 0, v94 := 0, v95 := 0, v96 := 0,
      v97 := 0, v98 := 0, v99 := 0, v100 := 0, v101 := 0, v102 := 0, v103 := 0, v104 := 0,
      v105 := 0, v106 := 0, v107 := 0, v108 := 0, v109 := 0, v110 := 0, v111 := 0, v112 := 0,
      v113 := 0, v114 := 0, v115 := 0, v116 := 0, v117 := 0, v118 := 0, v119 := 0, v120 := 0,
      v122 := 0, v123 := 0, v124 := 0, v125 := 0, v126 := 0, v127 := 0, v128 := 0, v129 := 0,
      v130 := 0, v131 := 0, v132 := 0, v133 := 0, v134 := 0, v135 := 0, v136 := 0, v137 := 0,
      v138 := 0, v139 := 0, v140 := 0, v141 := 0, v142 := 0, v143 := 0, v144 := 0, v145 := 0,
      v146 := 0, v147 := 0, v148 := 0, v149 := 0, v150 := 0, v151 := 0, v152 := 0, v153 := 0,
      v154 := 0, v155 := 0, v156 := 0, v157 := 0, v158 := 0, v159 := 0, v160 := 0, v161 := 0,
      v162 := 0, v163 := 0, v164 := 0, v165 := 0, v166 := 0, v167 := 0, v168 := 0, v169 := 0,
      v170 := 0, v171 := 0, v172 := 0, v173 := 0, v175 := 0, v176 := 0, v177 := 0, v178 := 0,
      v179 := 0, v180 := 0, v181 := 0, v182 := 0, v183 := 0, v184 := 0, v185 := 0, v186 := 0,
      v187 := 0, v188 := 0, v189 := 0, v190 := 0, v191 := 0, v192 := 0, v193 := 0, v194 := 0,
      v195 := 0, v196 := 0, v197 := 0, v198 := 0, v199 := 0, v200 := 0, v201 := 0, v202 := 0,
      v203 := 0, v204 := 0, v205 := 0, v206 := 0, v207 := 0, v208 := 0, v209 := 0, v210 := 0,
      v211 := 0, v212 := 0, v213 := 0, v214 := 0, v215 := 0, v216 := 0, v217 := 0, v218 := 0,
      v219 := 0, v220 := 0, v221 := 0, v222 := 0, v223 := 0, v224 := 0, v225 := 0, v226 := 0,
      v228 := 0, v229 := 0, v230 := 0, v231 := 0, v232 := 0, v233 := 0, v234 := 0, v235 := 0,
      v236 := 0, v237 := 0, v238 := 0, v239 := 0, v240 := 0, v241 := 0, v242 := 0, v243 := 0,
      v244 := 0, v245 := 0, v246 := 0, v247 := 0, v248 := 0, v249 := 0, v250 := 0, v251 := 0,
      v252 := 0, v253 := 0, v254 := 0, v255 := 0, v256 := 0, v257 := 0, v258 := 0, v259 := 0,
      v260 := 0, v261 := 0, v262 := 0, v263 := 0, v264 := 0, v265 := 0, v266 := 0, v267 := 0,
      v268 := 0, v269 := 0, v270 := 0, v271 := 0, v272 := 0, v273 := 0, v274 := 0, v275 := 0,
      v276 := 0, v277 := 0, v278 := 0, v279 := 0, v280 := 0, v281 := 0, v282 := 0, v283 := 0,
      v284 := 0, v285 := 0, v286 := 0, v287 := 0, v288 := 0, v289 := 0, v290 := 0, v291 := 0,
      v292 := 0, v293 := 0, v294 := 0, v295 := 0, v296 := 0, v297 := 0, v298 := 0, v299 := 0,
      v300 := 0, v301 := 0, v302 := 0, v303 := 0, v304 := 0, v305 := 0, v306 := 0, v307 := 0,
      v308 := 0, v309 := 0, v310 := 0, v311 := 0, v312 := 0, v314 := 0, v315 := 0, v316 := 0,
      v317 := 0, v318 := 0, v319 := 0, v320 := 0, v321 := 0, v322 := 0, v323 := 0, v324 := 0,
      v325 := 0, v326 := 0, v327 := 0, v328 := 0, v329 := 0, v330 := 0, v331 := 0, v332 := 0,
      v333 := 0, v334 := 0, v335 := 0, v336 := 0, v337 := 0, v338 := 0, v339 := 0, v340 := 0,
      v341 := 0, v342 := 0, v343 := 0, v344 := 0, v345 := 0, v346 := 0, v347 := 0, v348 := 0,
      v349 := 0, v350 := 0, v351 := 0, v352 := 0, v353 := 0, v354 := 0, v355 := 0, v356 := 0,
      v357 := 0, v358 := 0, v359 := 0, v360 := 0, v361 := 0, v362 := 0, v363 := 0, v364 := 0,
      v365 := 0, v366 := 0, v367 := 0, v368 := 0, v369 := 0, v370 := 0, v371 := 0, v372 := 0,
      v373 := 0, v374 := 0, v375 := 0, v376 := 0, v377 := 0, v378 := 0, v379 := 0, v380 := 0,
      v381 := 0, v382 := 0, v383 := 0, v384 := 0, v385 := 0, v386 := 0, v387 := 0, v388 := 0,
      v389 := 0, v390 := 0, v391 := 0, v392 := 0, v393 := 0, v394 := 0, v396 := 0, v397 := 0,
      v398 := 0, v399 := 0, v400 := 0, v401 := 0, v402 := 0, v403 := 0, v404 := 0, v405 := 0,
      v406 := 0, v407 := 0, v408 := 0, v409 := 0, v410 := 0, v411 := 0, v412 := 0, v413 := 0,
      v414 := 0, v415 := 0, v416 := 0, v417 := 0, v418 := 0, v419 := 0,
      v1289 := (((((0 + (f2 * f3)) - f2) + ((((0 + (f0 * f1)) - i2) + (((f3 - f1) + (((i3 - i1) +
        (((0 - f0) + (((0 - i0) + 0) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) *
        (256⁻¹)) * (((((0 + (f2 * f3)) - f2) + ((((0 + (f0 * f1)) - i2) + (((f3 - f1) + (((i3 - i1)
        + (((0 - f0) + (((0 - i0) + 0) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹)))
        * (256⁻¹)) - 1)),
      v1290 := 2, v1291 := x0, v1292 := x1, v1293 := x2, v1294 := x3, v1295 := 0, v1296 := 0,
      v1297 := 0, v1298 := 0, v1299 := 0, v1300 := 5, v1301 := 8, v1302 := 2, v1303 := x0,
      v1304 := x1, v1305 := x2, v1306 := x3, v1307 := 0, v1308 := 0, v1309 := 0, v1310 := 0,
      v1311 := 0, v1312 := 0 }, ?_, rfl, rfl, ha, hb⟩
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
    constraints_10, constraints_11, sub_zero, mul_one, zero_mul, mul_zero, sub_self, add_zero,
    zero_add, true_and]
  repeat' apply And.intro
  all_goals first
    | with_reducible first
      | assumption | exact zero_byte
    | decide
end

/-- The byte carries of an exact 64-bit sum are bits. -/
theorem wide_witness {m0 m1 m2 m3 m4 m5 m6 m7 s0 s1 s2 s3 s4 s5 s6 s7 a0 a1 a2 a3 a4 a5 a6 a7 : F}
    {k : ℕ}
    (hm0 : m0.val ≤ 255) (hm1 : m1.val ≤ 255) (hm2 : m2.val ≤ 255) (hm3 : m3.val ≤ 255) (hm4 :
      m4.val ≤ 255) (hm5 : m5.val ≤ 255) (hm6 : m6.val ≤ 255) (hm7 : m7.val ≤ 255) (hs0 : s0.val ≤
      255) (hs1 : s1.val ≤ 255) (hs2 : s2.val ≤ 255) (hs3 : s3.val ≤ 255) (hs4 : s4.val ≤ 255)
      (hs5 : s5.val ≤ 255) (hs6 : s6.val ≤ 255) (hs7 : s7.val ≤ 255) (ha0 : a0.val ≤ 255) (ha1 :
      a1.val ≤ 255) (ha2 : a2.val ≤ 255) (ha3 : a3.val ≤ 255) (ha4 : a4.val ≤ 255) (ha5 : a5.val ≤
      255) (ha6 : a6.val ≤ 255) (ha7 : a7.val ≤ 255)
    (h : num m0 m1 m2 m3 + 2 ^ 32 * num m4 m5 m6 m7 + (num s0 s1 s2 s3 + 2 ^ 32 * num s4 s5 s6 s7) =
      num a0 a1 a2 a3 + 2 ^ 32 * num a4 a5 a6 a7 + 2 ^ 64 * k) :
    let c0 := (m0 + s0 - a0) * (256 : F)⁻¹
    let c1 := (m1 + s1 - a1 + c0) * (256 : F)⁻¹
    let c2 := (m2 + s2 - a2 + c1) * (256 : F)⁻¹
    let c3 := (m3 + s3 - a3 + c2) * (256 : F)⁻¹
    let c4 := (m4 + s4 - a4 + c3) * (256 : F)⁻¹
    let c5 := (m5 + s5 - a5 + c4) * (256 : F)⁻¹
    let c6 := (m6 + s6 - a6 + c5) * (256 : F)⁻¹
    let c7 := (m7 + s7 - a7 + c6) * (256 : F)⁻¹
    c0 * (c0 - 1) = 0 ∧ c1 * (c1 - 1) = 0 ∧ c2 * (c2 - 1) = 0 ∧ c3 * (c3 - 1) = 0 ∧ c4 * (c4 - 1)
      = 0 ∧ c5 * (c5 - 1) = 0 ∧ c6 * (c6 - 1) = 0 ∧ c7 * (c7 - 1) = 0 := by
  have step (m s a i : F) (n A B : ℕ) (hm : m.val ≤ 255) (hs : s.val ≤ 255) (ha : a.val ≤ 255)
      (hn : n ≤ 1) (hi : i = (n : F))
      (h : m.val + s.val + n + 256 * A = a.val + 256 * B) :
      ∃ q : ℕ, q ≤ 1 ∧ (m + s - a + i) * (256 : F)⁻¹ = (q : F) ∧ q + A = B := by
    refine ⟨(m.val + s.val + n) / 256, by omega, ?_, by omega⟩
    apply (mul_inv_eq_iff_eq_mul₀ c256_ne).mpr
    have e : m.val + s.val + n = a.val + (m.val + s.val + n) / 256 * 256 := by omega
    have := congrArg (fun n : ℕ => (n : F)) e
    push_cast [ZMod.natCast_zmod_val] at this
    rw [hi]
    linear_combination this
  have isbit {c : F} {q : ℕ} (hq : q ≤ 1) (e : c = (q : F)) : c * (c - 1) = 0 := by
    have : q = 0 ∨ q = 1 := by omega
    rcases this with h | h <;> rw [e, h] <;> simp
  simp only [num] at h
  obtain ⟨q0, l0, e0, g0⟩ := step m0 s0 a0 0 0 (m1.val + s1.val + 256 * (m2.val + s2.val + 256 *
    (m3.val + s3.val + 256 * (m4.val + s4.val + 256 * (m5.val + s5.val + 256 * (m6.val + s6.val +
    256 * (m7.val + s7.val + 256 * (0)))))))) (a1.val + 256 * (a2.val + 256 * (a3.val + 256 *
    (a4.val + 256 * (a5.val + 256 * (a6.val + 256 * (a7.val + 256 * (k)))))))) hm0 hs0 ha0 (by
    decide) Nat.cast_zero.symm (by omega)
  rw [add_zero] at e0
  clear h
  obtain ⟨q1, l1, e1, g1⟩ := step m1 s1 a1 _ q0 (m2.val + s2.val + 256 * (m3.val + s3.val + 256 *
    (m4.val + s4.val + 256 * (m5.val + s5.val + 256 * (m6.val + s6.val + 256 * (m7.val + s7.val +
    256 * (0))))))) (a2.val + 256 * (a3.val + 256 * (a4.val + 256 * (a5.val + 256 * (a6.val + 256
    * (a7.val + 256 * (k))))))) hm1 hs1 ha1 l0 e0 (by omega)
  clear g0
  obtain ⟨q2, l2, e2, g2⟩ := step m2 s2 a2 _ q1 (m3.val + s3.val + 256 * (m4.val + s4.val + 256 *
    (m5.val + s5.val + 256 * (m6.val + s6.val + 256 * (m7.val + s7.val + 256 * (0)))))) (a3.val +
    256 * (a4.val + 256 * (a5.val + 256 * (a6.val + 256 * (a7.val + 256 * (k)))))) hm2 hs2 ha2 l1
    e1 (by omega)
  clear g1
  obtain ⟨q3, l3, e3, g3⟩ := step m3 s3 a3 _ q2 (m4.val + s4.val + 256 * (m5.val + s5.val + 256 *
    (m6.val + s6.val + 256 * (m7.val + s7.val + 256 * (0))))) (a4.val + 256 * (a5.val + 256 *
    (a6.val + 256 * (a7.val + 256 * (k))))) hm3 hs3 ha3 l2 e2 (by omega)
  clear g2
  obtain ⟨q4, l4, e4, g4⟩ := step m4 s4 a4 _ q3 (m5.val + s5.val + 256 * (m6.val + s6.val + 256 *
    (m7.val + s7.val + 256 * (0)))) (a5.val + 256 * (a6.val + 256 * (a7.val + 256 * (k)))) hm4 hs4
    ha4 l3 e3 (by omega)
  clear g3
  obtain ⟨q5, l5, e5, g5⟩ := step m5 s5 a5 _ q4 (m6.val + s6.val + 256 * (m7.val + s7.val + 256 *
    (0))) (a6.val + 256 * (a7.val + 256 * (k))) hm5 hs5 ha5 l4 e4 (by omega)
  clear g4
  obtain ⟨q6, l6, e6, g6⟩ := step m6 s6 a6 _ q5 (m7.val + s7.val + 256 * (0)) (a7.val + 256 * (k))
    hm6 hs6 ha6 l5 e5 (by omega)
  clear g5
  obtain ⟨q7, l7, e7, g7⟩ := step m7 s7 a7 _ q6 (0) (k) hm7 hs7 ha7 l6 e6 (by omega)
  clear g6
  exact ⟨isbit l0 e0, isbit l1 e1, isbit l2 e2, isbit l3 e3, isbit l4 e4, isbit l5 e5, isbit l6
    e6, isbit l7 e7⟩

section
open Chips.MiscInstrs.MiscInstrs_is_maddu

set_option maxHeartbeats 2000000 in
/-- All operands and accumulators have a satisfying MADDU row. -/
theorem maddu_exists (b c hi lo : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (in_mem_read_1_val w) c ∧ Encodes (in_mem_read_2_val w) lo ∧
      Encodes (in_mem_read_3_val w) hi ∧
      Encodes (out_mem_write_2_val w)
        (if zero then 0 else (accumulator hi lo + Isa.mul64u b c).extractLsb' 0 32) ∧
      Encodes (out_mem_write_3_val w) ((accumulator hi lo + Isa.mul64u b c).extractLsb' 32 32) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, hc⟩ := limbs c
  obtain ⟨h0, h1, h2, h3, hh⟩ := limbs hi
  obtain ⟨l0, l1, l2, l3, hl⟩ := limbs lo
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hc
  obtain ⟨hh0, hh1, hh2, hh3⟩ := bounds hh
  obtain ⟨hl0, hl1, hl2, hl3⟩ := bounds hl
  obtain ⟨u, s, _, hu, hs, eu, _⟩ := maskWitness hx3
  obtain ⟨v, t', _, hv, ht, ev, _⟩ := maskWitness hy3
  replace hu : u.val ≤ 127 := Nat.le_of_lt_succ hu
  replace hv : v.val ≤ 127 := Nat.le_of_lt_succ hv
  have row : ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = flag zero ∧ in_mem_read_0_val w = [x0, x1, x2, x3] ∧
      in_mem_read_1_val w = [y0, y1, y2, y3] ∧ in_mem_read_2_val w = [l0, l1, l2, l3] ∧
      in_mem_read_3_val w = [h0, h1, h2, h3] := by
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, bnd, prod⟩ :=
      product_witness (x := 0) (y := 0) hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
        zero_bit zero_bit
    obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩ := bnd
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := prod
    have product := long_product hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
      zero_bit zero_bit hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hk0 hk1 hk2 hk3 hk4 hk5
      hk6 hk7 d0 d1 d2 d3 d4 d5 d6 d7
    rw [ZMod.val_zero, mul_zero, mul_zero, add_zero, add_zero, ← toNat_word hx0 hx1 hx2 hx3,
      ← toNat_word hy0 hy1 hy2 hy3, hb.2, hc.2, ← unsigned_words] at product
    obtain ⟨n0, n1, n2, n3, hn⟩ := limbs ((accumulator hi lo + Isa.mul64u b c).extractLsb' 0 32)
    obtain ⟨t0, t1, t2, t3, hq⟩ := limbs ((accumulator hi lo + Isa.mul64u b c).extractLsb' 32 32)
    obtain ⟨hn0, hn1, hn2, hn3⟩ := bounds hn
    obtain ⟨ht0, ht1, ht2, ht3⟩ := bounds hq
    have acc : num l0 l1 l2 l3 + 2 ^ 32 * num h0 h1 h2 h3 = (accumulator hi lo).toNat := by
      rw [accumulator_value, ← hh.2, ← hl.2, toNat_word hh0 hh1 hh2 hh3, toNat_word hl0 hl1 hl2 hl3]
    have result : num n0 n1 n2 n3 + 2 ^ 32 * num t0 t1 t2 t3 = (accumulator hi lo + Isa.mul64u b
      c).toNat := by
      rw [← toNat_word hn0 hn1 hn2 hn3, ← toNat_word ht0 ht1 ht2 ht3, hn.2, hq.2,
        BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
        Nat.shiftRight_eq_div_pow]
      have := (accumulator hi lo + Isa.mul64u b c).isLt
      omega
    have total : ∃ k : ℕ, num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 +
        (num l0 l1 l2 l3 + 2 ^ 32 * num h0 h1 h2 h3) =
        num n0 n1 n2 n3 + 2 ^ 32 * num t0 t1 t2 t3 + 2 ^ 64 * k := by
      have h1 := (accumulator hi lo).isLt
      have h2 := (Isa.mul64u b c).isLt
      rw [product, acc, result, BitVec.toNat_add]
      refine ⟨((Isa.mul64u b c).toNat + (accumulator hi lo).toNat) / 2 ^ 64, ?_⟩
      omega
    obtain ⟨k, total⟩ := total
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := wide_witness hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
      hl0 hl1 hl2 hl3 hh0 hh1 hh2 hh3 hn0 hn1 hn2 hn3 ht0 ht1 ht2 ht3 total
    refine ⟨
      { v0 := 0, v1 := 0, v2 := 0, v3 := 32, v4 := 2, v5 := 0, v6 := 0, v7 := 0, v8 := 3, v9 := 0,
        v10 := 0, v11 := 0, v12 := flag zero, v13 := 0, v14 := 0, v15 := l0, v16 := l1, v17 := l2,
        v18 := l3, v19 := limb zero n0, v20 := limb zero n1, v21 := limb zero n2,
        v22 := limb zero n3, v23 := 0, v24 := x0, v25 := x1, v26 := x2, v27 := x3, v28 := 0,
        v29 := y0, v30 := y1, v31 := y2, v32 := y3, v33 := 0, v34 := 0, v35 := 4, v36 := n0,
        v37 := n1, v38 := n2, v39 := n3, v40 := l0, v41 := l1, v42 := l2, v43 := l3, v44 := n0,
        v45 := n1, v46 := n2, v47 := n3, v48 := t0, v49 := t1, v50 := t2, v51 := t3, v52 := h0,
        v53 := h1, v54 := h2, v55 := h3, v56 := l0, v57 := l1, v58 := l2, v59 := l3, v60 := h0,
        v61 := h1, v62 := h2, v63 := h3, v64 := t0, v65 := t1, v66 := t2, v67 := t3, v68 := 0,
        v69 := 0, v70 := 1, v71 := 3, v72 := 0, v73 := k0, v74 := k1, v75 := k2, v76 := k3,
        v77 := k4, v78 := k5, v79 := k6, v80 := k7, v81 := p0, v82 := p1, v83 := p2, v84 := p3,
        v85 := p4, v86 := p5, v87 := p6, v88 := p7, v89 := s, v90 := t', v91 := 0, v92 := 0,
        v93 := 0, v94 := 0, v95 := 0, v96 := 0, v97 := 0, v98 := 0, v99 := 0, v100 := 0,
        v101 := 0, v102 := 0, v103 := 0, v104 := 0, v105 := 0, v106 := 0, v107 := 0, v108 := 0,
        v109 := 0, v110 := 0, v111 := 0, v112 := 0, v113 := 0, v114 := 0, v115 := 0, v116 := 0,
        v117 := 0, v118 := 0, v119 := 0, v120 := 0, v122 := 0, v123 := 0, v124 := 0, v125 := 0,
        v126 := 0, v127 := 0, v128 := 0, v129 := 0, v130 := 0, v131 := 0, v132 := 0, v133 := 0,
        v134 := 0, v135 := 0, v136 := 0, v137 := 0, v138 := 0, v139 := 0, v140 := 0, v141 := 0,
        v142 := 0, v143 := 0, v144 := 0, v145 := 0, v146 := 0, v147 := 0, v148 := 0, v149 := 0,
        v150 := 0, v151 := 0, v152 := 0, v153 := 0, v154 := 0, v155 := 0, v156 := 0, v157 := 0,
        v158 := 0, v159 := 0, v160 := 0, v161 := 0, v162 := 0, v163 := 0, v164 := 0, v165 := 0,
        v166 := 0, v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171 := 0, v172 := 0, v173 := 0,
        v175 := 0, v176 := 0, v177 := 0, v178 := 0, v179 := 0, v180 := 0, v181 := 0, v182 := 0,
        v183 := 0, v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188 := 0, v189 := 0, v190 := 0,
        v191 := 0, v192 := 0, v193 := 0, v194 := 0, v195 := 0, v196 := 0, v197 := 0, v198 := 0,
        v199 := 0, v200 := 0, v201 := 0, v202 := 0, v203 := 0, v204 := 0, v205 := 0, v206 := 0,
        v207 := 0, v208 := 0, v209 := 0, v210 := 0, v211 := 0, v212 := 0, v213 := 0, v214 := 0,
        v215 := 0, v216 := 0, v217 := 0, v218 := 0, v219 := 0, v220 := 0, v221 := 0, v222 := 0,
        v223 := 0, v224 := 0, v225 := 0, v226 := 0, v228 := 0, v229 := 0, v230 := 0, v231 := 0,
        v232 := 0, v233 := 0, v234 := 0, v235 := 0, v236 := 0, v237 := 0, v238 := 0, v239 := 0,
        v240 := 0, v241 := 0, v242 := 0, v243 := 0, v244 := 0, v245 := 0, v246 := 0, v247 := 0,
        v248 := 0, v249 := 0, v250 := 0, v251 := 0, v252 := 0, v253 := 0, v254 := 0, v255 := 0,
        v256 := 0, v257 := 0, v258 := 0, v259 := 0, v260 := 0, v261 := 0, v262 := 0, v263 := 0,
        v264 := 0, v265 := 0, v266 := 0, v267 := 0, v268 := 0, v269 := 0, v270 := 0, v271 := 0,
        v272 := 0, v273 := 0, v274 := 0, v275 := 0, v276 := 0, v277 := 0, v278 := 0, v279 := 0,
        v280 := 0, v281 := 0, v282 := 0, v283 := 0, v284 := 0, v285 := 0, v286 := 0, v287 := 0,
        v288 := 0, v289 := 0, v290 := 0, v291 := 0, v292 := 0, v293 := 0, v294 := 0, v295 := 0,
        v296 := 0, v297 := 0, v298 := 0, v299 := 0, v300 := 0, v301 := 0, v302 := 0, v303 := 0,
        v304 := 0, v305 := 0, v306 := 0, v307 := 0, v308 := 0, v309 := 0, v310 := 0, v311 := 0,
        v312 := 0, v314 := 0, v315 := 0, v316 := 0, v317 := 0, v318 := 0, v319 := 0, v320 := 0,
        v321 := 0, v322 := 0, v323 := 0, v324 := 0, v325 := 0, v326 := 0, v327 := 0, v328 := 0,
        v329 := 0, v330 := 0, v331 := 0, v332 := 0, v333 := 0, v334 := 0, v335 := 0, v336 := 0,
        v337 := 0, v338 := 0, v339 := 0, v340 := 0, v341 := 0, v342 := 0, v343 := 0, v344 := 0,
        v345 := 0, v346 := 0, v347 := 0, v348 := 0, v349 := 0, v350 := 0, v351 := 0, v352 := 0,
        v353 := 0, v354 := 0, v355 := 0, v356 := 0, v357 := 0, v358 := 0, v359 := 0, v360 := 0,
        v361 := 0, v362 := 0, v363 := 0, v364 := 0, v365 := 0, v366 := 0, v367 := 0, v368 := 0,
        v369 := 0, v370 := 0, v371 := 0, v372 := 0, v373 := 0, v374 := 0, v375 := 0, v376 := 0,
        v377 := 0, v378 := 0, v379 := 0, v380 := 0, v381 := 0, v382 := 0, v383 := 0, v384 := 0,
        v385 := 0, v386 := 0, v387 := 0, v388 := 0, v389 := 0, v390 := 0, v391 := 0, v392 := 0,
        v393 := 0, v394 := 0, v396 := 0, v397 := 0, v398 := 0, v399 := 0, v400 := 0, v401 := 0,
        v402 := 0, v403 := 0, v404 := 0, v405 := 0, v406 := 0, v407 := 0, v408 := 0, v409 := 0,
        v410 := 0, v411 := 0, v412 := 0, v413 := 0, v414 := 0, v415 := 0, v416 := 0, v417 := 0,
        v418 := 0, v419 := 0, v1185 := 0, v1186 := 2, v1187 := x0, v1188 := x1, v1189 := x2,
        v1190 := x3, v1191 := 3, v1192 := y0, v1193 := y1, v1194 := y2, v1195 := y3, v1196 := 5,
        v1197 := 8, v1198 := u, v1199 := v, v1200 := 2, v1201 := x0, v1202 := x1, v1203 := x2,
        v1204 := x3, v1205 := 3, v1206 := y0, v1207 := y1, v1208 := y2, v1209 := y3, v1210 := 0 },
          ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear product acc result total
    simp only [sub_zero, zero_mul, mul_zero, add_zero] at d4 d5 d6 d7
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
      constraints_10, constraints_11, constraints_12, constraints_13, sub_zero, mul_one, one_mul,
      zero_mul, mul_zero, sub_self, add_zero, true_and, b7]
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact limb_le fact! | exact result_gate _ _ | exact flag_limb _ _
      | decide
  obtain ⟨w, hw, ib, ic, hz, r0, r1, r2, r3⟩ := row
  obtain ⟨h, h'⟩ := maddu_computes w hw ib ic
  rw [r0, r1, r2, r3, hb.2, hc.2, hh.2, hl.2] at h h'
  rw [hz] at h
  refine ⟨w, hw, ib, ic, hz, r0 ▸ hb, r1 ▸ hc, r2 ▸ hl, r3 ▸ hh, ?_, h'⟩
  cases zero <;> exact h
end

section
open Chips.MiscInstrs.MiscInstrs_is_madd

set_option maxHeartbeats 2000000 in
/-- All operands and accumulators have a satisfying MADD row. -/
theorem madd_exists (b c hi lo : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (in_mem_read_1_val w) c ∧ Encodes (in_mem_read_2_val w) lo ∧
      Encodes (in_mem_read_3_val w) hi ∧
      Encodes (out_mem_write_2_val w)
        (if zero then 0 else (accumulator hi lo + Isa.mul64s b c).extractLsb' 0 32) ∧
      Encodes (out_mem_write_3_val w) ((accumulator hi lo + Isa.mul64s b c).extractLsb' 32 32) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, hc⟩ := limbs c
  obtain ⟨h0, h1, h2, h3, hh⟩ := limbs hi
  obtain ⟨l0, l1, l2, l3, hl⟩ := limbs lo
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hc
  obtain ⟨hh0, hh1, hh2, hh3⟩ := bounds hh
  obtain ⟨hl0, hl1, hl2, hl3⟩ := bounds hl
  obtain ⟨u, s, _, hu, hs, eu, _⟩ := maskWitness hx3
  obtain ⟨v, t', _, hv, ht, ev, _⟩ := maskWitness hy3
  replace hu : u.val ≤ 127 := Nat.le_of_lt_succ hu
  replace hv : v.val ≤ 127 := Nat.le_of_lt_succ hv
  have row : ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = flag zero ∧ in_mem_read_0_val w = [x0, x1, x2, x3] ∧
      in_mem_read_1_val w = [y0, y1, y2, y3] ∧ in_mem_read_2_val w = [l0, l1, l2, l3] ∧
      in_mem_read_3_val w = [h0, h1, h2, h3] := by
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, bnd, prod⟩ :=
      product_witness (x := s) (y := t') hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
        (bit_val_le hs) (bit_val_le ht)
    obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩ := bnd
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := prod
    have product := long_product hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
      (bit_val_le hs) (bit_val_le ht) hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hk0 hk1 hk2 hk3 hk4 hk5
      hk6 hk7 d0 d1 d2 d3 d4 d5 d6 d7
    rw [msb_value hx0 hx1 hx2 hx3 hs hu eu, msb_value hy0 hy1 hy2 hy3 ht hv ev, ← toNat_word hx0
      hx1 hx2 hx3,
      ← toNat_word hy0 hy1 hy2 hy3, hb.2, hc.2, ← signed_words] at product
    obtain ⟨n0, n1, n2, n3, hn⟩ := limbs ((accumulator hi lo + Isa.mul64s b c).extractLsb' 0 32)
    obtain ⟨t0, t1, t2, t3, hq⟩ := limbs ((accumulator hi lo + Isa.mul64s b c).extractLsb' 32 32)
    obtain ⟨hn0, hn1, hn2, hn3⟩ := bounds hn
    obtain ⟨ht0, ht1, ht2, ht3⟩ := bounds hq
    have acc : num l0 l1 l2 l3 + 2 ^ 32 * num h0 h1 h2 h3 = (accumulator hi lo).toNat := by
      rw [accumulator_value, ← hh.2, ← hl.2, toNat_word hh0 hh1 hh2 hh3, toNat_word hl0 hl1 hl2 hl3]
    have result : num n0 n1 n2 n3 + 2 ^ 32 * num t0 t1 t2 t3 = (accumulator hi lo + Isa.mul64s b
      c).toNat := by
      rw [← toNat_word hn0 hn1 hn2 hn3, ← toNat_word ht0 ht1 ht2 ht3, hn.2, hq.2,
        BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
        Nat.shiftRight_eq_div_pow]
      have := (accumulator hi lo + Isa.mul64s b c).isLt
      omega
    have total : ∃ k : ℕ, num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 +
        (num l0 l1 l2 l3 + 2 ^ 32 * num h0 h1 h2 h3) =
        num n0 n1 n2 n3 + 2 ^ 32 * num t0 t1 t2 t3 + 2 ^ 64 * k := by
      have h1 := (accumulator hi lo).isLt
      have h2 := (Isa.mul64s b c).isLt
      rw [product, acc, result, BitVec.toNat_add]
      refine ⟨((Isa.mul64s b c).toNat + (accumulator hi lo).toNat) / 2 ^ 64, ?_⟩
      omega
    obtain ⟨k, total⟩ := total
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := wide_witness hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
      hl0 hl1 hl2 hl3 hh0 hh1 hh2 hh3 hn0 hn1 hn2 hn3 ht0 ht1 ht2 ht3 total
    refine ⟨
      { v0 := 0, v1 := 0, v2 := 0, v3 := 32, v4 := 2, v5 := 0, v6 := 0, v7 := 0, v8 := 3, v9 := 0,
        v10 := 0, v11 := 0, v12 := flag zero, v13 := 0, v14 := 0, v15 := l0, v16 := l1, v17 := l2,
        v18 := l3, v19 := limb zero n0, v20 := limb zero n1, v21 := limb zero n2,
        v22 := limb zero n3, v23 := 0, v24 := x0, v25 := x1, v26 := x2, v27 := x3, v28 := 0,
        v29 := y0, v30 := y1, v31 := y2, v32 := y3, v33 := 0, v34 := 0, v35 := 4, v36 := n0,
        v37 := n1, v38 := n2, v39 := n3, v40 := l0, v41 := l1, v42 := l2, v43 := l3, v44 := n0,
        v45 := n1, v46 := n2, v47 := n3, v48 := t0, v49 := t1, v50 := t2, v51 := t3, v52 := h0,
        v53 := h1, v54 := h2, v55 := h3, v56 := l0, v57 := l1, v58 := l2, v59 := l3, v60 := h0,
        v61 := h1, v62 := h2, v63 := h3, v64 := t0, v65 := t1, v66 := t2, v67 := t3, v68 := 0,
        v69 := 0, v70 := 1, v71 := 3, v72 := 0, v73 := k0, v74 := k1, v75 := k2, v76 := k3,
        v77 := k4, v78 := k5, v79 := k6, v80 := k7, v81 := p0, v82 := p1, v83 := p2, v84 := p3,
        v85 := p4, v86 := p5, v87 := p6, v88 := p7, v89 := s, v90 := t', v91 := s, v92 := t',
        v93 := 0, v94 := 0, v95 := 0, v96 := 0, v97 := 0, v98 := 0, v99 := 0, v100 := 0,
        v101 := 0, v102 := 0, v103 := 0, v104 := 0, v105 := 0, v106 := 0, v107 := 0, v108 := 0,
        v109 := 0, v110 := 0, v111 := 0, v112 := 0, v113 := 0, v114 := 0, v115 := 0, v116 := 0,
        v117 := 0, v118 := 0, v119 := 0, v120 := 0, v122 := 0, v123 := 0, v124 := 0, v125 := 0,
        v126 := 0, v127 := 0, v128 := 0, v129 := 0, v130 := 0, v131 := 0, v132 := 0, v133 := 0,
        v134 := 0, v135 := 0, v136 := 0, v137 := 0, v138 := 0, v139 := 0, v140 := 0, v141 := 0,
        v142 := 0, v143 := 0, v144 := 0, v145 := 0, v146 := 0, v147 := 0, v148 := 0, v149 := 0,
        v150 := 0, v151 := 0, v152 := 0, v153 := 0, v154 := 0, v155 := 0, v156 := 0, v157 := 0,
        v158 := 0, v159 := 0, v160 := 0, v161 := 0, v162 := 0, v163 := 0, v164 := 0, v165 := 0,
        v166 := 0, v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171 := 0, v172 := 0, v173 := 0,
        v175 := 0, v176 := 0, v177 := 0, v178 := 0, v179 := 0, v180 := 0, v181 := 0, v182 := 0,
        v183 := 0, v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188 := 0, v189 := 0, v190 := 0,
        v191 := 0, v192 := 0, v193 := 0, v194 := 0, v195 := 0, v196 := 0, v197 := 0, v198 := 0,
        v199 := 0, v200 := 0, v201 := 0, v202 := 0, v203 := 0, v204 := 0, v205 := 0, v206 := 0,
        v207 := 0, v208 := 0, v209 := 0, v210 := 0, v211 := 0, v212 := 0, v213 := 0, v214 := 0,
        v215 := 0, v216 := 0, v217 := 0, v218 := 0, v219 := 0, v220 := 0, v221 := 0, v222 := 0,
        v223 := 0, v224 := 0, v225 := 0, v226 := 0, v228 := 0, v229 := 0, v230 := 0, v231 := 0,
        v232 := 0, v233 := 0, v234 := 0, v235 := 0, v236 := 0, v237 := 0, v238 := 0, v239 := 0,
        v240 := 0, v241 := 0, v242 := 0, v243 := 0, v244 := 0, v245 := 0, v246 := 0, v247 := 0,
        v248 := 0, v249 := 0, v250 := 0, v251 := 0, v252 := 0, v253 := 0, v254 := 0, v255 := 0,
        v256 := 0, v257 := 0, v258 := 0, v259 := 0, v260 := 0, v261 := 0, v262 := 0, v263 := 0,
        v264 := 0, v265 := 0, v266 := 0, v267 := 0, v268 := 0, v269 := 0, v270 := 0, v271 := 0,
        v272 := 0, v273 := 0, v274 := 0, v275 := 0, v276 := 0, v277 := 0, v278 := 0, v279 := 0,
        v280 := 0, v281 := 0, v282 := 0, v283 := 0, v284 := 0, v285 := 0, v286 := 0, v287 := 0,
        v288 := 0, v289 := 0, v290 := 0, v291 := 0, v292 := 0, v293 := 0, v294 := 0, v295 := 0,
        v296 := 0, v297 := 0, v298 := 0, v299 := 0, v300 := 0, v301 := 0, v302 := 0, v303 := 0,
        v304 := 0, v305 := 0, v306 := 0, v307 := 0, v308 := 0, v309 := 0, v310 := 0, v311 := 0,
        v312 := 0, v314 := 0, v315 := 0, v316 := 0, v317 := 0, v318 := 0, v319 := 0, v320 := 0,
        v321 := 0, v322 := 0, v323 := 0, v324 := 0, v325 := 0, v326 := 0, v327 := 0, v328 := 0,
        v329 := 0, v330 := 0, v331 := 0, v332 := 0, v333 := 0, v334 := 0, v335 := 0, v336 := 0,
        v337 := 0, v338 := 0, v339 := 0, v340 := 0, v341 := 0, v342 := 0, v343 := 0, v344 := 0,
        v345 := 0, v346 := 0, v347 := 0, v348 := 0, v349 := 0, v350 := 0, v351 := 0, v352 := 0,
        v353 := 0, v354 := 0, v355 := 0, v356 := 0, v357 := 0, v358 := 0, v359 := 0, v360 := 0,
        v361 := 0, v362 := 0, v363 := 0, v364 := 0, v365 := 0, v366 := 0, v367 := 0, v368 := 0,
        v369 := 0, v370 := 0, v371 := 0, v372 := 0, v373 := 0, v374 := 0, v375 := 0, v376 := 0,
        v377 := 0, v378 := 0, v379 := 0, v380 := 0, v381 := 0, v382 := 0, v383 := 0, v384 := 0,
        v385 := 0, v386 := 0, v387 := 0, v388 := 0, v389 := 0, v390 := 0, v391 := 0, v392 := 0,
        v393 := 0, v394 := 0, v396 := 0, v397 := 0, v398 := 0, v399 := 0, v400 := 0, v401 := 0,
        v402 := 0, v403 := 0, v404 := 0, v405 := 0, v406 := 0, v407 := 0, v408 := 0, v409 := 0,
        v410 := 0, v411 := 0, v412 := 0, v413 := 0, v414 := 0, v415 := 0, v416 := 0, v417 := 0,
        v418 := 0, v419 := 0, v1237 := 0, v1238 := 2, v1239 := x0, v1240 := x1, v1241 := x2,
        v1242 := x3, v1243 := 3, v1244 := y0, v1245 := y1, v1246 := y2, v1247 := y3, v1248 := 5,
        v1249 := 8, v1250 := u, v1251 := v, v1252 := 2, v1253 := x0, v1254 := x1, v1255 := x2,
        v1256 := x3, v1257 := 3, v1258 := y0, v1259 := y1, v1260 := y2, v1261 := y3, v1262 := 0 },
          ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear product acc result total
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
      constraints_10, constraints_11, constraints_12, constraints_13, sub_zero, mul_one, one_mul,
      zero_mul, mul_zero, sub_self, add_zero, true_and, b7]
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact limb_le fact! | exact result_gate _ _ | exact flag_limb _ _
      | decide
  obtain ⟨w, hw, ib, ic, hz, r0, r1, r2, r3⟩ := row
  obtain ⟨h, h'⟩ := madd_computes w hw ib ic
  rw [r0, r1, r2, r3, hb.2, hc.2, hh.2, hl.2] at h h'
  rw [hz] at h
  refine ⟨w, hw, ib, ic, hz, r0 ▸ hb, r1 ▸ hc, r2 ▸ hl, r3 ▸ hh, ?_, h'⟩
  cases zero <;> exact h
end

section
open Chips.MiscInstrs.MiscInstrs_is_msubu

set_option maxHeartbeats 2000000 in
/-- All operands and accumulators have a satisfying MSUBU row. -/
theorem msubu_exists (b c hi lo : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (in_mem_read_1_val w) c ∧ Encodes (in_mem_read_2_val w) lo ∧
      Encodes (in_mem_read_3_val w) hi ∧
      Encodes (out_mem_write_2_val w)
        (if zero then 0 else (accumulator hi lo - Isa.mul64u b c).extractLsb' 0 32) ∧
      Encodes (out_mem_write_3_val w) ((accumulator hi lo - Isa.mul64u b c).extractLsb' 32 32) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, hc⟩ := limbs c
  obtain ⟨h0, h1, h2, h3, hh⟩ := limbs hi
  obtain ⟨l0, l1, l2, l3, hl⟩ := limbs lo
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hc
  obtain ⟨hh0, hh1, hh2, hh3⟩ := bounds hh
  obtain ⟨hl0, hl1, hl2, hl3⟩ := bounds hl
  obtain ⟨u, s, _, hu, hs, eu, _⟩ := maskWitness hx3
  obtain ⟨v, t', _, hv, ht, ev, _⟩ := maskWitness hy3
  replace hu : u.val ≤ 127 := Nat.le_of_lt_succ hu
  replace hv : v.val ≤ 127 := Nat.le_of_lt_succ hv
  have row : ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = flag zero ∧ in_mem_read_0_val w = [x0, x1, x2, x3] ∧
      in_mem_read_1_val w = [y0, y1, y2, y3] ∧ in_mem_read_2_val w = [l0, l1, l2, l3] ∧
      in_mem_read_3_val w = [h0, h1, h2, h3] := by
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, bnd, prod⟩ :=
      product_witness (x := 0) (y := 0) hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
        zero_bit zero_bit
    obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩ := bnd
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := prod
    have product := long_product hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
      zero_bit zero_bit hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hk0 hk1 hk2 hk3 hk4 hk5
      hk6 hk7 d0 d1 d2 d3 d4 d5 d6 d7
    rw [ZMod.val_zero, mul_zero, mul_zero, add_zero, add_zero, ← toNat_word hx0 hx1 hx2 hx3,
      ← toNat_word hy0 hy1 hy2 hy3, hb.2, hc.2, ← unsigned_words] at product
    obtain ⟨n0, n1, n2, n3, hn⟩ := limbs ((accumulator hi lo - Isa.mul64u b c).extractLsb' 0 32)
    obtain ⟨t0, t1, t2, t3, hq⟩ := limbs ((accumulator hi lo - Isa.mul64u b c).extractLsb' 32 32)
    obtain ⟨hn0, hn1, hn2, hn3⟩ := bounds hn
    obtain ⟨ht0, ht1, ht2, ht3⟩ := bounds hq
    have acc : num l0 l1 l2 l3 + 2 ^ 32 * num h0 h1 h2 h3 = (accumulator hi lo).toNat := by
      rw [accumulator_value, ← hh.2, ← hl.2, toNat_word hh0 hh1 hh2 hh3, toNat_word hl0 hl1 hl2 hl3]
    have result : num n0 n1 n2 n3 + 2 ^ 32 * num t0 t1 t2 t3 = (accumulator hi lo - Isa.mul64u b
      c).toNat := by
      rw [← toNat_word hn0 hn1 hn2 hn3, ← toNat_word ht0 ht1 ht2 ht3, hn.2, hq.2,
        BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
        Nat.shiftRight_eq_div_pow]
      have := (accumulator hi lo - Isa.mul64u b c).isLt
      omega
    have total : ∃ k : ℕ, num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 +
        (num n0 n1 n2 n3 + 2 ^ 32 * num t0 t1 t2 t3) =
        num l0 l1 l2 l3 + 2 ^ 32 * num h0 h1 h2 h3 + 2 ^ 64 * k := by
      have h1 := (accumulator hi lo).isLt
      have h2 := (Isa.mul64u b c).isLt
      rw [product, acc, result, BitVec.toNat_sub]
      refine ⟨((Isa.mul64u b c).toNat + (2 ^ 64 - (Isa.mul64u b c).toNat + (accumulator hi
        lo).toNat) % 2 ^ 64) / 2 ^ 64, ?_⟩
      omega
    obtain ⟨k, total⟩ := total
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := wide_witness hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
      hn0 hn1 hn2 hn3 ht0 ht1 ht2 ht3 hl0 hl1 hl2 hl3 hh0 hh1 hh2 hh3 total
    refine ⟨
      { v0 := 0, v1 := 0, v2 := 0, v3 := 32, v4 := 2, v5 := 0, v6 := 0, v7 := 0, v8 := 3, v9 := 0,
        v10 := 0, v11 := 0, v12 := flag zero, v13 := 0, v14 := 0, v15 := l0, v16 := l1, v17 := l2,
        v18 := l3, v19 := limb zero n0, v20 := limb zero n1, v21 := limb zero n2,
        v22 := limb zero n3, v23 := 0, v24 := x0, v25 := x1, v26 := x2, v27 := x3, v28 := 0,
        v29 := y0, v30 := y1, v31 := y2, v32 := y3, v33 := 0, v34 := 0, v35 := 4, v36 := n0,
        v37 := n1, v38 := n2, v39 := n3, v40 := l0, v41 := l1, v42 := l2, v43 := l3, v44 := l0,
        v45 := l1, v46 := l2, v47 := l3, v48 := h0, v49 := h1, v50 := h2, v51 := h3, v52 := t0,
        v53 := t1, v54 := t2, v55 := t3, v56 := n0, v57 := n1, v58 := n2, v59 := n3, v60 := h0,
        v61 := h1, v62 := h2, v63 := h3, v64 := t0, v65 := t1, v66 := t2, v67 := t3, v68 := 0,
        v69 := 0, v70 := 1, v71 := 3, v72 := 0, v73 := k0, v74 := k1, v75 := k2, v76 := k3,
        v77 := k4, v78 := k5, v79 := k6, v80 := k7, v81 := p0, v82 := p1, v83 := p2, v84 := p3,
        v85 := p4, v86 := p5, v87 := p6, v88 := p7, v89 := s, v90 := t', v91 := 0, v92 := 0,
        v93 := 0, v94 := 0, v95 := 0, v96 := 0, v97 := 0, v98 := 0, v99 := 0, v100 := 0,
        v101 := 0, v102 := 0, v103 := 0, v104 := 0, v105 := 0, v106 := 0, v107 := 0, v108 := 0,
        v109 := 0, v110 := 0, v111 := 0, v112 := 0, v113 := 0, v114 := 0, v115 := 0, v116 := 0,
        v117 := 0, v118 := 0, v119 := 0, v120 := 0, v122 := 0, v123 := 0, v124 := 0, v125 := 0,
        v126 := 0, v127 := 0, v128 := 0, v129 := 0, v130 := 0, v131 := 0, v132 := 0, v133 := 0,
        v134 := 0, v135 := 0, v136 := 0, v137 := 0, v138 := 0, v139 := 0, v140 := 0, v141 := 0,
        v142 := 0, v143 := 0, v144 := 0, v145 := 0, v146 := 0, v147 := 0, v148 := 0, v149 := 0,
        v150 := 0, v151 := 0, v152 := 0, v153 := 0, v154 := 0, v155 := 0, v156 := 0, v157 := 0,
        v158 := 0, v159 := 0, v160 := 0, v161 := 0, v162 := 0, v163 := 0, v164 := 0, v165 := 0,
        v166 := 0, v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171 := 0, v172 := 0, v173 := 0,
        v175 := 0, v176 := 0, v177 := 0, v178 := 0, v179 := 0, v180 := 0, v181 := 0, v182 := 0,
        v183 := 0, v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188 := 0, v189 := 0, v190 := 0,
        v191 := 0, v192 := 0, v193 := 0, v194 := 0, v195 := 0, v196 := 0, v197 := 0, v198 := 0,
        v199 := 0, v200 := 0, v201 := 0, v202 := 0, v203 := 0, v204 := 0, v205 := 0, v206 := 0,
        v207 := 0, v208 := 0, v209 := 0, v210 := 0, v211 := 0, v212 := 0, v213 := 0, v214 := 0,
        v215 := 0, v216 := 0, v217 := 0, v218 := 0, v219 := 0, v220 := 0, v221 := 0, v222 := 0,
        v223 := 0, v224 := 0, v225 := 0, v226 := 0, v228 := 0, v229 := 0, v230 := 0, v231 := 0,
        v232 := 0, v233 := 0, v234 := 0, v235 := 0, v236 := 0, v237 := 0, v238 := 0, v239 := 0,
        v240 := 0, v241 := 0, v242 := 0, v243 := 0, v244 := 0, v245 := 0, v246 := 0, v247 := 0,
        v248 := 0, v249 := 0, v250 := 0, v251 := 0, v252 := 0, v253 := 0, v254 := 0, v255 := 0,
        v256 := 0, v257 := 0, v258 := 0, v259 := 0, v260 := 0, v261 := 0, v262 := 0, v263 := 0,
        v264 := 0, v265 := 0, v266 := 0, v267 := 0, v268 := 0, v269 := 0, v270 := 0, v271 := 0,
        v272 := 0, v273 := 0, v274 := 0, v275 := 0, v276 := 0, v277 := 0, v278 := 0, v279 := 0,
        v280 := 0, v281 := 0, v282 := 0, v283 := 0, v284 := 0, v285 := 0, v286 := 0, v287 := 0,
        v288 := 0, v289 := 0, v290 := 0, v291 := 0, v292 := 0, v293 := 0, v294 := 0, v295 := 0,
        v296 := 0, v297 := 0, v298 := 0, v299 := 0, v300 := 0, v301 := 0, v302 := 0, v303 := 0,
        v304 := 0, v305 := 0, v306 := 0, v307 := 0, v308 := 0, v309 := 0, v310 := 0, v311 := 0,
        v312 := 0, v314 := 0, v315 := 0, v316 := 0, v317 := 0, v318 := 0, v319 := 0, v320 := 0,
        v321 := 0, v322 := 0, v323 := 0, v324 := 0, v325 := 0, v326 := 0, v327 := 0, v328 := 0,
        v329 := 0, v330 := 0, v331 := 0, v332 := 0, v333 := 0, v334 := 0, v335 := 0, v336 := 0,
        v337 := 0, v338 := 0, v339 := 0, v340 := 0, v341 := 0, v342 := 0, v343 := 0, v344 := 0,
        v345 := 0, v346 := 0, v347 := 0, v348 := 0, v349 := 0, v350 := 0, v351 := 0, v352 := 0,
        v353 := 0, v354 := 0, v355 := 0, v356 := 0, v357 := 0, v358 := 0, v359 := 0, v360 := 0,
        v361 := 0, v362 := 0, v363 := 0, v364 := 0, v365 := 0, v366 := 0, v367 := 0, v368 := 0,
        v369 := 0, v370 := 0, v371 := 0, v372 := 0, v373 := 0, v374 := 0, v375 := 0, v376 := 0,
        v377 := 0, v378 := 0, v379 := 0, v380 := 0, v381 := 0, v382 := 0, v383 := 0, v384 := 0,
        v385 := 0, v386 := 0, v387 := 0, v388 := 0, v389 := 0, v390 := 0, v391 := 0, v392 := 0,
        v393 := 0, v394 := 0, v396 := 0, v397 := 0, v398 := 0, v399 := 0, v400 := 0, v401 := 0,
        v402 := 0, v403 := 0, v404 := 0, v405 := 0, v406 := 0, v407 := 0, v408 := 0, v409 := 0,
        v410 := 0, v411 := 0, v412 := 0, v413 := 0, v414 := 0, v415 := 0, v416 := 0, v417 := 0,
        v418 := 0, v419 := 0, v1211 := 0, v1212 := 2, v1213 := x0, v1214 := x1, v1215 := x2,
        v1216 := x3, v1217 := 3, v1218 := y0, v1219 := y1, v1220 := y2, v1221 := y3, v1222 := 5,
        v1223 := 8, v1224 := u, v1225 := v, v1226 := 2, v1227 := x0, v1228 := x1, v1229 := x2,
        v1230 := x3, v1231 := 3, v1232 := y0, v1233 := y1, v1234 := y2, v1235 := y3, v1236 := 0 },
          ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear product acc result total
    simp only [sub_zero, zero_mul, mul_zero, add_zero] at d4 d5 d6 d7
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
      constraints_10, constraints_11, constraints_12, constraints_13, sub_zero, mul_one, one_mul,
      zero_mul, mul_zero, sub_self, add_zero, true_and, b7]
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact limb_le fact! | exact result_gate _ _ | exact flag_limb _ _
      | decide
  obtain ⟨w, hw, ib, ic, hz, r0, r1, r2, r3⟩ := row
  obtain ⟨h, h'⟩ := msubu_computes w hw ib ic
  rw [r0, r1, r2, r3, hb.2, hc.2, hh.2, hl.2] at h h'
  rw [hz] at h
  refine ⟨w, hw, ib, ic, hz, r0 ▸ hb, r1 ▸ hc, r2 ▸ hl, r3 ▸ hh, ?_, h'⟩
  cases zero <;> exact h
end

section
open Chips.MiscInstrs.MiscInstrs_is_msub

set_option maxHeartbeats 2000000 in
/-- All operands and accumulators have a satisfying MSUB row. -/
theorem msub_exists (b c hi lo : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (in_mem_read_1_val w) c ∧ Encodes (in_mem_read_2_val w) lo ∧
      Encodes (in_mem_read_3_val w) hi ∧
      Encodes (out_mem_write_2_val w)
        (if zero then 0 else (accumulator hi lo - Isa.mul64s b c).extractLsb' 0 32) ∧
      Encodes (out_mem_write_3_val w) ((accumulator hi lo - Isa.mul64s b c).extractLsb' 32 32) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, hc⟩ := limbs c
  obtain ⟨h0, h1, h2, h3, hh⟩ := limbs hi
  obtain ⟨l0, l1, l2, l3, hl⟩ := limbs lo
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hc
  obtain ⟨hh0, hh1, hh2, hh3⟩ := bounds hh
  obtain ⟨hl0, hl1, hl2, hl3⟩ := bounds hl
  obtain ⟨u, s, _, hu, hs, eu, _⟩ := maskWitness hx3
  obtain ⟨v, t', _, hv, ht, ev, _⟩ := maskWitness hy3
  replace hu : u.val ≤ 127 := Nat.le_of_lt_succ hu
  replace hv : v.val ≤ 127 := Nat.le_of_lt_succ hv
  have row : ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = flag zero ∧ in_mem_read_0_val w = [x0, x1, x2, x3] ∧
      in_mem_read_1_val w = [y0, y1, y2, y3] ∧ in_mem_read_2_val w = [l0, l1, l2, l3] ∧
      in_mem_read_3_val w = [h0, h1, h2, h3] := by
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, k0, k1, k2, k3, k4, k5, k6, k7, bnd, prod⟩ :=
      product_witness (x := s) (y := t') hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
        (bit_val_le hs) (bit_val_le ht)
    obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩ := bnd
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := prod
    have product := long_product hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
      (bit_val_le hs) (bit_val_le ht) hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hk0 hk1 hk2 hk3 hk4 hk5
      hk6 hk7 d0 d1 d2 d3 d4 d5 d6 d7
    rw [msb_value hx0 hx1 hx2 hx3 hs hu eu, msb_value hy0 hy1 hy2 hy3 ht hv ev, ← toNat_word hx0
      hx1 hx2 hx3,
      ← toNat_word hy0 hy1 hy2 hy3, hb.2, hc.2, ← signed_words] at product
    obtain ⟨n0, n1, n2, n3, hn⟩ := limbs ((accumulator hi lo - Isa.mul64s b c).extractLsb' 0 32)
    obtain ⟨t0, t1, t2, t3, hq⟩ := limbs ((accumulator hi lo - Isa.mul64s b c).extractLsb' 32 32)
    obtain ⟨hn0, hn1, hn2, hn3⟩ := bounds hn
    obtain ⟨ht0, ht1, ht2, ht3⟩ := bounds hq
    have acc : num l0 l1 l2 l3 + 2 ^ 32 * num h0 h1 h2 h3 = (accumulator hi lo).toNat := by
      rw [accumulator_value, ← hh.2, ← hl.2, toNat_word hh0 hh1 hh2 hh3, toNat_word hl0 hl1 hl2 hl3]
    have result : num n0 n1 n2 n3 + 2 ^ 32 * num t0 t1 t2 t3 = (accumulator hi lo - Isa.mul64s b
      c).toNat := by
      rw [← toNat_word hn0 hn1 hn2 hn3, ← toNat_word ht0 ht1 ht2 ht3, hn.2, hq.2,
        BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
        Nat.shiftRight_eq_div_pow]
      have := (accumulator hi lo - Isa.mul64s b c).isLt
      omega
    have total : ∃ k : ℕ, num p0 p1 p2 p3 + 2 ^ 32 * num p4 p5 p6 p7 +
        (num n0 n1 n2 n3 + 2 ^ 32 * num t0 t1 t2 t3) =
        num l0 l1 l2 l3 + 2 ^ 32 * num h0 h1 h2 h3 + 2 ^ 64 * k := by
      have h1 := (accumulator hi lo).isLt
      have h2 := (Isa.mul64s b c).isLt
      rw [product, acc, result, BitVec.toNat_sub]
      refine ⟨((Isa.mul64s b c).toNat + (2 ^ 64 - (Isa.mul64s b c).toNat + (accumulator hi
        lo).toNat) % 2 ^ 64) / 2 ^ 64, ?_⟩
      omega
    obtain ⟨k, total⟩ := total
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := wide_witness hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
      hn0 hn1 hn2 hn3 ht0 ht1 ht2 ht3 hl0 hl1 hl2 hl3 hh0 hh1 hh2 hh3 total
    refine ⟨
      { v0 := 0, v1 := 0, v2 := 0, v3 := 32, v4 := 2, v5 := 0, v6 := 0, v7 := 0, v8 := 3, v9 := 0,
        v10 := 0, v11 := 0, v12 := flag zero, v13 := 0, v14 := 0, v15 := l0, v16 := l1, v17 := l2,
        v18 := l3, v19 := limb zero n0, v20 := limb zero n1, v21 := limb zero n2,
        v22 := limb zero n3, v23 := 0, v24 := x0, v25 := x1, v26 := x2, v27 := x3, v28 := 0,
        v29 := y0, v30 := y1, v31 := y2, v32 := y3, v33 := 0, v34 := 0, v35 := 4, v36 := n0,
        v37 := n1, v38 := n2, v39 := n3, v40 := l0, v41 := l1, v42 := l2, v43 := l3, v44 := l0,
        v45 := l1, v46 := l2, v47 := l3, v48 := h0, v49 := h1, v50 := h2, v51 := h3, v52 := t0,
        v53 := t1, v54 := t2, v55 := t3, v56 := n0, v57 := n1, v58 := n2, v59 := n3, v60 := h0,
        v61 := h1, v62 := h2, v63 := h3, v64 := t0, v65 := t1, v66 := t2, v67 := t3, v68 := 0,
        v69 := 0, v70 := 1, v71 := 3, v72 := 0, v73 := k0, v74 := k1, v75 := k2, v76 := k3,
        v77 := k4, v78 := k5, v79 := k6, v80 := k7, v81 := p0, v82 := p1, v83 := p2, v84 := p3,
        v85 := p4, v86 := p5, v87 := p6, v88 := p7, v89 := s, v90 := t', v91 := s, v92 := t',
        v93 := 0, v94 := 0, v95 := 0, v96 := 0, v97 := 0, v98 := 0, v99 := 0, v100 := 0,
        v101 := 0, v102 := 0, v103 := 0, v104 := 0, v105 := 0, v106 := 0, v107 := 0, v108 := 0,
        v109 := 0, v110 := 0, v111 := 0, v112 := 0, v113 := 0, v114 := 0, v115 := 0, v116 := 0,
        v117 := 0, v118 := 0, v119 := 0, v120 := 0, v122 := 0, v123 := 0, v124 := 0, v125 := 0,
        v126 := 0, v127 := 0, v128 := 0, v129 := 0, v130 := 0, v131 := 0, v132 := 0, v133 := 0,
        v134 := 0, v135 := 0, v136 := 0, v137 := 0, v138 := 0, v139 := 0, v140 := 0, v141 := 0,
        v142 := 0, v143 := 0, v144 := 0, v145 := 0, v146 := 0, v147 := 0, v148 := 0, v149 := 0,
        v150 := 0, v151 := 0, v152 := 0, v153 := 0, v154 := 0, v155 := 0, v156 := 0, v157 := 0,
        v158 := 0, v159 := 0, v160 := 0, v161 := 0, v162 := 0, v163 := 0, v164 := 0, v165 := 0,
        v166 := 0, v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171 := 0, v172 := 0, v173 := 0,
        v175 := 0, v176 := 0, v177 := 0, v178 := 0, v179 := 0, v180 := 0, v181 := 0, v182 := 0,
        v183 := 0, v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188 := 0, v189 := 0, v190 := 0,
        v191 := 0, v192 := 0, v193 := 0, v194 := 0, v195 := 0, v196 := 0, v197 := 0, v198 := 0,
        v199 := 0, v200 := 0, v201 := 0, v202 := 0, v203 := 0, v204 := 0, v205 := 0, v206 := 0,
        v207 := 0, v208 := 0, v209 := 0, v210 := 0, v211 := 0, v212 := 0, v213 := 0, v214 := 0,
        v215 := 0, v216 := 0, v217 := 0, v218 := 0, v219 := 0, v220 := 0, v221 := 0, v222 := 0,
        v223 := 0, v224 := 0, v225 := 0, v226 := 0, v228 := 0, v229 := 0, v230 := 0, v231 := 0,
        v232 := 0, v233 := 0, v234 := 0, v235 := 0, v236 := 0, v237 := 0, v238 := 0, v239 := 0,
        v240 := 0, v241 := 0, v242 := 0, v243 := 0, v244 := 0, v245 := 0, v246 := 0, v247 := 0,
        v248 := 0, v249 := 0, v250 := 0, v251 := 0, v252 := 0, v253 := 0, v254 := 0, v255 := 0,
        v256 := 0, v257 := 0, v258 := 0, v259 := 0, v260 := 0, v261 := 0, v262 := 0, v263 := 0,
        v264 := 0, v265 := 0, v266 := 0, v267 := 0, v268 := 0, v269 := 0, v270 := 0, v271 := 0,
        v272 := 0, v273 := 0, v274 := 0, v275 := 0, v276 := 0, v277 := 0, v278 := 0, v279 := 0,
        v280 := 0, v281 := 0, v282 := 0, v283 := 0, v284 := 0, v285 := 0, v286 := 0, v287 := 0,
        v288 := 0, v289 := 0, v290 := 0, v291 := 0, v292 := 0, v293 := 0, v294 := 0, v295 := 0,
        v296 := 0, v297 := 0, v298 := 0, v299 := 0, v300 := 0, v301 := 0, v302 := 0, v303 := 0,
        v304 := 0, v305 := 0, v306 := 0, v307 := 0, v308 := 0, v309 := 0, v310 := 0, v311 := 0,
        v312 := 0, v314 := 0, v315 := 0, v316 := 0, v317 := 0, v318 := 0, v319 := 0, v320 := 0,
        v321 := 0, v322 := 0, v323 := 0, v324 := 0, v325 := 0, v326 := 0, v327 := 0, v328 := 0,
        v329 := 0, v330 := 0, v331 := 0, v332 := 0, v333 := 0, v334 := 0, v335 := 0, v336 := 0,
        v337 := 0, v338 := 0, v339 := 0, v340 := 0, v341 := 0, v342 := 0, v343 := 0, v344 := 0,
        v345 := 0, v346 := 0, v347 := 0, v348 := 0, v349 := 0, v350 := 0, v351 := 0, v352 := 0,
        v353 := 0, v354 := 0, v355 := 0, v356 := 0, v357 := 0, v358 := 0, v359 := 0, v360 := 0,
        v361 := 0, v362 := 0, v363 := 0, v364 := 0, v365 := 0, v366 := 0, v367 := 0, v368 := 0,
        v369 := 0, v370 := 0, v371 := 0, v372 := 0, v373 := 0, v374 := 0, v375 := 0, v376 := 0,
        v377 := 0, v378 := 0, v379 := 0, v380 := 0, v381 := 0, v382 := 0, v383 := 0, v384 := 0,
        v385 := 0, v386 := 0, v387 := 0, v388 := 0, v389 := 0, v390 := 0, v391 := 0, v392 := 0,
        v393 := 0, v394 := 0, v396 := 0, v397 := 0, v398 := 0, v399 := 0, v400 := 0, v401 := 0,
        v402 := 0, v403 := 0, v404 := 0, v405 := 0, v406 := 0, v407 := 0, v408 := 0, v409 := 0,
        v410 := 0, v411 := 0, v412 := 0, v413 := 0, v414 := 0, v415 := 0, v416 := 0, v417 := 0,
        v418 := 0, v419 := 0, v1263 := 0, v1264 := 2, v1265 := x0, v1266 := x1, v1267 := x2,
        v1268 := x3, v1269 := 3, v1270 := y0, v1271 := y1, v1272 := y2, v1273 := y3, v1274 := 5,
        v1275 := 8, v1276 := u, v1277 := v, v1278 := 2, v1279 := x0, v1280 := x1, v1281 := x2,
        v1282 := x3, v1283 := 3, v1284 := y0, v1285 := y1, v1286 := y2, v1287 := y3, v1288 := 0 },
          ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear product acc result total
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
      constraints_10, constraints_11, constraints_12, constraints_13, sub_zero, mul_one, one_mul,
      zero_mul, mul_zero, sub_self, add_zero, true_and, b7]
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact limb_le fact! | exact result_gate _ _ | exact flag_limb _ _
      | decide
  obtain ⟨w, hw, ib, ic, hz, r0, r1, r2, r3⟩ := row
  obtain ⟨h, h'⟩ := msub_computes w hw ib ic
  rw [r0, r1, r2, r3, hb.2, hc.2, hh.2, hl.2] at h h'
  rw [hz] at h
  refine ⟨w, hw, ib, ic, hz, r0 ▸ hb, r1 ▸ hc, r2 ▸ hl, r3 ▸ hh, ?_, h'⟩
  cases zero <;> exact h
end

end ZirenDet.Bridge.Integer
