import Projects.Ziren.ZkmCoreMachine.Integer.ShiftWitness
import ZirenDet.Chips.CloClz
import ZirenDet.Chips.CloClzClo

/-! CLZ and CLO rows. The chip shifts the operand, or its complement, right until one remains. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu
open Ziren.Lookup (InTable)
open private maskWitness from Projects.Ziren.ZkmCoreMachine.Alu.Existence

/-- A quotient of one fixes the position of the leading one. -/
theorem clz_of_shift {x : Isa.W} {s : ℕ} (h : x.toNat / 2 ^ s % 2 ^ 32 = 1) (hs : s ≤ 31) :
    Isa.clz32 x = BitVec.ofNat 32 (31 - s) := by
  have lt := (Nat.div_le_self x.toNat (2 ^ s)).trans_lt x.isLt
  rw [Nat.mod_eq_of_lt lt] at h
  have pos := Nat.two_pow_pos s
  have low : 2 ^ s ≤ x.toNat := by
    by_contra c
    rw [Nat.div_eq_of_lt (by omega)] at h
    exact absurd h (by decide)
  have high : x.toNat < 2 ^ (s + 1) := by
    have := Nat.lt_mul_div_succ x.toNat pos
    rw [h] at this
    rw [pow_succ]
    omega
  have log : Nat.log2 x.toNat = s := (Nat.log2_eq_iff (by omega)).mpr ⟨low, high⟩
  simp only [Isa.clz32, log, show ¬ x.toNat = 0 by omega, ite_false]
  congr 1
  omega

/-- The zero case of the chip. -/
private theorem all_zero {b0 b1 b2 b3 : F} (h0 : b0.val ≤ 255) (h1 : b1.val ≤ 255)
    (h2 : b2.val ≤ 255) (z : b3 = 0) (e : b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 = 0) :
    toWord [b0,b1,b2,b3] = 0 := by
  subst z
  have : (b0.val + b1.val * 256 + b2.val * 65536 : ℤ) = 0 := by
    refine exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e
  apply BitVec.eq_of_toNat_eq
  rw [toNat_word h0 h1 h2 zero_byte, zero_nat, num, ZMod.val_zero]
  omega

/-- The amount byte is the count subtracted from 31. -/
private theorem count {q0 q1 q2 q3 q4 q5 q6 q7 a : F} (h0 : q0 * (q0 - 1) = 0)
    (h1 : q1 * (q1 - 1) = 0) (h2 : q2 * (q2 - 1) = 0) (h3 : q3 * (q3 - 1) = 0)
    (h4 : q4 * (q4 - 1) = 0) (h5 : q5 * (q5 - 1) = 0) (h6 : q6 * (q6 - 1) = 0)
    (h7 : q7 * (q7 - 1) = 0) (ha : a.val < 33)
    (e : q0 + q1 * 2 + q2 * 4 + q3 * 8 + q4 * 16 + q5 * 32 + q6 * 64 + q7 * 128 - (31 - a) = 0) :
    q0.val + 2 * q1.val + 4 * q2.val + 8 * (q3.val + 2 * q4.val) = 31 - a.val ∧ a.val ≤ 31 := by
  have := bit_val_le h0
  have := bit_val_le h1
  have := bit_val_le h2
  have := bit_val_le h3
  have := bit_val_le h4
  have := bit_val_le h5
  have := bit_val_le h6
  have := bit_val_le h7
  have : (q0.val + q1.val * 2 + q2.val * 4 + q3.val * 8 + q4.val * 16 + q5.val * 32 +
      q6.val * 64 + q7.val * 128 + a.val : ℤ) = 31 := by
    refine exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e
  omega

/-- A count in the low limb. -/
private theorem encodes_count {a : F} (h : a.val < 33) :
    Encodes [a, 0, 0, 0] (BitVec.ofNat 32 a.val) := by
  refine encodes_limbs (by omega) (zero_byte) (zero_byte) (zero_byte)
    (BitVec.eq_of_toNat_eq ?_)
  rw [toNat_word (by omega) (zero_byte) (zero_byte) (zero_byte), BitVec.toNat_ofNat]
  simp only [num, ZMod.val_zero]
  omega

/-- The suppressed shift lookup reads the row `(0, 0)`. -/
private theorem idle_shift : InTable ⟨5, (0 * (1 - 1) : F).val, (0 * (1 - 1) : F).val,
    (0 * (1 - 1) : F).val, ((0 + 0 * 2 + 0 * 4) * (1 - 1) : F).val⟩ :=
  (shr_table _ _ _ _).mpr (by decide)

/-- The amount bits of an existing row. -/
private theorem count_bits {s : ℕ} (hs : s ≤ 31) :
    bitOf s 0 + bitOf s 1 * 2 + bitOf s 2 * 4 + bitOf s 3 * 8 + bitOf s 4 * 16 + bitOf s 5 * 32 +
      bitOf s 6 * 64 + bitOf s 7 * 128 - (31 - ((31 - s : ℕ) : F)) = 0 := by
  rw [bits_sum (by omega), Nat.cast_sub hs]
  push_cast
  ring

/-- Shifting by the position of the leading one leaves the value one. -/
private theorem leading {y0 y1 y2 y3 : F} (h0 : y0.val ≤ 255) (h1 : y1.val ≤ 255)
    (h2 : y2.val ≤ 255) (h3 : y3.val ≤ 255) (h : ¬ toWord [y0,y1,y2,y3] = 0) :
    ∃ s : ℕ, s ≤ 31 ∧ shiftedByte (bytes y0 y1 y2 y3 0 0 0 0) s 0 - 1 = 0 ∧
      shiftedByte (bytes y0 y1 y2 y3 0 0 0 0) s 1 = 0 ∧
      shiftedByte (bytes y0 y1 y2 y3 0 0 0 0) s 2 = 0 ∧
      shiftedByte (bytes y0 y1 y2 y3 0 0 0 0) s 3 = 0 := by
  let x := num y0 y1 y2 y3
  have lt : x < 2 ^ 32 := by simp only [x, num]; omega
  have pos : x ≠ 0 := fun c => h (by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_word h0 h1 h2 h3, zero_nat]
    exact c)
  obtain ⟨low, high⟩ := (Nat.log2_eq_iff pos).mp rfl
  have hs : Nat.log2 x ≤ 31 := Nat.le_of_lt_succ ((Nat.log2_lt pos).mpr lt)
  have value := shifted_value h0 h1 h2 h3 zero_byte zero_byte zero_byte zero_byte (Nat.log2 x)
  have hE := bytes_le h0 h1 h2 h3 zero_byte zero_byte zero_byte zero_byte
  have one : x / 2 ^ Nat.log2 x = 1 := by
    apply Nat.div_eq_of_lt_le
    · rwa [one_mul]
    · rwa [← pow_succ']
  have zeros : num (0 : F) 0 0 0 = 0 := by decide
  dsimp only at value
  rw [zeros, mul_zero, add_zero, Nat.mod_eq_of_lt (show Nat.log2 x < 32 by omega), one] at value
  have b0 := shiftedByte_le hE (Nat.log2 x) 0
  simp only [num] at value
  refine ⟨Nat.log2 x, hs, ?_, ?_, ?_, ?_⟩
  · refine sub_eq_zero.mpr (ZMod.val_injective KB ?_)
    rw [show (1 : F).val = 1 from rfl]
    omega
  · exact (ZMod.val_eq_zero _).mp (by omega)
  · exact (ZMod.val_eq_zero _).mp (by omega)
  · exact (ZMod.val_eq_zero _).mp (by omega)

/-- Complemented limbs encode the complemented word. -/
theorem complement {a0 a1 a2 a3 b0 b1 b2 b3 : F} {x : Isa.W} (h : Encodes [a0,a1,a2,a3] x)
    (e0 : a0 + b0 - 255 = 0) (e1 : a1 + b1 - 255 = 0) (e2 : a2 + b2 - 255 = 0)
    (e3 : a3 + b3 - 255 = 0) : Encodes [b0,b1,b2,b3] (~~~x) := by
  obtain ⟨h0, h1, h2, h3⟩ := bounds h
  have flip {a b : F} (ha : a.val ≤ 255) (e : a + b - 255 = 0) : b.val = 255 - a.val := by
    have : b = ((255 - a.val : ℕ) : F) := by
      rw [Nat.cast_sub ha, ZMod.natCast_zmod_val]
      push_cast
      linear_combination e
    rw [this, val_nat (by omega)]
  have v0 := flip h0 e0
  have v1 := flip h1 e1
  have v2 := flip h2 e2
  have v3 := flip h3 e3
  refine encodes_limbs (by omega) (by omega) (by omega) (by omega) (BitVec.eq_of_toNat_eq ?_)
  rw [toNat_word (by omega) (by omega) (by omega) (by omega), BitVec.toNat_not, ← h.2,
    toNat_word h0 h1 h2 h3]
  simp only [num, v0, v1, v2, v3]
  omega

section
open Chips.CloClz.CloClz_is_clz

/-- A CLZ row writes the number of leading zeros, or zero for register zero. -/
theorem clz_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.CLZ (toWord (in_mem_read_0_val w)) 0 else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    Chips.CloClz.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v75) fact! fact! fact! fact! fun hz => ?_
  change w.v75 = 0 at hz
  have result {x r : F} (e : (w.v75 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [result (x := w.v80) (r := w.v2) fact!, result (x := w.v81) (r := w.v3) fact!,
    result (x := w.v82) (r := w.v4) fact!, result (x := w.v83) (r := w.v5) fact!,
    show w.v3 = 0 from fact!, show w.v4 = 0 from fact!, show w.v5 = 0 from fact!]
  have link : toWord [w.v6, w.v7, w.v8, w.v9] = toWord (in_mem_read_0_val w) := by
    unfold in_mem_read_0_val
    rw [sub_eq_zero.mp (show w.v85 - w.v6 = 0 from fact!),
      sub_eq_zero.mp (show w.v86 - w.v7 = 0 from fact!),
      sub_eq_zero.mp (show w.v87 - w.v8 = 0 from fact!),
      sub_eq_zero.mp (show w.v88 - w.v9 = 0 from fact!)]
  have small : w.v2.val < 33 := fact!
  have value : Isa.clz32 (toWord [w.v6, w.v7, w.v8, w.v9]) = BitVec.ofNat 32 w.v2.val := by
    rcases bit (x := w.v10) fact! with z | z
    · simp only [z, sub_zero, one_mul, mul_one] at *
      obtain ⟨amount, le⟩ := count (q0 := w.v56) (q1 := w.v57) (q2 := w.v58) (q3 := w.v59)
        (q4 := w.v60) (q5 := w.v61) (q6 := w.v62) (q7 := w.v63) fact! fact! fact! fact! fact!
        fact! fact! fact! small fact!
      have value := shift_right (q0 := w.v56) (q1 := w.v57) (q2 := w.v58) (q3 := w.v59)
        (q4 := w.v60) (f0 := w.v11) (f1 := w.v12) (f2 := w.v13) (f3 := w.v14) (f4 := w.v15)
        (f5 := w.v16) (f6 := w.v17) (f7 := w.v18) (g0 := w.v19) (g1 := w.v20) (g2 := w.v21)
        (g3 := w.v22) (e0 := w.v6) (e1 := w.v7) (e2 := w.v8) (e3 := w.v9) (e4 := 0) (e5 := 0)
        (e6 := 0) (e7 := 0) (y0 := w.v23) (y1 := w.v24) (y2 := w.v25) (y3 := w.v26)
        (y4 := w.v27) (r0 := w.v31) (r1 := w.v32) (r2 := w.v33) (r3 := w.v34) (s0 := w.v47)
        (s1 := w.v48) (s2 := w.v49) (s3 := w.v50) (s4 := w.v51) (c0 := w.v39) (c1 := w.v40)
        (c2 := w.v41) (c3 := w.v42) (c4 := w.v43)
      repeat specialize value (by
        first | with_reducible assumption | (rw [sub_zero]; exact fact!) | exact zero_byte)
      rw [amount, ← toNat_word (a := w.v6) (b := w.v7) (c := w.v8) (d := w.v9) fact! fact! fact!
        fact!,
        sub_eq_zero.mp (show w.v31 - 1 = 0 from fact!), show w.v32 = 0 from fact!,
        show w.v33 = 0 from fact!, show w.v34 = 0 from fact!] at value
      rw [clz_of_shift (s := 31 - w.v2.val) value.symm (by omega)]
      congr 1
      omega
    · simp only [z, one_mul] at *
      rw [all_zero (b0 := w.v6) (b1 := w.v7) (b2 := w.v8) (b3 := w.v9) fact! fact! fact! fact!
        fact!,
        sub_eq_zero.mp (show w.v2 - 32 = 0 from fact!)]
      rfl
  have h := encodes_count small
  rw [← value, link] at h
  exact h
end

section
open Chips.CloClzClo.CloClzClo_is_clo

/-- A CLO row writes the number of leading ones, or zero for register zero. -/
theorem clo_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.CLO (toWord (in_mem_read_0_val w)) 0 else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    Chips.CloClzClo.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v75) fact! fact! fact! fact! fun hz => ?_
  change w.v75 = 0 at hz
  have result {x r : F} (e : (w.v75 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [result (x := w.v80) (r := w.v2) fact!, result (x := w.v81) (r := w.v3) fact!,
    result (x := w.v82) (r := w.v4) fact!, result (x := w.v83) (r := w.v5) fact!,
    show w.v3 = 0 from fact!, show w.v4 = 0 from fact!, show w.v5 = 0 from fact!]
  have link : toWord [w.v6, w.v7, w.v8, w.v9] = ~~~(toWord (in_mem_read_0_val w)) :=
    (complement (encodes_limbs fact! fact! fact! fact! rfl) fact! fact! fact! fact!).2
  have small : w.v2.val < 33 := fact!
  have value : Isa.clz32 (toWord [w.v6, w.v7, w.v8, w.v9]) = BitVec.ofNat 32 w.v2.val := by
    rcases bit (x := w.v10) fact! with z | z
    · simp only [z, sub_zero, one_mul, mul_one] at *
      obtain ⟨amount, le⟩ := count (q0 := w.v56) (q1 := w.v57) (q2 := w.v58) (q3 := w.v59)
        (q4 := w.v60) (q5 := w.v61) (q6 := w.v62) (q7 := w.v63) fact! fact! fact! fact! fact!
        fact! fact! fact! small fact!
      have value := shift_right (q0 := w.v56) (q1 := w.v57) (q2 := w.v58) (q3 := w.v59)
        (q4 := w.v60) (f0 := w.v11) (f1 := w.v12) (f2 := w.v13) (f3 := w.v14) (f4 := w.v15)
        (f5 := w.v16) (f6 := w.v17) (f7 := w.v18) (g0 := w.v19) (g1 := w.v20) (g2 := w.v21)
        (g3 := w.v22) (e0 := w.v6) (e1 := w.v7) (e2 := w.v8) (e3 := w.v9) (e4 := 0) (e5 := 0)
        (e6 := 0) (e7 := 0) (y0 := w.v23) (y1 := w.v24) (y2 := w.v25) (y3 := w.v26)
        (y4 := w.v27) (r0 := w.v31) (r1 := w.v32) (r2 := w.v33) (r3 := w.v34) (s0 := w.v47)
        (s1 := w.v48) (s2 := w.v49) (s3 := w.v50) (s4 := w.v51) (c0 := w.v39) (c1 := w.v40)
        (c2 := w.v41) (c3 := w.v42) (c4 := w.v43)
      repeat specialize value (by
        first | with_reducible assumption | (rw [sub_zero]; exact fact!) | exact zero_byte)
      rw [amount, ← toNat_word (a := w.v6) (b := w.v7) (c := w.v8) (d := w.v9) fact! fact! fact!
        fact!,
        sub_eq_zero.mp (show w.v31 - 1 = 0 from fact!), show w.v32 = 0 from fact!,
        show w.v33 = 0 from fact!, show w.v34 = 0 from fact!] at value
      rw [clz_of_shift (s := 31 - w.v2.val) value.symm (by omega)]
      congr 1
      omega
    · simp only [z, one_mul] at *
      rw [all_zero (b0 := w.v6) (b1 := w.v7) (b2 := w.v8) (b3 := w.v9) fact! fact! fact! fact!
        fact!,
        sub_eq_zero.mp (show w.v2 - 32 = 0 from fact!)]
      rfl
  have h := encodes_count small
  rw [← value, link] at h
  exact h
end

attribute [local irreducible] bitOf hot moved quot rest shiftedByte

section
open Chips.CloClz.CloClz_is_clz

/-- Every operand has a satisfying CLZ row. -/
theorem clz_exists (b : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.CLZ b 0) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨y0, y1, y2, y3, e0, e1, e2, e3⟩ : ∃ y0 y1 y2 y3 : F, x0 - y0 = 0 ∧ x1 - y1 = 0 ∧
      x2 - y2 = 0 ∧ x3 - y3 = 0 :=
    ⟨x0, x1, x2, x3, sub_self _, sub_self _, sub_self _, sub_self _⟩
  have hy : Encodes [y0, y1, y2, y3] b := by
    rwa [← sub_eq_zero.mp e0, ← sub_eq_zero.mp e1, ← sub_eq_zero.mp e2, ← sub_eq_zero.mp e3]
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hy
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [x0, x1, x2, x3] := by
    by_cases h : toWord [y0, y1, y2, y3] = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs (h ▸ encodes_limbs hy0 hy1 hy2 hy3 rfl)
      refine ⟨
        { v0 := 0, v1 := 4, v2 := 32, v3 := 0, v4 := 0, v5 := 0, v6 := 0, v7 := 0, v8 := 0,
          v9 := 0, v10 := 1, v11 := 0, v12 := 0, v13 := 0, v14 := 0, v15 := 0, v16 := 0,
          v17 := 0, v18 := 0, v19 := 0, v20 := 0, v21 := 0, v22 := 0, v23 := 0, v24 := 0,
          v25 := 0, v26 := 0, v27 := 0, v28 := 0, v29 := 0, v30 := 0, v31 := 0, v32 := 0,
          v33 := 0, v34 := 0, v35 := 0, v36 := 0, v37 := 0, v38 := 0, v39 := 0, v40 := 0,
          v41 := 0, v42 := 0, v43 := 0, v44 := 0, v45 := 0, v46 := 0, v47 := 0, v48 := 0,
          v49 := 0, v50 := 0, v51 := 0, v52 := 0, v53 := 0, v54 := 0, v55 := 0, v56 := 0,
          v57 := 0, v58 := 0, v59 := 0, v60 := 0, v61 := 0, v62 := 0, v63 := 0, v66 := 0,
          v67 := 0, v68 := 0, v69 := 1, v70 := 2, v71 := 0, v72 := 0, v73 := 0, v74 := 0,
          v75 := flag zero, v76 := 0, v77 := 0, v78 := 0, v79 := 0, v80 := limb zero 32, v81 := 0,
          v82 := 0, v83 := 0, v84 := 0, v85 := x0, v86 := x1, v87 := x2, v88 := x3, v89 := 0,
          v431 := 5, v432 := 8, v433 := 0, v434 := 0 }, ?_, rfl, rfl⟩
      simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        Chips.CloClz.byte_shr_carry.rel]
      cases zero <;> simp only [flag, limb, Bool.false_eq_true, ite_true, ite_false] <;>
        repeat' apply And.intro
      all_goals first | with_reducible assumption | exact idle_shift | decide
    · obtain ⟨s, hs, one0, one1, one2, one3⟩ := leading hy0 hy1 hy2 hy3 h
      obtain ⟨r, m, _, hr, hm, sign, _⟩ := maskWitness hy3
      replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
      have hE := bytes_le hy0 hy1 hy2 hy3 zero_byte zero_byte zero_byte zero_byte
      have small : ((31 - s : ℕ) : F).val < 33 := by rw [val_nat (by omega)]; omega
      have low := count_bits hs
      let E := bytes y0 y1 y2 y3 0 0 0 0
      refine ⟨
        { v0 := 0, v1 := 4, v2 := ((31 - s : ℕ) : F), v3 := 0, v4 := 0, v5 := 0, v6 := y0,
          v7 := y1, v8 := y2, v9 := y3, v10 := 0, v11 := hot (s % 8) 0, v12 := hot (s % 8) 1,
          v13 := hot (s % 8) 2, v14 := hot (s % 8) 3, v15 := hot (s % 8) 4, v16 := hot (s % 8) 5,
          v17 := hot (s % 8) 6, v18 := hot (s % 8) 7, v19 := hot (s / 8 % 4) 0,
          v20 := hot (s / 8 % 4) 1, v21 := hot (s / 8 % 4) 2, v22 := hot (s / 8 % 4) 3,
          v23 := moved E s 0, v24 := moved E s 1, v25 := moved E s 2, v26 := moved E s 3,
          v27 := moved E s 4, v28 := moved E s 5, v29 := moved E s 6, v30 := moved E s 7,
          v31 := shiftedByte E s 0, v32 := shiftedByte E s 1, v33 := shiftedByte E s 2,
          v34 := shiftedByte E s 3, v35 := shiftedByte E s 4, v36 := shiftedByte E s 5,
          v37 := shiftedByte E s 6, v38 := quot E s 7, v39 := rest E s 0, v40 := rest E s 1,
          v41 := rest E s 2, v42 := rest E s 3, v43 := rest E s 4, v44 := rest E s 5,
          v45 := rest E s 6, v46 := rest E s 7, v47 := quot E s 0, v48 := quot E s 1,
          v49 := quot E s 2, v50 := quot E s 3, v51 := quot E s 4, v52 := quot E s 5,
          v53 := quot E s 6, v54 := quot E s 7, v55 := m, v56 := bitOf s 0, v57 := bitOf s 1,
          v58 := bitOf s 2, v59 := bitOf s 3, v60 := bitOf s 4, v61 := bitOf s 5,
          v62 := bitOf s 6, v63 := bitOf s 7, v66 := 0, v67 := 0, v68 := 0, v69 := 1, v70 := 2,
          v71 := 0, v72 := 0, v73 := 0, v74 := 0, v75 := flag zero, v76 := 0, v77 := 0, v78 := 0,
          v79 := 0, v80 := limb zero ((31 - s : ℕ) : F), v81 := 0, v82 := 0, v83 := 0, v84 := 0,
          v85 := x0, v86 := x1, v87 := x2, v88 := x3, v89 := 0, v431 := 5, v432 := 8, v433 := r,
          v434 := 0 }, ?_, rfl, rfl⟩
      simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        Chips.CloClz.byte_shr_carry.rel, sub_zero, mul_one, one_mul]
      repeat' apply And.intro
      all_goals first | with_reducible assumption | exact limb_le (Nat.le_of_lt_succ
        (small.trans (by decide))) | exact Nat.le_of_lt_succ (small.trans (by decide)) |
        exact mul_zero _ | exact zero_mul _ | exact result_gate _ _ | fill_shift hE
  obtain ⟨w, hw, hz, eb⟩ := row
  have h := clz_computes_alu w hw
  rw [eb, hb.2, hz] at h
  refine ⟨w, hw, hz, eb ▸ hb, ?_⟩
  cases zero <;> exact h
end

section
open Chips.CloClzClo.CloClzClo_is_clo

/-- Every operand has a satisfying CLO row. -/
theorem clo_exists (b : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.CLO b 0) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨y0, y1, y2, y3, e0, e1, e2, e3⟩ : ∃ y0 y1 y2 y3 : F, x0 + y0 - 255 = 0 ∧
      x1 + y1 - 255 = 0 ∧ x2 + y2 - 255 = 0 ∧ x3 + y3 - 255 = 0 :=
    ⟨255 - x0, 255 - x1, 255 - x2, 255 - x3, by ring, by ring, by ring, by ring⟩
  have hy := complement hb e0 e1 e2 e3
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hy
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [x0, x1, x2, x3] := by
    by_cases h : toWord [y0, y1, y2, y3] = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs (h ▸ encodes_limbs hy0 hy1 hy2 hy3 rfl)
      refine ⟨
        { v0 := 0, v1 := 4, v2 := 32, v3 := 0, v4 := 0, v5 := 0, v6 := 0, v7 := 0, v8 := 0,
          v9 := 0, v10 := 1, v11 := 0, v12 := 0, v13 := 0, v14 := 0, v15 := 0, v16 := 0,
          v17 := 0, v18 := 0, v19 := 0, v20 := 0, v21 := 0, v22 := 0, v23 := 0, v24 := 0,
          v25 := 0, v26 := 0, v27 := 0, v28 := 0, v29 := 0, v30 := 0, v31 := 0, v32 := 0,
          v33 := 0, v34 := 0, v35 := 0, v36 := 0, v37 := 0, v38 := 0, v39 := 0, v40 := 0,
          v41 := 0, v42 := 0, v43 := 0, v44 := 0, v45 := 0, v46 := 0, v47 := 0, v48 := 0,
          v49 := 0, v50 := 0, v51 := 0, v52 := 0, v53 := 0, v54 := 0, v55 := 0, v56 := 0,
          v57 := 0, v58 := 0, v59 := 0, v60 := 0, v61 := 0, v62 := 0, v63 := 0, v66 := 0,
          v67 := 0, v68 := 0, v69 := 1, v70 := 2, v71 := 0, v72 := 0, v73 := 0, v74 := 0,
          v75 := flag zero, v76 := 0, v77 := 0, v78 := 0, v79 := 0, v80 := limb zero 32, v81 := 0,
          v82 := 0, v83 := 0, v84 := 0, v85 := x0, v86 := x1, v87 := x2, v88 := x3, v89 := 0,
          v431 := 5, v432 := 8, v433 := 0, v434 := 0 }, ?_, rfl, rfl⟩
      simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        Chips.CloClzClo.byte_shr_carry.rel]
      cases zero <;> simp only [flag, limb, Bool.false_eq_true, ite_true, ite_false] <;>
        repeat' apply And.intro
      all_goals first | with_reducible assumption | exact idle_shift | decide
    · obtain ⟨s, hs, one0, one1, one2, one3⟩ := leading hy0 hy1 hy2 hy3 h
      obtain ⟨r, m, _, hr, hm, sign, _⟩ := maskWitness hy3
      replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
      have hE := bytes_le hy0 hy1 hy2 hy3 zero_byte zero_byte zero_byte zero_byte
      have small : ((31 - s : ℕ) : F).val < 33 := by rw [val_nat (by omega)]; omega
      have low := count_bits hs
      let E := bytes y0 y1 y2 y3 0 0 0 0
      refine ⟨
        { v0 := 0, v1 := 4, v2 := ((31 - s : ℕ) : F), v3 := 0, v4 := 0, v5 := 0, v6 := y0,
          v7 := y1, v8 := y2, v9 := y3, v10 := 0, v11 := hot (s % 8) 0, v12 := hot (s % 8) 1,
          v13 := hot (s % 8) 2, v14 := hot (s % 8) 3, v15 := hot (s % 8) 4, v16 := hot (s % 8) 5,
          v17 := hot (s % 8) 6, v18 := hot (s % 8) 7, v19 := hot (s / 8 % 4) 0,
          v20 := hot (s / 8 % 4) 1, v21 := hot (s / 8 % 4) 2, v22 := hot (s / 8 % 4) 3,
          v23 := moved E s 0, v24 := moved E s 1, v25 := moved E s 2, v26 := moved E s 3,
          v27 := moved E s 4, v28 := moved E s 5, v29 := moved E s 6, v30 := moved E s 7,
          v31 := shiftedByte E s 0, v32 := shiftedByte E s 1, v33 := shiftedByte E s 2,
          v34 := shiftedByte E s 3, v35 := shiftedByte E s 4, v36 := shiftedByte E s 5,
          v37 := shiftedByte E s 6, v38 := quot E s 7, v39 := rest E s 0, v40 := rest E s 1,
          v41 := rest E s 2, v42 := rest E s 3, v43 := rest E s 4, v44 := rest E s 5,
          v45 := rest E s 6, v46 := rest E s 7, v47 := quot E s 0, v48 := quot E s 1,
          v49 := quot E s 2, v50 := quot E s 3, v51 := quot E s 4, v52 := quot E s 5,
          v53 := quot E s 6, v54 := quot E s 7, v55 := m, v56 := bitOf s 0, v57 := bitOf s 1,
          v58 := bitOf s 2, v59 := bitOf s 3, v60 := bitOf s 4, v61 := bitOf s 5,
          v62 := bitOf s 6, v63 := bitOf s 7, v66 := 0, v67 := 0, v68 := 0, v69 := 1, v70 := 2,
          v71 := 0, v72 := 0, v73 := 0, v74 := 0, v75 := flag zero, v76 := 0, v77 := 0, v78 := 0,
          v79 := 0, v80 := limb zero ((31 - s : ℕ) : F), v81 := 0, v82 := 0, v83 := 0, v84 := 0,
          v85 := x0, v86 := x1, v87 := x2, v88 := x3, v89 := 0, v431 := 5, v432 := 8, v433 := r,
          v434 := 0 }, ?_, rfl, rfl⟩
      simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
        Chips.CloClzClo.byte_shr_carry.rel, sub_zero, mul_one, one_mul]
      repeat' apply And.intro
      all_goals first | with_reducible assumption | exact limb_le (Nat.le_of_lt_succ
        (small.trans (by decide))) | exact Nat.le_of_lt_succ (small.trans (by decide)) |
        exact mul_zero _ | exact zero_mul _ | exact result_gate _ _ | fill_shift hE
  obtain ⟨w, hw, hz, eb⟩ := row
  have h := clo_computes_alu w hw
  rw [eb, hb.2, hz] at h
  refine ⟨w, hw, hz, eb ▸ hb, ?_⟩
  cases zero <;> exact h
end

end ZirenDet.Bridge.Integer
