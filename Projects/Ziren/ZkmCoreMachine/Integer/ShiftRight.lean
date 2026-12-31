import Projects.Ziren.ZkmCoreMachine.Integer.Shift
import ZirenDet.Chips.ShiftRight
import ZirenDet.Chips.ShiftRightImm

/-! SRL, SRA and ROR rows with a register or an immediate amount. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu
open Ziren.Lookup (InTable)

section
open Chips.ShiftRight.ShiftRight_is_srl

/-- An SRL row writes the logical right shift by the low five bits
of the amount, or zero for register zero. -/
theorem srl_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SRL (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    Chips.ShiftRight.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v65) fact! fact! fact! fact! fun hz => ?_
  change w.v65 = 0 at hz
  have value := shift_right (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (f0 := w.v2) (f1 := w.v3) (f2 := w.v4) (f3 := w.v5) (f4 := w.v6) (f5 := w.v7)
    (f6 := w.v8) (f7 := w.v9) (g0 := w.v10) (g1 := w.v11) (g2 := w.v12) (g3 := w.v13)
    (e0 := w.v75) (e1 := w.v76) (e2 := w.v77) (e3 := w.v78) (e4 := 0) (e5 := 0)
    (e6 := 0) (e7 := 0) (y0 := w.v14) (y1 := w.v15) (y2 := w.v16) (y3 := w.v17)
    (y4 := w.v18) (r0 := w.v22) (r1 := w.v23) (r2 := w.v24) (r3 := w.v25) (s0 := w.v38)
    (s1 := w.v39) (s2 := w.v40) (s3 := w.v41) (s4 := w.v42) (c0 := w.v30) (c1 := w.v31)
    (c2 := w.v32) (c3 := w.v33) (c4 := w.v34)
  repeat specialize value (by first | with_reducible assumption | rwa [sub_zero] |
    exact Nat.zero_le 255)
  rw [← low_amount (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (q5 := w.v52) (q6 := w.v53) (q7 := w.v54) (s := w.v80) (r1 := w.v81)
    (r2 := w.v82) (r3 := w.v83)
    fact! fact! fact! fact! fact! fact! fact! fact! fact!] at value
  have result {x r : F} (e : (w.v65 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [result (x := w.v70) (r := w.v22) fact!, result (x := w.v71) (r := w.v23) fact!,
    result (x := w.v72) (r := w.v24) fact!, result (x := w.v73) (r := w.v25) fact!]
  exact extension (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) value (srl_value _ _)
end

section
open Chips.ShiftRight.ShiftRight_is_sra

/-- An SRA row writes the arithmetic right shift by the low five bits
of the amount, or zero for register zero. -/
theorem sra_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SRA (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    Chips.ShiftRight.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v65) fact! fact! fact! fact! fun hz => ?_
  change w.v65 = 0 at hz
  obtain ⟨r, hr, e⟩ : ∃ r : F, r.val ≤ 127 ∧ w.v78 - (w.v46 * 128 + r) = 0 := ⟨_, fact!, fact!⟩
  have small : (w.v46 * 255).val ≤ 255 := by
    rcases bit (x := w.v46) fact! with h | h <;> rw [h] <;> decide
  have value := shift_right (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (f0 := w.v2) (f1 := w.v3) (f2 := w.v4) (f3 := w.v5) (f4 := w.v6) (f5 := w.v7)
    (f6 := w.v8) (f7 := w.v9) (g0 := w.v10) (g1 := w.v11) (g2 := w.v12) (g3 := w.v13)
    (e0 := w.v75) (e1 := w.v76) (e2 := w.v77) (e3 := w.v78) (e4 := w.v46 * 255) (e5 := w.v46 * 255)
    (e6 := w.v46 * 255) (e7 := w.v46 * 255) (y0 := w.v14) (y1 := w.v15) (y2 := w.v16) (y3 := w.v17)
    (y4 := w.v18) (r0 := w.v22) (r1 := w.v23) (r2 := w.v24) (r3 := w.v25) (s0 := w.v38)
    (s1 := w.v39) (s2 := w.v40) (s3 := w.v41) (s4 := w.v42) (c0 := w.v30) (c1 := w.v31)
    (c2 := w.v32) (c3 := w.v33) (c4 := w.v34)
  repeat specialize value fact!
  rw [← low_amount (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (q5 := w.v52) (q6 := w.v53) (q7 := w.v54) (s := w.v80) (r1 := w.v81)
    (r2 := w.v82) (r3 := w.v83)
    fact! fact! fact! fact! fact! fact! fact! fact! fact!] at value
  have lt := (BitVec.extractLsb' 0 5 (toWord [w.v80, w.v81, w.v82, w.v83])).isLt
  have result {x r : F} (e : (w.v65 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [result (x := w.v70) (r := w.v22) fact!, result (x := w.v71) (r := w.v23) fact!,
    result (x := w.v72) (r := w.v24) fact!, result (x := w.v73) (r := w.v25) fact!]
  exact extension (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) value (by
    rw [sign_bytes (e0 := w.v75) (e1 := w.v76) (e2 := w.v77) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) hr e]
    exact sra_value _ _ lt)
end

section
open Chips.ShiftRight.ShiftRight_is_ror

/-- A ROR row writes the right rotation by the low five bits
of the amount, or zero for register zero. -/
theorem ror_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.ROR (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    Chips.ShiftRight.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v65) fact! fact! fact! fact! fun hz => ?_
  change w.v65 = 0 at hz
  have value := shift_right (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (f0 := w.v2) (f1 := w.v3) (f2 := w.v4) (f3 := w.v5) (f4 := w.v6) (f5 := w.v7)
    (f6 := w.v8) (f7 := w.v9) (g0 := w.v10) (g1 := w.v11) (g2 := w.v12) (g3 := w.v13)
    (e0 := w.v75) (e1 := w.v76) (e2 := w.v77) (e3 := w.v78) (e4 := w.v75) (e5 := w.v76)
    (e6 := w.v77) (e7 := w.v78) (y0 := w.v14) (y1 := w.v15) (y2 := w.v16) (y3 := w.v17)
    (y4 := w.v18) (r0 := w.v22) (r1 := w.v23) (r2 := w.v24) (r3 := w.v25) (s0 := w.v38)
    (s1 := w.v39) (s2 := w.v40) (s3 := w.v41) (s4 := w.v42) (c0 := w.v30) (c1 := w.v31)
    (c2 := w.v32) (c3 := w.v33) (c4 := w.v34)
  repeat specialize value fact!
  rw [← low_amount (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (q5 := w.v52) (q6 := w.v53) (q7 := w.v54) (s := w.v80) (r1 := w.v81)
    (r2 := w.v82) (r3 := w.v83)
    fact! fact! fact! fact! fact! fact! fact! fact! fact!] at value
  have lt := (BitVec.extractLsb' 0 5 (toWord [w.v80, w.v81, w.v82, w.v83])).isLt
  have result {x r : F} (e : (w.v65 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [result (x := w.v70) (r := w.v22) fact!, result (x := w.v71) (r := w.v23) fact!,
    result (x := w.v72) (r := w.v24) fact!, result (x := w.v73) (r := w.v25) fact!]
  exact extension (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) value (by
    rw [← toNat_word (by assumption) (by assumption) (by assumption) (by assumption)]
    exact ror_value _ _ lt)
end

section
open Chips.ShiftRightImm.ShiftRightImm_is_srl

/-- An SRL row with an immediate amount writes the logical right shift by the low five bits
of the amount, or zero for register zero. -/
theorem srl_imm_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SRL (toWord (in_mem_read_0_val w)) (toWord [in_program_op_c w, 0, 0, 0])
      else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2,
    Chips.ShiftRightImm.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v65) fact! fact! fact! fact! fun hz => ?_
  change w.v65 = 0 at hz
  have value := shift_right (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (f0 := w.v2) (f1 := w.v3) (f2 := w.v4) (f3 := w.v5) (f4 := w.v6) (f5 := w.v7)
    (f6 := w.v8) (f7 := w.v9) (g0 := w.v10) (g1 := w.v11) (g2 := w.v12) (g3 := w.v13)
    (e0 := w.v75) (e1 := w.v76) (e2 := w.v77) (e3 := w.v78) (e4 := 0) (e5 := 0)
    (e6 := 0) (e7 := 0) (y0 := w.v14) (y1 := w.v15) (y2 := w.v16) (y3 := w.v17)
    (y4 := w.v18) (r0 := w.v22) (r1 := w.v23) (r2 := w.v24) (r3 := w.v25) (s0 := w.v38)
    (s1 := w.v39) (s2 := w.v40) (s3 := w.v41) (s4 := w.v42) (c0 := w.v30) (c1 := w.v31)
    (c2 := w.v32) (c3 := w.v33) (c4 := w.v34)
  repeat specialize value (by first | with_reducible assumption | rwa [sub_zero] |
    exact Nat.zero_le 255)
  rw [← low_amount (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (q5 := w.v52) (q6 := w.v53) (q7 := w.v54) (s := w.v64) (r1 := 0) (r2 := 0)
    (r3 := 0)
    fact! fact! fact! fact! fact! fact! fact! fact! fact!] at value
  have result {x r : F} (e : (w.v65 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [result (x := w.v70) (r := w.v22) fact!, result (x := w.v71) (r := w.v23) fact!,
    result (x := w.v72) (r := w.v24) fact!, result (x := w.v73) (r := w.v25) fact!]
  exact extension (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) value (srl_value _ _)
end

section
open Chips.ShiftRightImm.ShiftRightImm_is_sra

/-- An SRA row with an immediate amount writes the arithmetic right shift by the low five bits
of the amount, or zero for register zero. -/
theorem sra_imm_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SRA (toWord (in_mem_read_0_val w)) (toWord [in_program_op_c w, 0, 0, 0])
      else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2,
    Chips.ShiftRightImm.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v65) fact! fact! fact! fact! fun hz => ?_
  change w.v65 = 0 at hz
  obtain ⟨r, hr, e⟩ : ∃ r : F, r.val ≤ 127 ∧ w.v78 - (w.v46 * 128 + r) = 0 := ⟨_, fact!, fact!⟩
  have small : (w.v46 * 255).val ≤ 255 := by
    rcases bit (x := w.v46) fact! with h | h <;> rw [h] <;> decide
  have value := shift_right (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (f0 := w.v2) (f1 := w.v3) (f2 := w.v4) (f3 := w.v5) (f4 := w.v6) (f5 := w.v7)
    (f6 := w.v8) (f7 := w.v9) (g0 := w.v10) (g1 := w.v11) (g2 := w.v12) (g3 := w.v13)
    (e0 := w.v75) (e1 := w.v76) (e2 := w.v77) (e3 := w.v78) (e4 := w.v46 * 255) (e5 := w.v46 * 255)
    (e6 := w.v46 * 255) (e7 := w.v46 * 255) (y0 := w.v14) (y1 := w.v15) (y2 := w.v16) (y3 := w.v17)
    (y4 := w.v18) (r0 := w.v22) (r1 := w.v23) (r2 := w.v24) (r3 := w.v25) (s0 := w.v38)
    (s1 := w.v39) (s2 := w.v40) (s3 := w.v41) (s4 := w.v42) (c0 := w.v30) (c1 := w.v31)
    (c2 := w.v32) (c3 := w.v33) (c4 := w.v34)
  repeat specialize value fact!
  rw [← low_amount (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (q5 := w.v52) (q6 := w.v53) (q7 := w.v54) (s := w.v64) (r1 := 0) (r2 := 0)
    (r3 := 0)
    fact! fact! fact! fact! fact! fact! fact! fact! fact!] at value
  have lt := (BitVec.extractLsb' 0 5 (toWord [w.v64, 0, 0, 0])).isLt
  have result {x r : F} (e : (w.v65 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [result (x := w.v70) (r := w.v22) fact!, result (x := w.v71) (r := w.v23) fact!,
    result (x := w.v72) (r := w.v24) fact!, result (x := w.v73) (r := w.v25) fact!]
  exact extension (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) value (by
    rw [sign_bytes (e0 := w.v75) (e1 := w.v76) (e2 := w.v77) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) hr e]
    exact sra_value _ _ lt)
end

section
open Chips.ShiftRightImm.ShiftRightImm_is_ror

/-- A ROR row with an immediate amount writes the right rotation by the low five bits
of the amount, or zero for register zero. -/
theorem ror_imm_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.ROR (toWord (in_mem_read_0_val w)) (toWord [in_program_op_c w, 0, 0, 0])
      else 0) := by
  simp only [constraints, constraints_0, constraints_1, constraints_2,
    Chips.ShiftRightImm.byte_shr_carry.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v65) fact! fact! fact! fact! fun hz => ?_
  change w.v65 = 0 at hz
  have value := shift_right (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (f0 := w.v2) (f1 := w.v3) (f2 := w.v4) (f3 := w.v5) (f4 := w.v6) (f5 := w.v7)
    (f6 := w.v8) (f7 := w.v9) (g0 := w.v10) (g1 := w.v11) (g2 := w.v12) (g3 := w.v13)
    (e0 := w.v75) (e1 := w.v76) (e2 := w.v77) (e3 := w.v78) (e4 := w.v75) (e5 := w.v76)
    (e6 := w.v77) (e7 := w.v78) (y0 := w.v14) (y1 := w.v15) (y2 := w.v16) (y3 := w.v17)
    (y4 := w.v18) (r0 := w.v22) (r1 := w.v23) (r2 := w.v24) (r3 := w.v25) (s0 := w.v38)
    (s1 := w.v39) (s2 := w.v40) (s3 := w.v41) (s4 := w.v42) (c0 := w.v30) (c1 := w.v31)
    (c2 := w.v32) (c3 := w.v33) (c4 := w.v34)
  repeat specialize value fact!
  rw [← low_amount (q0 := w.v47) (q1 := w.v48) (q2 := w.v49) (q3 := w.v50)
    (q4 := w.v51) (q5 := w.v52) (q6 := w.v53) (q7 := w.v54) (s := w.v64) (r1 := 0) (r2 := 0)
    (r3 := 0)
    fact! fact! fact! fact! fact! fact! fact! fact! fact!] at value
  have lt := (BitVec.extractLsb' 0 5 (toWord [w.v64, 0, 0, 0])).isLt
  have result {x r : F} (e : (w.v65 - 1) * (r - x) = 0) : x = r := by
    rw [hz] at e
    linear_combination e
  rw [result (x := w.v70) (r := w.v22) fact!, result (x := w.v71) (r := w.v23) fact!,
    result (x := w.v72) (r := w.v24) fact!, result (x := w.v73) (r := w.v25) fact!]
  exact extension (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) value (by
    rw [← toNat_word (by assumption) (by assumption) (by assumption) (by assumption)]
    exact ror_value _ _ lt)
end

end ZirenDet.Bridge.Integer
