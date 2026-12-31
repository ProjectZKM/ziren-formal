import Projects.Ziren.ZkmCoreMachine.Integer.ShiftRight
import Projects.Ziren.ZkmCoreMachine.Integer.ShiftWitness

/-! Right-shift rows for every operand and amount. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu

attribute [local irreducible] digit bitOf hot moved quot rest shiftedByte

section
open Chips.ShiftRight.ShiftRight_is_srl

set_option maxHeartbeats 400000 in
/-- Every operand pair has a satisfying SRL row. -/
theorem srl_exists (b : Isa.W) (c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.SRL b c) := by
  have hb := encodes_digits b
  have hc := encodes_digits c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536),
        digit (b.toNat / 16777216)] ∧
      in_mem_read_1_val w = [digit c.toNat, digit (c.toNat / 256), digit (c.toNat / 65536),
        digit (c.toNat / 16777216)] := by
    let x := b.toNat
    let n := c.toNat % 256
    have hn : n ≤ 255 := by omega
    obtain ⟨m, r, hm, hr, sign⟩ := sign_witness (x / 16777216)
    have hE := bytes_le (digit_le x) (digit_le (x / 256)) (digit_le (x / 65536))
      (digit_le (x / 16777216)) (e4 := 0) (e5 := 0) (e6 := 0) (e7 := 0) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    let E := bytes (digit x) (digit (x / 256)) (digit (x / 65536)) (digit (x / 16777216))
      0 0 0 0
    refine ⟨
      { v0 := 0, v1 := 4, v2 := hot (n % 8) 0, v3 := hot (n % 8) 1, v4 := hot (n % 8) 2,
        v5 := hot (n % 8) 3, v6 := hot (n % 8) 4, v7 := hot (n % 8) 5, v8 := hot (n % 8) 6,
        v9 := hot (n % 8) 7, v10 := hot (n / 8 % 4) 0, v11 := hot (n / 8 % 4) 1,
        v12 := hot (n / 8 % 4) 2, v13 := hot (n / 8 % 4) 3, v14 := moved E n 0,
        v15 := moved E n 1, v16 := moved E n 2, v17 := moved E n 3, v18 := moved E n 4,
        v19 := moved E n 5, v20 := moved E n 6, v21 := moved E n 7, v22 := shiftedByte E n 0,
        v23 := shiftedByte E n 1, v24 := shiftedByte E n 2, v25 := shiftedByte E n 3,
        v26 := shiftedByte E n 4, v27 := shiftedByte E n 5, v28 := shiftedByte E n 6,
        v29 := quot E n 7, v30 := rest E n 0, v31 := rest E n 1, v32 := rest E n 2,
        v33 := rest E n 3, v34 := rest E n 4, v35 := rest E n 5, v36 := rest E n 6,
        v37 := rest E n 7, v38 := quot E n 0, v39 := quot E n 1, v40 := quot E n 2,
        v41 := quot E n 3, v42 := quot E n 4, v43 := quot E n 5, v44 := quot E n 6,
        v45 := quot E n 7, v46 := m, v47 := bitOf n 0, v48 := bitOf n 1, v49 := bitOf n 2,
        v50 := bitOf n 3, v51 := bitOf n 4, v52 := bitOf n 5, v53 := bitOf n 6, v54 := bitOf n 7,
        v59 := 0, v60 := 0, v61 := 0, v62 := 1, v63 := 2, v64 := 3, v65 := flag zero, v66 := 0,
        v67 := 0, v68 := 0, v69 := 0, v70 := limb zero (shiftedByte E n 0),
        v71 := limb zero (shiftedByte E n 1), v72 := limb zero (shiftedByte E n 2),
        v73 := limb zero (shiftedByte E n 3), v74 := 0, v75 := digit x, v76 := digit (x / 256),
        v77 := digit (x / 65536), v78 := digit (x / 16777216), v79 := 0, v80 := digit c.toNat,
        v81 := digit (c.toNat / 256), v82 := digit (c.toNat / 65536),
        v83 := digit (c.toNat / 16777216), v84 := 0, v421 := r, v422 := 5, v423 := 8, v424 := 0 },
          ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      Chips.ShiftRight.byte_shr_carry.rel]
    fill_shift hE
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := srl_computes_alu w hw
  rw [eb, ec, hb.2, hc.2, hz] at h
  refine ⟨w, hw, hz, eb ▸ hb, ec ▸ hc, ?_⟩
  cases zero <;> exact h
end

section
open Chips.ShiftRight.ShiftRight_is_sra

set_option maxHeartbeats 400000 in
/-- Every operand pair has a satisfying SRA row. -/
theorem sra_exists (b : Isa.W) (c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.SRA b c) := by
  have hb := encodes_digits b
  have hc := encodes_digits c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536),
        digit (b.toNat / 16777216)] ∧
      in_mem_read_1_val w = [digit c.toNat, digit (c.toNat / 256), digit (c.toNat / 65536),
        digit (c.toNat / 16777216)] := by
    let x := b.toNat
    let n := c.toNat % 256
    have hn : n ≤ 255 := by omega
    obtain ⟨m, r, hm, hr, sign⟩ := sign_witness (x / 16777216)
    have small : (m * 255).val ≤ 255 := by rcases bit hm with h | h <;> rw [h] <;> decide
    have hE := bytes_le (digit_le x) (digit_le (x / 256)) (digit_le (x / 65536))
      (digit_le (x / 16777216)) small small small small
    let E := bytes (digit x) (digit (x / 256)) (digit (x / 65536)) (digit (x / 16777216))
      (m * 255) (m * 255) (m * 255) (m * 255)
    refine ⟨
      { v0 := 0, v1 := 4, v2 := hot (n % 8) 0, v3 := hot (n % 8) 1, v4 := hot (n % 8) 2,
        v5 := hot (n % 8) 3, v6 := hot (n % 8) 4, v7 := hot (n % 8) 5, v8 := hot (n % 8) 6,
        v9 := hot (n % 8) 7, v10 := hot (n / 8 % 4) 0, v11 := hot (n / 8 % 4) 1,
        v12 := hot (n / 8 % 4) 2, v13 := hot (n / 8 % 4) 3, v14 := moved E n 0,
        v15 := moved E n 1, v16 := moved E n 2, v17 := moved E n 3, v18 := moved E n 4,
        v19 := moved E n 5, v20 := moved E n 6, v21 := moved E n 7, v22 := shiftedByte E n 0,
        v23 := shiftedByte E n 1, v24 := shiftedByte E n 2, v25 := shiftedByte E n 3,
        v26 := shiftedByte E n 4, v27 := shiftedByte E n 5, v28 := shiftedByte E n 6,
        v29 := quot E n 7, v30 := rest E n 0, v31 := rest E n 1, v32 := rest E n 2,
        v33 := rest E n 3, v34 := rest E n 4, v35 := rest E n 5, v36 := rest E n 6,
        v37 := rest E n 7, v38 := quot E n 0, v39 := quot E n 1, v40 := quot E n 2,
        v41 := quot E n 3, v42 := quot E n 4, v43 := quot E n 5, v44 := quot E n 6,
        v45 := quot E n 7, v46 := m, v47 := bitOf n 0, v48 := bitOf n 1, v49 := bitOf n 2,
        v50 := bitOf n 3, v51 := bitOf n 4, v52 := bitOf n 5, v53 := bitOf n 6, v54 := bitOf n 7,
        v59 := 0, v60 := 0, v61 := 0, v62 := 1, v63 := 2, v64 := 3, v65 := flag zero, v66 := 0,
        v67 := 0, v68 := 0, v69 := 0, v70 := limb zero (shiftedByte E n 0),
        v71 := limb zero (shiftedByte E n 1), v72 := limb zero (shiftedByte E n 2),
        v73 := limb zero (shiftedByte E n 3), v74 := 0, v75 := digit x, v76 := digit (x / 256),
        v77 := digit (x / 65536), v78 := digit (x / 16777216), v79 := 0, v80 := digit c.toNat,
        v81 := digit (c.toNat / 256), v82 := digit (c.toNat / 65536),
        v83 := digit (c.toNat / 16777216), v84 := 0, v429 := r, v430 := 5, v431 := 8, v432 := 0 },
          ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      Chips.ShiftRight.byte_shr_carry.rel]
    fill_shift hE
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := sra_computes_alu w hw
  rw [eb, ec, hb.2, hc.2, hz] at h
  refine ⟨w, hw, hz, eb ▸ hb, ec ▸ hc, ?_⟩
  cases zero <;> exact h
end

section
open Chips.ShiftRight.ShiftRight_is_ror

set_option maxHeartbeats 400000 in
/-- Every operand pair has a satisfying ROR row. -/
theorem ror_exists (b : Isa.W) (c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.ROR b c) := by
  have hb := encodes_digits b
  have hc := encodes_digits c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536),
        digit (b.toNat / 16777216)] ∧
      in_mem_read_1_val w = [digit c.toNat, digit (c.toNat / 256), digit (c.toNat / 65536),
        digit (c.toNat / 16777216)] := by
    let x := b.toNat
    let n := c.toNat % 256
    have hn : n ≤ 255 := by omega
    obtain ⟨m, r, hm, hr, sign⟩ := sign_witness (x / 16777216)
    have hE := bytes_le (digit_le x) (digit_le (x / 256)) (digit_le (x / 65536))
      (digit_le (x / 16777216)) (digit_le x) (digit_le (x / 256)) (digit_le (x / 65536))
      (digit_le (x / 16777216))
    let E := bytes (digit x) (digit (x / 256)) (digit (x / 65536)) (digit (x / 16777216))
      (digit x) (digit (x / 256)) (digit (x / 65536)) (digit (x / 16777216))
    refine ⟨
      { v0 := 0, v1 := 4, v2 := hot (n % 8) 0, v3 := hot (n % 8) 1, v4 := hot (n % 8) 2,
        v5 := hot (n % 8) 3, v6 := hot (n % 8) 4, v7 := hot (n % 8) 5, v8 := hot (n % 8) 6,
        v9 := hot (n % 8) 7, v10 := hot (n / 8 % 4) 0, v11 := hot (n / 8 % 4) 1,
        v12 := hot (n / 8 % 4) 2, v13 := hot (n / 8 % 4) 3, v14 := moved E n 0,
        v15 := moved E n 1, v16 := moved E n 2, v17 := moved E n 3, v18 := moved E n 4,
        v19 := moved E n 5, v20 := moved E n 6, v21 := moved E n 7, v22 := shiftedByte E n 0,
        v23 := shiftedByte E n 1, v24 := shiftedByte E n 2, v25 := shiftedByte E n 3,
        v26 := shiftedByte E n 4, v27 := shiftedByte E n 5, v28 := shiftedByte E n 6,
        v29 := quot E n 7, v30 := rest E n 0, v31 := rest E n 1, v32 := rest E n 2,
        v33 := rest E n 3, v34 := rest E n 4, v35 := rest E n 5, v36 := rest E n 6,
        v37 := rest E n 7, v38 := quot E n 0, v39 := quot E n 1, v40 := quot E n 2,
        v41 := quot E n 3, v42 := quot E n 4, v43 := quot E n 5, v44 := quot E n 6,
        v45 := quot E n 7, v46 := m, v47 := bitOf n 0, v48 := bitOf n 1, v49 := bitOf n 2,
        v50 := bitOf n 3, v51 := bitOf n 4, v52 := bitOf n 5, v53 := bitOf n 6, v54 := bitOf n 7,
        v59 := 0, v60 := 0, v61 := 0, v62 := 1, v63 := 2, v64 := 3, v65 := flag zero, v66 := 0,
        v67 := 0, v68 := 0, v69 := 0, v70 := limb zero (shiftedByte E n 0),
        v71 := limb zero (shiftedByte E n 1), v72 := limb zero (shiftedByte E n 2),
        v73 := limb zero (shiftedByte E n 3), v74 := 0, v75 := digit x, v76 := digit (x / 256),
        v77 := digit (x / 65536), v78 := digit (x / 16777216), v79 := 0, v80 := digit c.toNat,
        v81 := digit (c.toNat / 256), v82 := digit (c.toNat / 65536),
        v83 := digit (c.toNat / 16777216), v84 := 0, v425 := r, v426 := 5, v427 := 8, v428 := 0 },
          ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      Chips.ShiftRight.byte_shr_carry.rel]
    fill_shift hE
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := ror_computes_alu w hw
  rw [eb, ec, hb.2, hc.2, hz] at h
  refine ⟨w, hw, hz, eb ▸ hb, ec ▸ hc, ?_⟩
  cases zero <;> exact h
end

section
open Chips.ShiftRightImm.ShiftRightImm_is_srl

set_option maxHeartbeats 400000 in
/-- Every register value and five-bit amount has a satisfying SRL row. -/
theorem srl_imm_exists (b : Isa.W) (c : BitVec 5) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ in_program_op_c w = (c.toNat : F) ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.SRL b (c.setWidth 32))
        := by
  have hb := encodes_digits b
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536),
        digit (b.toNat / 16777216)] ∧
      in_program_op_c w = (c.toNat : F) := by
    let x := b.toNat
    let n := c.toNat
    have hn : n ≤ 255 := by have := c.isLt; omega
    obtain ⟨m, r, hm, hr, sign⟩ := sign_witness (x / 16777216)
    have hE := bytes_le (digit_le x) (digit_le (x / 256)) (digit_le (x / 65536))
      (digit_le (x / 16777216)) (e4 := 0) (e5 := 0) (e6 := 0) (e7 := 0) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    let E := bytes (digit x) (digit (x / 256)) (digit (x / 65536)) (digit (x / 16777216))
      0 0 0 0
    refine ⟨
      { v0 := 0, v1 := 4, v2 := hot (n % 8) 0, v3 := hot (n % 8) 1, v4 := hot (n % 8) 2,
        v5 := hot (n % 8) 3, v6 := hot (n % 8) 4, v7 := hot (n % 8) 5, v8 := hot (n % 8) 6,
        v9 := hot (n % 8) 7, v10 := hot (n / 8 % 4) 0, v11 := hot (n / 8 % 4) 1,
        v12 := hot (n / 8 % 4) 2, v13 := hot (n / 8 % 4) 3, v14 := moved E n 0,
        v15 := moved E n 1, v16 := moved E n 2, v17 := moved E n 3, v18 := moved E n 4,
        v19 := moved E n 5, v20 := moved E n 6, v21 := moved E n 7, v22 := shiftedByte E n 0,
        v23 := shiftedByte E n 1, v24 := shiftedByte E n 2, v25 := shiftedByte E n 3,
        v26 := shiftedByte E n 4, v27 := shiftedByte E n 5, v28 := shiftedByte E n 6,
        v29 := quot E n 7, v30 := rest E n 0, v31 := rest E n 1, v32 := rest E n 2,
        v33 := rest E n 3, v34 := rest E n 4, v35 := rest E n 5, v36 := rest E n 6,
        v37 := rest E n 7, v38 := quot E n 0, v39 := quot E n 1, v40 := quot E n 2,
        v41 := quot E n 3, v42 := quot E n 4, v43 := quot E n 5, v44 := quot E n 6,
        v45 := quot E n 7, v46 := m, v47 := bitOf n 0, v48 := bitOf n 1, v49 := bitOf n 2,
        v50 := bitOf n 3, v51 := bitOf n 4, v52 := bitOf n 5, v53 := bitOf n 6, v54 := bitOf n 7,
        v59 := 0, v60 := 0, v61 := 0, v62 := 1, v63 := 2, v64 := (n : F), v65 := flag zero,
        v66 := 0, v67 := 0, v68 := 0, v69 := 0, v70 := limb zero (shiftedByte E n 0),
        v71 := limb zero (shiftedByte E n 1), v72 := limb zero (shiftedByte E n 2),
        v73 := limb zero (shiftedByte E n 3), v74 := 0, v75 := digit x, v76 := digit (x / 256),
        v77 := digit (x / 65536), v78 := digit (x / 16777216), v79 := 0, v411 := r, v412 := 5,
        v413 := 8, v414 := 0 }, ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2,
      Chips.ShiftRightImm.byte_shr_carry.rel]
    fill_shift hE
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := srl_imm_computes_alu w hw
  rw [eb, hb.2, ec, hz, amount5] at h
  refine ⟨w, hw, hz, eb ▸ hb, ec, ?_⟩
  cases zero <;> exact h
end

section
open Chips.ShiftRightImm.ShiftRightImm_is_sra

set_option maxHeartbeats 400000 in
/-- Every register value and five-bit amount has a satisfying SRA row. -/
theorem sra_imm_exists (b : Isa.W) (c : BitVec 5) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ in_program_op_c w = (c.toNat : F) ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.SRA b (c.setWidth 32))
        := by
  have hb := encodes_digits b
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536),
        digit (b.toNat / 16777216)] ∧
      in_program_op_c w = (c.toNat : F) := by
    let x := b.toNat
    let n := c.toNat
    have hn : n ≤ 255 := by have := c.isLt; omega
    obtain ⟨m, r, hm, hr, sign⟩ := sign_witness (x / 16777216)
    have small : (m * 255).val ≤ 255 := by rcases bit hm with h | h <;> rw [h] <;> decide
    have hE := bytes_le (digit_le x) (digit_le (x / 256)) (digit_le (x / 65536))
      (digit_le (x / 16777216)) small small small small
    let E := bytes (digit x) (digit (x / 256)) (digit (x / 65536)) (digit (x / 16777216))
      (m * 255) (m * 255) (m * 255) (m * 255)
    refine ⟨
      { v0 := 0, v1 := 4, v2 := hot (n % 8) 0, v3 := hot (n % 8) 1, v4 := hot (n % 8) 2,
        v5 := hot (n % 8) 3, v6 := hot (n % 8) 4, v7 := hot (n % 8) 5, v8 := hot (n % 8) 6,
        v9 := hot (n % 8) 7, v10 := hot (n / 8 % 4) 0, v11 := hot (n / 8 % 4) 1,
        v12 := hot (n / 8 % 4) 2, v13 := hot (n / 8 % 4) 3, v14 := moved E n 0,
        v15 := moved E n 1, v16 := moved E n 2, v17 := moved E n 3, v18 := moved E n 4,
        v19 := moved E n 5, v20 := moved E n 6, v21 := moved E n 7, v22 := shiftedByte E n 0,
        v23 := shiftedByte E n 1, v24 := shiftedByte E n 2, v25 := shiftedByte E n 3,
        v26 := shiftedByte E n 4, v27 := shiftedByte E n 5, v28 := shiftedByte E n 6,
        v29 := quot E n 7, v30 := rest E n 0, v31 := rest E n 1, v32 := rest E n 2,
        v33 := rest E n 3, v34 := rest E n 4, v35 := rest E n 5, v36 := rest E n 6,
        v37 := rest E n 7, v38 := quot E n 0, v39 := quot E n 1, v40 := quot E n 2,
        v41 := quot E n 3, v42 := quot E n 4, v43 := quot E n 5, v44 := quot E n 6,
        v45 := quot E n 7, v46 := m, v47 := bitOf n 0, v48 := bitOf n 1, v49 := bitOf n 2,
        v50 := bitOf n 3, v51 := bitOf n 4, v52 := bitOf n 5, v53 := bitOf n 6, v54 := bitOf n 7,
        v59 := 0, v60 := 0, v61 := 0, v62 := 1, v63 := 2, v64 := (n : F), v65 := flag zero,
        v66 := 0, v67 := 0, v68 := 0, v69 := 0, v70 := limb zero (shiftedByte E n 0),
        v71 := limb zero (shiftedByte E n 1), v72 := limb zero (shiftedByte E n 2),
        v73 := limb zero (shiftedByte E n 3), v74 := 0, v75 := digit x, v76 := digit (x / 256),
        v77 := digit (x / 65536), v78 := digit (x / 16777216), v79 := 0, v419 := r, v420 := 5,
        v421 := 8, v422 := 0 }, ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2,
      Chips.ShiftRightImm.byte_shr_carry.rel]
    fill_shift hE
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := sra_imm_computes_alu w hw
  rw [eb, hb.2, ec, hz, amount5] at h
  refine ⟨w, hw, hz, eb ▸ hb, ec, ?_⟩
  cases zero <;> exact h
end

section
open Chips.ShiftRightImm.ShiftRightImm_is_ror

set_option maxHeartbeats 400000 in
/-- Every register value and five-bit amount has a satisfying ROR row. -/
theorem ror_imm_exists (b : Isa.W) (c : BitVec 5) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ in_program_op_c w = (c.toNat : F) ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.ROR b (c.setWidth 32))
        := by
  have hb := encodes_digits b
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536),
        digit (b.toNat / 16777216)] ∧
      in_program_op_c w = (c.toNat : F) := by
    let x := b.toNat
    let n := c.toNat
    have hn : n ≤ 255 := by have := c.isLt; omega
    obtain ⟨m, r, hm, hr, sign⟩ := sign_witness (x / 16777216)
    have hE := bytes_le (digit_le x) (digit_le (x / 256)) (digit_le (x / 65536))
      (digit_le (x / 16777216)) (digit_le x) (digit_le (x / 256)) (digit_le (x / 65536))
      (digit_le (x / 16777216))
    let E := bytes (digit x) (digit (x / 256)) (digit (x / 65536)) (digit (x / 16777216))
      (digit x) (digit (x / 256)) (digit (x / 65536)) (digit (x / 16777216))
    refine ⟨
      { v0 := 0, v1 := 4, v2 := hot (n % 8) 0, v3 := hot (n % 8) 1, v4 := hot (n % 8) 2,
        v5 := hot (n % 8) 3, v6 := hot (n % 8) 4, v7 := hot (n % 8) 5, v8 := hot (n % 8) 6,
        v9 := hot (n % 8) 7, v10 := hot (n / 8 % 4) 0, v11 := hot (n / 8 % 4) 1,
        v12 := hot (n / 8 % 4) 2, v13 := hot (n / 8 % 4) 3, v14 := moved E n 0,
        v15 := moved E n 1, v16 := moved E n 2, v17 := moved E n 3, v18 := moved E n 4,
        v19 := moved E n 5, v20 := moved E n 6, v21 := moved E n 7, v22 := shiftedByte E n 0,
        v23 := shiftedByte E n 1, v24 := shiftedByte E n 2, v25 := shiftedByte E n 3,
        v26 := shiftedByte E n 4, v27 := shiftedByte E n 5, v28 := shiftedByte E n 6,
        v29 := quot E n 7, v30 := rest E n 0, v31 := rest E n 1, v32 := rest E n 2,
        v33 := rest E n 3, v34 := rest E n 4, v35 := rest E n 5, v36 := rest E n 6,
        v37 := rest E n 7, v38 := quot E n 0, v39 := quot E n 1, v40 := quot E n 2,
        v41 := quot E n 3, v42 := quot E n 4, v43 := quot E n 5, v44 := quot E n 6,
        v45 := quot E n 7, v46 := m, v47 := bitOf n 0, v48 := bitOf n 1, v49 := bitOf n 2,
        v50 := bitOf n 3, v51 := bitOf n 4, v52 := bitOf n 5, v53 := bitOf n 6, v54 := bitOf n 7,
        v59 := 0, v60 := 0, v61 := 0, v62 := 1, v63 := 2, v64 := (n : F), v65 := flag zero,
        v66 := 0, v67 := 0, v68 := 0, v69 := 0, v70 := limb zero (shiftedByte E n 0),
        v71 := limb zero (shiftedByte E n 1), v72 := limb zero (shiftedByte E n 2),
        v73 := limb zero (shiftedByte E n 3), v74 := 0, v75 := digit x, v76 := digit (x / 256),
        v77 := digit (x / 65536), v78 := digit (x / 16777216), v79 := 0, v415 := r, v416 := 5,
        v417 := 8, v418 := 0 }, ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2,
      Chips.ShiftRightImm.byte_shr_carry.rel]
    fill_shift hE
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := ror_imm_computes_alu w hw
  rw [eb, hb.2, ec, hz, amount5] at h
  refine ⟨w, hw, hz, eb ▸ hb, ec, ?_⟩
  cases zero <;> exact h
end

end ZirenDet.Bridge.Integer
