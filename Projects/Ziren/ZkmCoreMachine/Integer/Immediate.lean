import Projects.Ziren.ZkmCoreMachine.Integer.Lift
import ZirenDet.Chips.AddSubImm
import ZirenDet.Chips.BitwiseImm
import ZirenDet.Chips.LtImm

/-! ADD, SUB, AND, OR, XOR, SLT and SLTU rows with an immediate operand. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord carries)
open ZirenDet.Bridge.Alu
open Ziren.Lookup (InTable Selector)
open private masked written signed from Projects.Ziren.ZkmCoreMachine.Alu.Lt
open private table idle maskWitness compareWitness gated from
  Projects.Ziren.ZkmCoreMachine.Alu.Existence

section
open Chips.AddSubImm.AddSubImm_is_add

/-- An ADD row with an immediate writes the sum modulo 2^32, or zero for register zero. -/
theorem add_imm_computes_alu (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.ADD (toWord (in_mem_read_0_val w)) (toWord (in_program_op_c w))
      else 0) := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨c0, c1, c2, c3⟩ := hc
  simp only [constraints, constraints_0] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v15) fact! fact! fact! fact! fun hz => ?_
  change w.v15 = 0 at hz
  have gate : w.v2 - (1 - w.v15) = 0 := by assumption
  replace gate : w.v2 = 1 := by
    rw [hz] at gate
    linear_combination gate
  simp only [gate, one_mul] at *
  refine encodes_limbs fact! fact! fact! fact! (Eq.symm ?_)
  exact carries (by assumption) (by assumption) (by assumption) (by assumption) c0 c1 c2 c3
    (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) rfl rfl rfl rfl
end

section
open Chips.AddSubImm.AddSubImm_is_sub

/-- A SUB row with an immediate writes the difference modulo 2^32, or zero for register zero. -/
theorem sub_imm_computes_alu (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SUB (toWord (in_mem_read_0_val w)) (toWord (in_program_op_c w))
      else 0) := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨c0, c1, c2, c3⟩ := hc
  simp only [constraints, constraints_0] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v15) fact! fact! fact! fact! fun hz => ?_
  change w.v15 = 0 at hz
  have gate : w.v3 - (1 - w.v15) = 0 := by assumption
  replace gate : w.v3 = 1 := by
    rw [hz] at gate
    linear_combination gate
  simp only [gate, one_mul] at *
  refine encodes_limbs fact! fact! fact! fact! (BitVec.eq_sub_iff_add_eq.mpr ?_)
  exact carries (by assumption) (by assumption) (by assumption) (by assumption) c0 c1 c2 c3
    (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) rfl rfl rfl rfl
end

section
open Chips.BitwiseImm.BitwiseImm_is_and

/-- An AND row with an immediate writes the bitwise conjunction, or zero for register zero. -/
theorem and_imm_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.AND (toWord (in_mem_read_0_val w)) (toWord (in_program_op_c w))
      else 0) := by
  simp only [constraints, constraints_0, Chips.BitwiseImm.byte_and.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v15) fact! fact! fact! fact! fun hz => ?_
  change w.v15 = 0 at hz
  have gate : w.v2 - (1 - w.v15) = 0 := by assumption
  replace gate : w.v2 = 1 := by
    rw [hz] at gate
    linear_combination gate
  simp only [gate, mul_one] at *
  exact lookups (k := .is_and) (by assumption) (by assumption) (by assumption) (by assumption)
end

section
open Chips.BitwiseImm.BitwiseImm_is_or

/-- An OR row with an immediate writes the bitwise disjunction, or zero for register zero. -/
theorem or_imm_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.OR (toWord (in_mem_read_0_val w)) (toWord (in_program_op_c w))
      else 0) := by
  simp only [constraints, constraints_0, Chips.BitwiseImm.byte_or.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v15) fact! fact! fact! fact! fun hz => ?_
  change w.v15 = 0 at hz
  have gate : w.v2 - (1 - w.v15) = 0 := by assumption
  replace gate : w.v2 = 1 := by
    rw [hz] at gate
    linear_combination gate
  simp only [gate, mul_one] at *
  exact lookups (k := .is_or) (by assumption) (by assumption) (by assumption) (by assumption)
end

section
open Chips.BitwiseImm.BitwiseImm_is_xor

/-- An XOR row with an immediate writes the bitwise exclusive or, or zero for register zero. -/
theorem xor_imm_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.XOR (toWord (in_mem_read_0_val w)) (toWord (in_program_op_c w))
      else 0) := by
  simp only [constraints, constraints_0, Chips.BitwiseImm.byte_xor.rel] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v15) fact! fact! fact! fact! fun hz => ?_
  change w.v15 = 0 at hz
  have gate : w.v2 - (1 - w.v15) = 0 := by assumption
  replace gate : w.v2 = 1 := by
    rw [hz] at gate
    linear_combination gate
  simp only [gate, mul_one] at *
  exact lookups (k := .is_xor) (by assumption) (by assumption) (by assumption) (by assumption)
end

/-- One limb of an addition with its outgoing carry. -/
private theorem carry {b c i : F} {n m k : ℕ} (hb : b.val = n % 256) (hc : c.val = m % 256)
    (hi : i = (k : F)) :
    (b + c - digit (n + m + k) + i) * (256 : F)⁻¹ = (((n % 256 + m % 256 + k) / 256 : ℕ) : F) := by
  apply (mul_inv_eq_iff_eq_mul₀ c256_ne).mpr
  have e : n % 256 + m % 256 + k =
      (n + m + k) % 256 + 256 * ((n % 256 + m % 256 + k) / 256) := by omega
  have h := congrArg (fun n : ℕ => (n : F)) e
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [← ZMod.natCast_zmod_val b, ← ZMod.natCast_zmod_val c, hb, hc, hi, digit]
  linear_combination h

private theorem carry_bit {n m k : ℕ} (hk : k ≤ 1) {x : F}
    (h : x = (((n % 256 + m % 256 + k) / 256 : ℕ) : F)) : x * (x - 1) = 0 := by
  have : (n % 256 + m % 256 + k) / 256 = 0 ∨ (n % 256 + m % 256 + k) / 256 = 1 := by omega
  rcases this with e | e <;> simp [h, e]

/-- The digits of a sum satisfy the four carry constraints. -/
theorem add_witness (x y : ℕ) :
    ∃ a0 a1 a2 a3 : F, a0.val ≤ 255 ∧ a1.val ≤ 255 ∧ a2.val ≤ 255 ∧ a3.val ≤ 255 ∧
      let k0 := (digit x + digit y - a0) * (256 : F)⁻¹
      let k1 := (digit (x / 256) + digit (y / 256) - a1 + k0) * (256 : F)⁻¹
      let k2 := (digit (x / 65536) + digit (y / 65536) - a2 + k1) * (256 : F)⁻¹
      let k3 := (digit (x / 16777216) + digit (y / 16777216) - a3 + k2) * (256 : F)⁻¹
      k0 * (k0 - 1) = 0 ∧ k1 * (k1 - 1) = 0 ∧ k2 * (k2 - 1) = 0 ∧ k3 * (k3 - 1) = 0 ∧
      toWord [a0,a1,a2,a3] = BitVec.ofNat 32 x + BitVec.ofNat 32 y := by
  have h0 := carry (i := 0) (digit_val x) (digit_val y) Nat.cast_zero.symm
  rw [add_zero] at h0
  have b0 : (x % 256 + y % 256 + 0) / 256 ≤ 1 := by omega
  have h1 := carry (digit_val (x / 256)) (digit_val (y / 256)) h0
  have b1 : (x / 256 % 256 + y / 256 % 256 + (x % 256 + y % 256 + 0) / 256) / 256 ≤ 1 := by omega
  have h2 := carry (digit_val (x / 65536)) (digit_val (y / 65536)) h1
  have b2 : (x / 65536 % 256 + y / 65536 % 256 +
    (x / 256 % 256 + y / 256 % 256 + (x % 256 + y % 256 + 0) / 256) / 256) / 256 ≤ 1 := by omega
  have h3 := carry (digit_val (x / 16777216)) (digit_val (y / 16777216)) h2
  refine ⟨_, _, _, _, digit_le _, digit_le _, digit_le _, digit_le _,
    carry_bit (by decide) h0, carry_bit b0 h1, carry_bit b1 h2, carry_bit b2 h3, ?_⟩
  rw [← (word_digits x).2, ← (word_digits y).2]
  exact (carries (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _)
    (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _) (digit_le _)
    (carry_bit (by decide) h0) (carry_bit b0 h1) (carry_bit b1 h2) (carry_bit b2 h3)
    rfl rfl rfl rfl).symm

section
open Chips.AddSubImm.AddSubImm_is_add

/-- Every register value and immediate has a satisfying ADD row. -/
theorem add_imm_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.ADD b c) := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, k0, k1, k2, k3, _⟩ := add_witness b.toNat c.toNat
  have hb := encodes_digits b
  have hc := encodes_digits c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [digit b.toNat, digit (b.toNat / 256), digit (b.toNat / 65536),
        digit (b.toNat / 16777216)] ∧
      in_program_op_c w = [digit c.toNat, digit (c.toNat / 256), digit (c.toNat / 65536),
        digit (c.toNat / 16777216)] := by
    refine ⟨{ v0 := 0, v1 := 4, v2 := 1 - flag zero, v3 := 0, v6 := 0, v7 := 0, v8 := 0, v9 := 1,
              v10 := 2, v11 := digit c.toNat, v12 := digit (c.toNat / 256),
              v13 := digit (c.toNat / 65536), v14 := digit (c.toNat / 16777216), v15 := flag zero,
              v16 := 0, v17 := 0, v18 := 0, v19 := 0, v20 := limb zero a0, v21 := limb zero a1,
              v22 := limb zero a2, v23 := limb zero a3, v24 := 0, v25 := digit b.toNat,
              v26 := digit (b.toNat / 256), v27 := digit (b.toNat / 65536),
              v28 := digit (b.toNat / 16777216), v29 := 0, v311 := 5, v312 := 8, v313 := 0 },
      ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0]
    cases zero <;> simp only [flag, limb, Bool.false_eq_true, ite_true, ite_false, sub_zero,
      one_mul, zero_mul, sub_self] <;> fill_row
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := add_imm_computes_alu w hw (by rw [ec]; exact hc.1)
  rw [eb, ec, hb.2, hc.2, hz] at h
  refine ⟨w, hw, hz, eb ▸ hb, ec ▸ hc, ?_⟩
  cases zero <;> exact h
end

section
open Chips.AddSubImm.AddSubImm_is_sub

/-- Every register value and immediate has a satisfying SUB row. -/
theorem sub_imm_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.SUB b c) := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, k0, k1, k2, k3, sum⟩ :=
    add_witness (b - c).toNat c.toNat
  have ha := encodes_digits (b - c)
  have hc := encodes_digits c
  have hb : Encodes [b0, b1, b2, b3] b := by
    refine encodes_limbs h0 h1 h2 h3 ?_
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_add_cancel] using sum
  let x := (b - c).toNat
  refine ⟨{ v0 := 0, v1 := 4, v2 := 0, v3 := 1 - flag zero, v6 := 0, v7 := 0, v8 := 0, v9 := 1,
            v10 := 2, v11 := digit c.toNat, v12 := digit (c.toNat / 256),
            v13 := digit (c.toNat / 65536), v14 := digit (c.toNat / 16777216), v15 := flag zero,
            v16 := 0, v17 := 0, v18 := 0, v19 := 0, v20 := limb zero (digit x),
            v21 := limb zero (digit (x / 256)), v22 := limb zero (digit (x / 65536)),
            v23 := limb zero (digit (x / 16777216)), v24 := 0, v25 := b0, v26 := b1, v27 := b2,
            v28 := b3, v29 := 0, v314 := 5, v315 := 8, v316 := 0 }, ?_, rfl, hb, hc, ?_⟩
  · simp only [constraints, constraints_0]
    cases zero <;> simp only [flag, limb, Bool.false_eq_true, ite_true, ite_false, sub_zero,
      one_mul, zero_mul, sub_self] <;> fill_row
  · cases zero
    · exact ha
    · exact encodes_zero
end

section
open Chips.BitwiseImm.BitwiseImm_is_and

/-- Every register value and immediate has a satisfying AND row. -/
theorem and_imm_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.AND b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  let r (x y : BitVec 8) : F := limb zero (cast (Ziren.Lookup.result x y .is_and))
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_program_op_c w = [cast y0, cast y1, cast y2, cast y3] := by
    refine ⟨{ v0 := 0, v1 := 4, v2 := 1 - flag zero, v6 := 0, v7 := 0, v8 := 0, v9 := 1, v10 := 2,
              v11 := cast y0, v12 := cast y1, v13 := cast y2, v14 := cast y3, v15 := flag zero,
              v16 := 0, v17 := 0, v18 := 0, v19 := 0, v20 := r x0 y0, v21 := r x1 y1,
              v22 := r x2 y2, v23 := r x3 y3, v24 := 0, v25 := cast x0, v26 := cast x1,
              v27 := cast x2, v28 := cast x3, v29 := 0, v317 := 5, v318 := 8, v319 := 0 },
      ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, Chips.BitwiseImm.byte_and.rel, r]
    cases zero <;> simp only [flag, limb, Bool.false_eq_true, ite_true, ite_false, sub_zero,
      mul_one, mul_zero, zero_mul, sub_self] <;> repeat' apply And.intro
    all_goals first | exact cast_le _ | exact table _ _ _ | exact idle nofun | decide
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := and_imm_computes_alu w hw
  rw [eb, ec, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, eb ▸ encodes_cast _ _ _ _, ec ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

section
open Chips.BitwiseImm.BitwiseImm_is_or

/-- Every register value and immediate has a satisfying OR row. -/
theorem or_imm_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.OR b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  let r (x y : BitVec 8) : F := limb zero (cast (Ziren.Lookup.result x y .is_or))
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_program_op_c w = [cast y0, cast y1, cast y2, cast y3] := by
    refine ⟨{ v0 := 0, v1 := 4, v2 := 1 - flag zero, v6 := 0, v7 := 0, v8 := 0, v9 := 1, v10 := 2,
              v11 := cast y0, v12 := cast y1, v13 := cast y2, v14 := cast y3, v15 := flag zero,
              v16 := 0, v17 := 0, v18 := 0, v19 := 0, v20 := r x0 y0, v21 := r x1 y1,
              v22 := r x2 y2, v23 := r x3 y3, v24 := 0, v25 := cast x0, v26 := cast x1,
              v27 := cast x2, v28 := cast x3, v29 := 0, v314 := 5, v315 := 8, v316 := 0 },
      ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, Chips.BitwiseImm.byte_or.rel, r]
    cases zero <;> simp only [flag, limb, Bool.false_eq_true, ite_true, ite_false, sub_zero,
      mul_one, mul_zero, zero_mul, sub_self] <;> repeat' apply And.intro
    all_goals first | exact cast_le _ | exact table _ _ _ | exact idle nofun | decide
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := or_imm_computes_alu w hw
  rw [eb, ec, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, eb ▸ encodes_cast _ _ _ _, ec ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

section
open Chips.BitwiseImm.BitwiseImm_is_xor

/-- Every register value and immediate has a satisfying XOR row. -/
theorem xor_imm_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.XOR b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  let r (x y : BitVec 8) : F := limb zero (cast (Ziren.Lookup.result x y .is_xor))
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_program_op_c w = [cast y0, cast y1, cast y2, cast y3] := by
    refine ⟨{ v0 := 0, v1 := 4, v2 := 1 - flag zero, v6 := 0, v7 := 0, v8 := 0, v9 := 1, v10 := 2,
              v11 := cast y0, v12 := cast y1, v13 := cast y2, v14 := cast y3, v15 := flag zero,
              v16 := 0, v17 := 0, v18 := 0, v19 := 0, v20 := r x0 y0, v21 := r x1 y1,
              v22 := r x2 y2, v23 := r x3 y3, v24 := 0, v25 := cast x0, v26 := cast x1,
              v27 := cast x2, v28 := cast x3, v29 := 0, v311 := 5, v312 := 8, v313 := 0 },
      ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, Chips.BitwiseImm.byte_xor.rel, r]
    cases zero <;> simp only [flag, limb, Bool.false_eq_true, ite_true, ite_false, sub_zero,
      mul_one, mul_zero, zero_mul, sub_self] <;> repeat' apply And.intro
    all_goals first | exact cast_le _ | exact table _ _ _ | exact idle nofun | decide
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := xor_imm_computes_alu w hw
  rw [eb, ec, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, eb ▸ encodes_cast _ _ _ _, ec ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

section
open Chips.LtImm.LtImm_is_sltu

/-- An SLTU row with an immediate writes the unsigned comparison, or zero for register zero. -/
theorem sltu_imm_computes_alu (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SLTU (toWord (in_mem_read_0_val w)) (toWord (in_program_op_c w))
      else 0) := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have hb : w.v37 = 0 := by assumption
  have hc : w.v38 = 0 := by assumption
  have sign : (w.v41 - 1) * (w.v37 + w.v38 - 1) = 0 := by assumption
  have hs : w.v41 = 1 := by
    rw [hb, hc] at sign
    linear_combination -sign
  have value : w.v18 - (1 - w.v13) * (w.v37 * (1 - w.v38) + w.v41 * w.v39) = 0 := by assumption
  rw [hb, hs, zero_mul, zero_add, one_mul] at value
  have cmp : w.v39 = if num w.v23 w.v24 w.v25 w.v26 < num w.v9 w.v10 w.v11 w.v12 then 1 else 0 := by
    apply compared (f0 := w.v28) (f1 := w.v29) (f2 := w.v30) (f3 := w.v31) (e := w.v40)
      (i := w.v34) (x := w.v42) (y := w.v43) <;> assumption
  have r : out_mem_write_1_val w = [w.v18, 0, 0, 0] := by
    simp only [out_mem_write_1_val, List.cons.injEq, and_true, true_and]
    exact ⟨fact!, fact!, fact!⟩
  rw [r]
  have h := written value fact! cmp
  simpa [Isa.alu, Isa.Opc.ADD, Isa.Opc.SUB, Isa.Opc.AND, Isa.Opc.OR, Isa.Opc.XOR, Isa.Opc.NOR,
    Isa.Opc.SLT, Isa.Opc.SLTU, BitVec.ult, in_program_op_a_0, in_mem_read_0_val,
    in_program_op_c, toNat_word, *] using h
end

section
open Chips.LtImm.LtImm_is_slt

/-- An SLT row with an immediate writes the signed two's complement comparison, or zero for
register zero. -/
theorem slt_imm_computes_alu (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SLT (toWord (in_mem_read_0_val w)) (toWord (in_program_op_c w))
      else 0) := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  obtain ⟨mb, vb⟩ := masked (b := w.v26) (m := w.v32) (h := w.v339) (msb := w.v35) fact! fact!
    fact! fact!
  obtain ⟨mc, vc⟩ := masked (b := w.v12) (m := w.v33) (h := w.v340) (msb := w.v36) fact! fact!
    fact! fact!
  have xb : w.v37 - w.v35 = 0 := by assumption
  have xc : w.v38 - w.v36 = 0 := by assumption
  replace xb := (sub_eq_zero.mp xb).trans mb
  replace xc := (sub_eq_zero.mp xc).trans mc
  have cmp : w.v39 = if num w.v23 w.v24 w.v25 w.v32 < num w.v9 w.v10 w.v11 w.v33 then 1 else 0 := by
    apply compared (f0 := w.v28) (f1 := w.v29) (f2 := w.v30) (f3 := w.v31) (e := w.v40)
      (i := w.v34) (x := w.v42) (y := w.v43) <;> assumption
  have order := signed (b0 := w.v23) (b1 := w.v24) (b2 := w.v25) (c0 := w.v9) (c1 := w.v10)
    (c2 := w.v11) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! vb vc
  have res : w.v37 * (1 - w.v38) + w.v41 * w.v39 =
      if (toWord (in_mem_read_0_val w)).slt (toWord (in_program_op_c w)) then 1 else 0 := by
    have eq : w.v41 * (w.v37 - w.v38) = 0 := by assumption
    have ne : (w.v41 - 1) * (w.v37 + w.v38 - 1) = 0 := by assumption
    have s : w.v41 * (w.v41 - 1) = 0 := by assumption
    have p : w.v339 * (w.v339 - 1) = 0 := by assumption
    have q : w.v340 * (w.v340 - 1) = 0 := by assumption
    have B : num w.v23 w.v24 w.v25 w.v32 < 2147483648 := by unfold num; omega
    have C : num w.v9 w.v10 w.v11 w.v33 < 2147483648 := by unfold num; omega
    unfold in_mem_read_0_val in_program_op_c
    rw [xb, xc] at eq ne ⊢
    simp only [order]
    have o : (1 : F).val = 1 := rfl
    rcases bit s with s | s <;> rcases bit p with p | p <;> rcases bit q with q | q <;>
      rw [s, p, q] at eq ne ⊢ <;> first
      | exact absurd eq (by decide)
      | exact absurd ne (by decide)
      | (simp only [cmp, o, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, zero_mul, zero_add,
           sub_self, mul_zero, one_mul, sub_zero, mul_one, add_zero]
         split <;> split <;> first | rfl | omega)
      | (simp only [o, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, zero_mul, zero_add,
           sub_self, mul_zero, one_mul, sub_zero, mul_one, add_zero]
         split <;> first | rfl | omega)
  have r : out_mem_write_1_val w = [w.v18, 0, 0, 0] := by
    simp only [out_mem_write_1_val, List.cons.injEq, and_true, true_and]
    exact ⟨fact!, fact!, fact!⟩
  rw [r]
  exact written (z := w.v13) fact! fact! res
end

section
open Chips.LtImm.LtImm_is_sltu

/-- Every register value and immediate has a satisfying SLTU row. -/
theorem sltu_imm_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.SLTU b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_program_op_c w = [cast y0, cast y1, cast y2, cast y3] := by
    obtain ⟨f0, f1, f2, f3, i, e, s, x, y, h⟩ := compareWitness (cast_le x0) (cast_le x1)
      (cast_le x2) (cast_le x3) (cast_le y0) (cast_le y1) (cast_le y2) (cast_le y3)
    obtain ⟨m, u, hm⟩ := maskWitness (cast_le x3)
    obtain ⟨n, v, hn⟩ := maskWitness (cast_le y3)
    casesm* _ ∧ _
    obtain ⟨ab, az⟩ := gated zero (bit (x := s) fact!)
    refine ⟨{ v0 := 0, v1 := 4, v4 := 0, v5 := 0, v6 := 0, v7 := 1, v8 := 2, v9 := cast y0,
              v10 := cast y1, v11 := cast y2, v12 := cast y3, v13 := flag zero, v14 := 0,
              v15 := 0, v16 := 0, v17 := 0, v18 := (1 - flag zero) * s, v19 := 0, v20 := 0,
              v21 := 0, v22 := 0, v23 := cast x0, v24 := cast x1, v25 := cast x2, v26 := cast x3,
              v27 := 0, v28 := f0, v29 := f1, v30 := f2, v31 := f3, v32 := m, v33 := n, v34 := i,
              v35 := u, v36 := v, v37 := 0, v38 := 0, v39 := s, v40 := e, v41 := 1,
              v42 := x, v43 := y, v344 := u, v345 := v, v346 := 5, v347 := 8, v348 := 0 }, ?_, rfl,
                rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, zero_mul, zero_add, one_mul, mul_zero,
      sub_self, true_and]
    repeat' apply And.intro
    all_goals first | assumption | exact cast_le _ | decide
  obtain ⟨w, hw, hz, hb, hc⟩ := row
  have h := sltu_imm_computes_alu w hw (by rw [hc]; exact (encodes_cast _ _ _ _).1)
  rw [hb, hc, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, hb ▸ encodes_cast _ _ _ _, hc ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

section
open Chips.LtImm.LtImm_is_slt

set_option maxRecDepth 4096 in
/-- Every register value and immediate has a satisfying SLT row. -/
theorem slt_imm_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else Isa.alu Isa.Opc.SLT b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_program_op_c w = [cast y0, cast y1, cast y2, cast y3] := by
    obtain ⟨m, u, hm⟩ := maskWitness (cast_le x3)
    obtain ⟨n, v, hn⟩ := maskWitness (cast_le y3)
    casesm* _ ∧ _
    obtain ⟨f0, f1, f2, f3, i, e, s, x, y, h⟩ := compareWitness (p3 := m) (q3 := n) (cast_le x0)
      (cast_le x1) (cast_le x2) fact! (cast_le y0) (cast_le y1) (cast_le y2) fact!
    casesm* _ ∧ _
    have sign : ∃ g : F, g * (g - 1) = 0 ∧ g * (u - v) = 0 ∧ (g - 1) * (u + v - 1) = 0 ∧
        (u * (1 - v) + g * s = 0 ∨ u * (1 - v) + g * s = 1) := by
      have bs := bit (x := s) fact!
      have bu := bit (x := u) fact!
      have bv := bit (x := v) fact!
      rcases bs with rfl | rfl <;> rcases bu with rfl | rfl <;> rcases bv with rfl | rfl <;>
        first
        | exact ⟨0, by decide, by decide, by decide, by decide⟩
        | exact ⟨1, by decide, by decide, by decide, by decide⟩
    obtain ⟨g, g0, g1, g2, hr⟩ := sign
    obtain ⟨ab, az⟩ := gated zero hr
    refine ⟨{ v0 := 0, v1 := 4, v4 := 0, v5 := 0, v6 := 0, v7 := 1, v8 := 2, v9 := cast y0,
              v10 := cast y1, v11 := cast y2, v12 := cast y3, v13 := flag zero, v14 := 0,
              v15 := 0, v16 := 0, v17 := 0, v18 := (1 - flag zero) * (u * (1 - v) + g * s), v19 :=
                0, v20 := 0,
              v21 := 0, v22 := 0, v23 := cast x0, v24 := cast x1, v25 := cast x2, v26 := cast x3,
              v27 := 0, v28 := f0, v29 := f1, v30 := f2, v31 := f3, v32 := m, v33 := n, v34 := i,
              v35 := u, v36 := v, v37 := u, v38 := v, v39 := s, v40 := e, v41 := g,
              v42 := x, v43 := y, v339 := u, v340 := v, v341 := 5, v342 := 8, v343 := 0 }, ?_, rfl,
                rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, zero_mul, zero_add, mul_zero,
      sub_self, true_and]
    repeat' apply And.intro
    all_goals first | assumption | exact cast_le _ | decide
  obtain ⟨w, hw, hz, hb, hc⟩ := row
  have h := slt_imm_computes_alu w hw (by rw [hc]; exact (encodes_cast _ _ _ _).1)
  rw [hb, hc, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, hb ▸ encodes_cast _ _ _ _, hc ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

end ZirenDet.Bridge.Integer
