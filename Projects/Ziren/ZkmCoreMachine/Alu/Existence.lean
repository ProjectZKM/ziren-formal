import Projects.Ziren.ZkmCoreMachine.Alu.Bitwise
import Projects.Ziren.ZkmCoreMachine.Alu.Lt
import Projects.Ziren.ZkmCoreMachine.Alu.ShiftLeft

/-! Every pair of 32-bit operands occurs in a satisfying row of each instruction,
for ordinary destinations and for register zero. The frame fields are fixed. -/

namespace ZirenDet.Bridge.Alu
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open Ziren.Lookup (InTable Selector)

/-- The value of `op_a_0`. -/
def flag (zero : Bool) : F := if zero then 1 else 0

private theorem table (k : Selector) (x y : BitVec 8) :
    InTable (Ziren.Lookup.bitwise (cast (Ziren.Lookup.result x y k)).val (cast x).val
      (cast y).val k) := by
  rw [cast_val, cast_val, cast_val]
  exact (Ziren.Lookup.bitwise_iff _ _ _ _).mpr ⟨x, y, rfl, rfl, rfl⟩

/-- The gated lookup of a suppressed write reads the row `(0, 0)`. -/
private theorem idle {k : Selector} (h : k ≠ .is_nor) :
    InTable (Ziren.Lookup.bitwise (0 : F).val (0 : F).val (0 : F).val k) := by
  refine (Ziren.Lookup.bitwise_iff _ _ _ _).mpr ⟨0, 0, by decide, by decide, ?_⟩
  cases k <;> first | decide | exact absurd rfl h

private theorem idle_nor : InTable (Ziren.Lookup.bitwise (0 + (1 - 0) * 255 : F).val
    (0 : F).val (0 : F).val .is_nor) :=
  (Ziren.Lookup.bitwise_iff _ _ _ _).mpr ⟨0, 0, by decide, by decide, by decide⟩

section
open Chips.Bitwise.Bitwise_is_and

/-- Every operand pair has a satisfying AND row. -/
theorem and_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.AND b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_mem_read_1_val w = [cast y0, cast y1, cast y2, cast y3] := by
    cases zero
    · refine ⟨⟨0, 4, 1, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0,
        cast (Ziren.Lookup.result x0 y0 .is_and), cast (Ziren.Lookup.result x1 y1 .is_and),
        cast (Ziren.Lookup.result x2 y2 .is_and), cast (Ziren.Lookup.result x3 y3 .is_and), 0,
        cast x0, cast x1, cast x2, cast x3, 0, cast y0, cast y1, cast y2, cast y3, 0,
        5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
      simp only [constraints, constraints_0, zero_mul, mul_one, true_and,
        Chips.Bitwise.byte_and.rel]
      repeat' apply And.intro
      all_goals first | exact cast_le _ | exact table _ _ _ | decide
    · refine ⟨⟨0, 4, 0, 0, 0, 0, 0, 2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        cast x0, cast x1, cast x2, cast x3, 0, cast y0, cast y1, cast y2, cast y3, 0,
        5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
      simp only [constraints, constraints_0, mul_zero, Chips.Bitwise.byte_and.rel]
      repeat' apply And.intro
      all_goals first | exact cast_le _ | exact idle nofun | decide
  obtain ⟨w, hw, hz, hb, hc⟩ := row
  have h := and_computes_alu w hw
  rw [hb, hc, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, hb ▸ encodes_cast _ _ _ _, hc ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

section
open Chips.Bitwise.Bitwise_is_or

/-- Every operand pair has a satisfying OR row. -/
theorem or_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.OR b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_mem_read_1_val w = [cast y0, cast y1, cast y2, cast y3] := by
    cases zero
    · refine ⟨⟨0, 4, 1, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0,
        cast (Ziren.Lookup.result x0 y0 .is_or), cast (Ziren.Lookup.result x1 y1 .is_or),
        cast (Ziren.Lookup.result x2 y2 .is_or), cast (Ziren.Lookup.result x3 y3 .is_or), 0,
        cast x0, cast x1, cast x2, cast x3, 0, cast y0, cast y1, cast y2, cast y3, 0,
        5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
      simp only [constraints, constraints_0, zero_mul, mul_one, true_and,
        Chips.Bitwise.byte_or.rel]
      repeat' apply And.intro
      all_goals first | exact cast_le _ | exact table _ _ _ | decide
    · refine ⟨⟨0, 4, 0, 0, 0, 0, 0, 2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        cast x0, cast x1, cast x2, cast x3, 0, cast y0, cast y1, cast y2, cast y3, 0,
        5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
      simp only [constraints, constraints_0, mul_zero, Chips.Bitwise.byte_or.rel]
      repeat' apply And.intro
      all_goals first | exact cast_le _ | exact idle nofun | decide
  obtain ⟨w, hw, hz, hb, hc⟩ := row
  have h := or_computes_alu w hw
  rw [hb, hc, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, hb ▸ encodes_cast _ _ _ _, hc ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

section
open Chips.Bitwise.Bitwise_is_xor

/-- Every operand pair has a satisfying XOR row. -/
theorem xor_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.XOR b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_mem_read_1_val w = [cast y0, cast y1, cast y2, cast y3] := by
    cases zero
    · refine ⟨⟨0, 4, 1, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0,
        cast (Ziren.Lookup.result x0 y0 .is_xor), cast (Ziren.Lookup.result x1 y1 .is_xor),
        cast (Ziren.Lookup.result x2 y2 .is_xor), cast (Ziren.Lookup.result x3 y3 .is_xor), 0,
        cast x0, cast x1, cast x2, cast x3, 0, cast y0, cast y1, cast y2, cast y3, 0,
        5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
      simp only [constraints, constraints_0, zero_mul, mul_one, true_and,
        Chips.Bitwise.byte_xor.rel]
      repeat' apply And.intro
      all_goals first | exact cast_le _ | exact table _ _ _ | decide
    · refine ⟨⟨0, 4, 0, 0, 0, 0, 0, 2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        cast x0, cast x1, cast x2, cast x3, 0, cast y0, cast y1, cast y2, cast y3, 0,
        5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
      simp only [constraints, constraints_0, mul_zero, Chips.Bitwise.byte_xor.rel]
      repeat' apply And.intro
      all_goals first | exact cast_le _ | exact idle nofun | decide
  obtain ⟨w, hw, hz, hb, hc⟩ := row
  have h := xor_computes_alu w hw
  rw [hb, hc, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, hb ▸ encodes_cast _ _ _ _, hc ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

section
open Chips.Bitwise.Bitwise_is_nor

/-- Every operand pair has a satisfying NOR row. -/
theorem nor_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.NOR b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_mem_read_1_val w = [cast y0, cast y1, cast y2, cast y3] := by
    cases zero
    · refine ⟨⟨0, 4, 1, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0,
        cast (Ziren.Lookup.result x0 y0 .is_nor), cast (Ziren.Lookup.result x1 y1 .is_nor),
        cast (Ziren.Lookup.result x2 y2 .is_nor), cast (Ziren.Lookup.result x3 y3 .is_nor), 0,
        cast x0, cast x1, cast x2, cast x3, 0, cast y0, cast y1, cast y2, cast y3, 0,
        5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
      simp only [constraints, constraints_0, zero_mul, mul_one, true_and,
        Chips.Bitwise.byte_nor.rel, sub_self, add_zero]
      repeat' apply And.intro
      all_goals first | exact cast_le _ | exact table _ _ _ | decide
    · refine ⟨⟨0, 4, 0, 0, 0, 0, 0, 2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        cast x0, cast x1, cast x2, cast x3, 0, cast y0, cast y1, cast y2, cast y3, 0,
        5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
      simp only [constraints, constraints_0, mul_zero, Chips.Bitwise.byte_nor.rel]
      repeat' apply And.intro
      all_goals first | exact cast_le _ | exact idle_nor | decide
  obtain ⟨w, hw, hz, hb, hc⟩ := row
  have h := nor_computes_alu w hw
  rw [hb, hc, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, hb ▸ encodes_cast _ _ _ _, hc ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

/-- Limbwise comparison has a witness for every pair of four-limb values. -/
private theorem compareWitness {p0 p1 p2 p3 q0 q1 q2 q3 : F}
    (hp0 : p0.val ≤ 255) (hp1 : p1.val ≤ 255) (hp2 : p2.val ≤ 255) (hp3 : p3.val ≤ 255)
    (hq0 : q0.val ≤ 255) (hq1 : q1.val ≤ 255) (hq2 : q2.val ≤ 255) (hq3 : q3.val ≤ 255) :
    ∃ f0 f1 f2 f3 i e s x y : F,
      f0 * (f0 - 1) = 0 ∧ f1 * (f1 - 1) = 0 ∧ f2 * (f2 - 1) = 0 ∧ f3 * (f3 - 1) = 0 ∧
      (f0 + f1 + f2 + f3) * (f0 + f1 + f2 + f3 - 1) = 0 ∧ 1 - e - (f0 + f1 + f2 + f3) = 0 ∧
      e * (e - 1) = 0 ∧
      (f3 - 1) * (p3 - q3) = 0 ∧ e * f3 = 0 ∧
      (f3 + f2 - 1) * (p2 - q2) = 0 ∧ e * (f3 + f2) = 0 ∧
      (f3 + f2 + f1 - 1) * (p1 - q1) = 0 ∧ e * (f3 + f2 + f1) = 0 ∧
      (f3 + f2 + f1 + f0 - 1) * (p0 - q0) = 0 ∧ e * (f3 + f2 + f1 + f0) = 0 ∧
      x - (p3 * f3 + p2 * f2 + p1 * f1 + p0 * f0) = 0 ∧
      y - (q3 * f3 + q2 * f2 + q1 * f1 + q0 * f0) = 0 ∧
      (e - 1) * (i * (x - y) - 1) = 0 ∧
      x.val ≤ 255 ∧ y.val ≤ 255 ∧ s * (s - 1) = 0 ∧ (s - 1 = 0 ↔ x.val < y.val) := by
  have less (x y : F) : ∃ s : F, s * (s - 1) = 0 ∧ (s - 1 = 0 ↔ x.val < y.val) := by
    by_cases h : x.val < y.val
    · exact ⟨1, by decide, by simp [h]⟩
    · exact ⟨0, by decide, by simp [h]⟩
  have inv {x y : F} (h : x ≠ y) : (0 - 1) * ((x - y)⁻¹ * (x - y) - 1) = 0 := by
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr h), sub_self, mul_zero]
  by_cases h3 : p3 = q3
  · by_cases h2 : p2 = q2
    · by_cases h1 : p1 = q1
      · by_cases h0 : p0 = q0
        · subst h0 h1 h2 h3
          refine ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, ?_⟩
          simp
        · subst h1 h2 h3
          obtain ⟨s, hs, lt⟩ := less p0 q0
          refine ⟨1, 0, 0, 0, (p0 - q0)⁻¹, 0, s, p0, q0, ?_⟩
          simp only [inv h0, hs, lt, hp0, hq0, and_true]
          simp
      · subst h2 h3
        obtain ⟨s, hs, lt⟩ := less p1 q1
        refine ⟨0, 1, 0, 0, (p1 - q1)⁻¹, 0, s, p1, q1, ?_⟩
        simp only [inv h1, hs, lt, hp1, hq1, and_true]
        simp
    · subst h3
      obtain ⟨s, hs, lt⟩ := less p2 q2
      refine ⟨0, 0, 1, 0, (p2 - q2)⁻¹, 0, s, p2, q2, ?_⟩
      simp only [inv h2, hs, lt, hp2, hq2, and_true]
      simp
  · obtain ⟨s, hs, lt⟩ := less p3 q3
    refine ⟨0, 0, 0, 1, (p3 - q3)⁻¹, 0, s, p3, q3, ?_⟩
    simp only [inv h3, hs, lt, hp3, hq3, and_true]
    simp

private theorem maskWitness {b : F} (hb : b.val ≤ 255) :
    ∃ m h : F, m.val ≤ 255 ∧ m.val < 128 ∧ h * (h - 1) = 0 ∧ b - (h * 128 + m) = 0 ∧
      h - (b - m) * (128 : F)⁻¹ = 0 := by
  obtain ⟨y, rfl⟩ := byte hb
  have t : InTable (Ziren.Lookup.bitwise (cast (y &&& 127)).val (cast y).val 127 .is_and) :=
    (Ziren.Lookup.bitwise_iff _ _ _ _).mpr ⟨y, 127, cast_val y, rfl, cast_val _⟩
  obtain ⟨_, m, lt, h, bh, e⟩ := (mask_table _ _).mp t
  refine ⟨_, h, m, lt, bh, e, ?_⟩
  rw [sub_eq_zero.mp e, add_sub_cancel_right, mul_inv_cancel_right₀ c128_ne, sub_self]

private theorem gated {r : F} (zero : Bool) (hr : r = 0 ∨ r = 1) :
    ((1 - flag zero) * r).val ≤ 255 ∧ flag zero * ((1 - flag zero) * r) = 0 := by
  cases zero <;> rcases hr with rfl | rfl <;> decide

section
open Chips.Lt.Lt_is_sltu

/-- Every operand pair has a satisfying SLTU row. -/
theorem sltu_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.SLTU b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_mem_read_1_val w = [cast y0, cast y1, cast y2, cast y3] := by
    obtain ⟨f0, f1, f2, f3, i, e, s, x, y, h⟩ := compareWitness (cast_le x0) (cast_le x1)
      (cast_le x2) (cast_le x3) (cast_le y0) (cast_le y1) (cast_le y2) (cast_le y3)
    obtain ⟨m, u, hm⟩ := maskWitness (cast_le x3)
    obtain ⟨n, v, hn⟩ := maskWitness (cast_le y3)
    casesm* _ ∧ _
    obtain ⟨ab, az⟩ := gated zero (bit (x := s) ‹_›)
    refine ⟨⟨0, 4, 0, 0, 0, 1 - flag zero, 2, 3, flag zero, 0, 0, 0, 0,
      (1 - flag zero) * s, 0, 0, 0, 0, cast x0, cast x1, cast x2, cast x3, 0,
      cast y0, cast y1, cast y2, cast y3, 0, f0, f1, f2, f3, m, n, i, u, v, 0, 0, s, e, 1,
      x, y, u, v, 5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, zero_mul, zero_add, one_mul, mul_zero,
      sub_self, true_and]
    repeat' apply And.intro
    all_goals first | assumption | exact cast_le _ | decide
  obtain ⟨w, hw, hz, hb, hc⟩ := row
  have h := sltu_computes_alu w hw
  rw [hb, hc, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, hb ▸ encodes_cast _ _ _ _, hc ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

section
open Chips.Lt.Lt_is_slt

set_option maxRecDepth 4096 in
/-- Every operand pair has a satisfying SLT row. -/
theorem slt_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.SLT b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_mem_read_1_val w = [cast y0, cast y1, cast y2, cast y3] := by
    obtain ⟨m, u, hm⟩ := maskWitness (cast_le x3)
    obtain ⟨n, v, hn⟩ := maskWitness (cast_le y3)
    casesm* _ ∧ _
    obtain ⟨f0, f1, f2, f3, i, e, s, x, y, h⟩ := compareWitness (p3 := m) (q3 := n) (cast_le x0)
      (cast_le x1) (cast_le x2) ‹_› (cast_le y0) (cast_le y1) (cast_le y2) ‹_›
    casesm* _ ∧ _
    have sign : ∃ g : F, g * (g - 1) = 0 ∧ g * (u - v) = 0 ∧ (g - 1) * (u + v - 1) = 0 ∧
        (u * (1 - v) + g * s = 0 ∨ u * (1 - v) + g * s = 1) := by
      have bs := bit (x := s) ‹_›
      have bu := bit (x := u) ‹_›
      have bv := bit (x := v) ‹_›
      rcases bs with rfl | rfl <;> rcases bu with rfl | rfl <;> rcases bv with rfl | rfl <;>
        first
        | exact ⟨0, by decide, by decide, by decide, by decide⟩
        | exact ⟨1, by decide, by decide, by decide, by decide⟩
    obtain ⟨g, g0, g1, g2, hr⟩ := sign
    obtain ⟨ab, az⟩ := gated zero hr
    refine ⟨⟨0, 4, 0, 0, 0, 1 - flag zero, 2, 3, flag zero, 0, 0, 0, 0,
      (1 - flag zero) * (u * (1 - v) + g * s), 0, 0, 0, 0, cast x0, cast x1, cast x2, cast x3, 0,
      cast y0, cast y1, cast y2, cast y3, 0, f0, f1, f2, f3, m, n, i, u, v, u, v, s, e, g,
      x, y, u, v, 5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, zero_mul, zero_add, mul_zero,
      sub_self, true_and]
    repeat' apply And.intro
    all_goals first | assumption | exact cast_le _ | decide
  obtain ⟨w, hw, hz, hb, hc⟩ := row
  have h := slt_computes_alu w hw
  rw [hb, hc, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, hb ▸ encodes_cast _ _ _ _, hc ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

private theorem lift {x : ℕ} (h : x ≤ 255) : (x : F).val = x :=
  ZMod.val_natCast_of_lt (by unfold KB; omega)

private theorem carry {b p : F} {k : ℕ} (hk : k ≤ 7) (hb : b.val ≤ 255) (hp : p.val ≤ 127) :
    ∃ r c : F, r.val ≤ 255 ∧ c.val ≤ 127 ∧ r - (b * ((2 ^ k : ℕ) : F) - c * 256 + p) = 0 := by
  have pow : 2 ^ k ≤ 128 := Nat.pow_le_pow_right (n := 2) (by decide) hk
  have le : b.val * 2 ^ k ≤ 255 * 128 := Nat.mul_le_mul hb pow
  refine ⟨((b.val * 2 ^ k + p.val) % 256 : ℕ), ((b.val * 2 ^ k + p.val) / 256 : ℕ), ?_, ?_, ?_⟩
  · rw [lift (by omega)]; omega
  · rw [lift (by omega)]; omega
  · have e := congrArg (fun n : ℕ => (n : F)) (Nat.mod_add_div (b.val * 2 ^ k + p.val) 256)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at e
    linear_combination e

private theorem bitsWitness (y : BitVec 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : F,
      b0 * (b0 - 1) = 0 ∧ b1 * (b1 - 1) = 0 ∧ b2 * (b2 - 1) = 0 ∧ b3 * (b3 - 1) = 0 ∧
      b4 * (b4 - 1) = 0 ∧ b5 * (b5 - 1) = 0 ∧ b6 * (b6 - 1) = 0 ∧ b7 * (b7 - 1) = 0 ∧
      b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128 - cast y = 0 := by
  have b (n : ℕ) : ((n % 2 : ℕ) : F) * (((n % 2 : ℕ) : F) - 1) = 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  let n := y.toNat
  refine ⟨(n % 2 : ℕ), (n / 2 % 2 : ℕ), (n / 4 % 2 : ℕ), (n / 8 % 2 : ℕ), (n / 16 % 2 : ℕ),
    (n / 32 % 2 : ℕ), (n / 64 % 2 : ℕ), (n / 128 % 2 : ℕ),
    b _, b _, b _, b _, b _, b _, b _, b _, ?_⟩
  have e : n % 2 + n / 2 % 2 * 2 + n / 4 % 2 * 4 + n / 8 % 2 * 8 + n / 16 % 2 * 16 +
      n / 32 % 2 * 32 + n / 64 % 2 * 64 + n / 128 % 2 * 128 = n := by
    have : n < 2 ^ 8 := y.isLt
    omega
  have := congrArg (fun n : ℕ => (n : F)) e
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
  exact sub_eq_zero.mpr this

/-- One-hot flags for the partial shift. -/
private theorem bitFlagWitness {a b c : F} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) :
    ∃ (k : ℕ) (f0 f1 f2 f3 f4 f5 f6 f7 : F), k ≤ 7 ∧
      f0 * (a + b * 2 + c * 4) = 0 ∧ f1 * (a + b * 2 + c * 4 - 1) = 0 ∧
      f2 * (a + b * 2 + c * 4 - 2) = 0 ∧ f3 * (a + b * 2 + c * 4 - 3) = 0 ∧
      f4 * (a + b * 2 + c * 4 - 4) = 0 ∧ f5 * (a + b * 2 + c * 4 - 5) = 0 ∧
      f6 * (a + b * 2 + c * 4 - 6) = 0 ∧ f7 * (a + b * 2 + c * 4 - 7) = 0 ∧
      f0 * (((2 ^ k : ℕ) : F) - 1) = 0 ∧ f1 * (((2 ^ k : ℕ) : F) - 2) = 0 ∧
      f2 * (((2 ^ k : ℕ) : F) - 4) = 0 ∧ f3 * (((2 ^ k : ℕ) : F) - 8) = 0 ∧
      f4 * (((2 ^ k : ℕ) : F) - 16) = 0 ∧ f5 * (((2 ^ k : ℕ) : F) - 32) = 0 ∧
      f6 * (((2 ^ k : ℕ) : F) - 64) = 0 ∧ f7 * (((2 ^ k : ℕ) : F) - 128) = 0 ∧
      f0 * (f0 - 1) = 0 ∧ f1 * (f1 - 1) = 0 ∧ f2 * (f2 - 1) = 0 ∧ f3 * (f3 - 1) = 0 ∧
      f4 * (f4 - 1) = 0 ∧ f5 * (f5 - 1) = 0 ∧ f6 * (f6 - 1) = 0 ∧ f7 * (f7 - 1) = 0 ∧
      f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 - 1 = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, by decide +kernel⟩
  · exact ⟨4, 0, 0, 0, 0, 1, 0, 0, 0, by decide +kernel⟩
  · exact ⟨2, 0, 0, 1, 0, 0, 0, 0, 0, by decide +kernel⟩
  · exact ⟨6, 0, 0, 0, 0, 0, 0, 1, 0, by decide +kernel⟩
  · exact ⟨1, 0, 1, 0, 0, 0, 0, 0, 0, by decide +kernel⟩
  · exact ⟨5, 0, 0, 0, 0, 0, 1, 0, 0, by decide +kernel⟩
  · exact ⟨3, 0, 0, 0, 1, 0, 0, 0, 0, by decide +kernel⟩
  · exact ⟨7, 0, 0, 0, 0, 0, 0, 0, 1, by decide +kernel⟩

/-- One-hot flags for the limb offset and the shifted output. -/
private theorem byteFlagWitness {d e r0 r1 r2 r3 : F} (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1)
    (hr0 : r0.val ≤ 255) (hr1 : r1.val ≤ 255) (hr2 : r2.val ≤ 255) (hr3 : r3.val ≤ 255)
    (zero : Bool) :
    ∃ g0 g1 g2 g3 a0 a1 a2 a3 : F,
      g0 * (d + e * 2) = 0 ∧ g1 * (d + e * 2 - 1) = 0 ∧ g2 * (d + e * 2 - 2) = 0 ∧
      g3 * (d + e * 2 - 3) = 0 ∧
      g0 * (a0 - (1 - flag zero) * r0) = 0 ∧ g0 * (a1 - (1 - flag zero) * r1) = 0 ∧
      g0 * (a2 - (1 - flag zero) * r2) = 0 ∧ g0 * (a3 - (1 - flag zero) * r3) = 0 ∧
      g1 * a0 = 0 ∧ g1 * (a1 - (1 - flag zero) * r0) = 0 ∧
      g1 * (a2 - (1 - flag zero) * r1) = 0 ∧ g1 * (a3 - (1 - flag zero) * r2) = 0 ∧
      g2 * a0 = 0 ∧ g2 * a1 = 0 ∧ g2 * (a2 - (1 - flag zero) * r0) = 0 ∧
      g2 * (a3 - (1 - flag zero) * r1) = 0 ∧
      g3 * a0 = 0 ∧ g3 * a1 = 0 ∧ g3 * a2 = 0 ∧ g3 * (a3 - (1 - flag zero) * r0) = 0 ∧
      g0 * (g0 - 1) = 0 ∧ g1 * (g1 - 1) = 0 ∧ g2 * (g2 - 1) = 0 ∧ g3 * (g3 - 1) = 0 ∧
      g0 + g1 + g2 + g3 - 1 = 0 ∧
      flag zero * a0 = 0 ∧ flag zero * a1 = 0 ∧ flag zero * a2 = 0 ∧ flag zero * a3 = 0 ∧
      a0.val ≤ 255 ∧ a1.val ≤ 255 ∧ a2.val ≤ 255 ∧ a3.val ≤ 255 := by
  have two : (1 : F) + 1 * 2 - 3 = 0 := by decide
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> cases zero
  · exact ⟨1, 0, 0, 0, r0, r1, r2, r3, by simp [flag, *]⟩
  · exact ⟨1, 0, 0, 0, 0, 0, 0, 0, by simp [flag]⟩
  · exact ⟨0, 0, 1, 0, 0, 0, r0, r1, by simp [flag, *]⟩
  · exact ⟨0, 0, 1, 0, 0, 0, 0, 0, by simp [flag]⟩
  · exact ⟨0, 1, 0, 0, 0, r0, r1, r2, by simp [flag, *]⟩
  · exact ⟨0, 1, 0, 0, 0, 0, 0, 0, by simp [flag]⟩
  · exact ⟨0, 0, 0, 1, 0, 0, 0, r0, by rw [two]; simp [flag, *]⟩
  · exact ⟨0, 0, 0, 1, 0, 0, 0, 0, by rw [two]; simp [flag]⟩

section
open Chips.ShiftLeft.ShiftLeft

set_option maxRecDepth 4096 in
/-- Every operand pair has a satisfying SLL row. -/
theorem sll_exists (b c : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_mem_read_1_val w) c ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.SLL b c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  obtain ⟨y0, y1, y2, y3, rfl⟩ := split c
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_mem_read_1_val w = [cast y0, cast y1, cast y2, cast y3] := by
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, _⟩ :=
      bitsWitness y0
    obtain ⟨k, f0, f1, f2, f3, f4, f5, f6, f7, hk, hf⟩ :=
      bitFlagWitness (bit hb0) (bit hb1) (bit hb2)
    obtain ⟨r0, c0, hr0, hc0, e0⟩ := carry (p := 0) hk (cast_le x0) (by decide)
    obtain ⟨r1, c1, hr1, hc1, e1⟩ := carry hk (cast_le x1) hc0
    obtain ⟨r2, c2, hr2, hc2, e2⟩ := carry hk (cast_le x2) hc1
    obtain ⟨r3, c3, hr3, hc3, e3⟩ := carry hk (cast_le x3) hc2
    obtain ⟨g0, g1, g2, g3, a0, a1, a2, a3, hg⟩ :=
      byteFlagWitness (bit hb3) (bit hb4) hr0 hr1 hr2 hr3 zero
    rw [add_zero] at e0
    replace hc0 := hc0.trans (show 127 ≤ 255 by decide)
    replace hc1 := hc1.trans (show 127 ≤ 255 by decide)
    replace hc2 := hc2.trans (show 127 ≤ 255 by decide)
    replace hc3 := hc3.trans (show 127 ≤ 255 by decide)
    casesm* _ ∧ _
    refine ⟨⟨0, 4, b0, b1, b2, b3, b4, b5, b6, b7, f0, f1, f2, f3, f4, f5, f6, f7,
      ((2 ^ k : ℕ) : F), r0, r1, r2, r3, c0, c1, c2, c3, g0, g1, g2, g3,
      0, 0, 0, 1 - flag zero, 2, 3, flag zero, 0, 0, 0, 0, a0, a1, a2, a3, 0,
      cast x0, cast x1, cast x2, cast x3, 0, cast y0, cast y1, cast y2, cast y3, 0,
      5, 8, 0⟩, ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2, zero_mul, zero_add]
    repeat' apply And.intro
    all_goals first | exact cast_le _ | assumption | decide
  obtain ⟨w, hw, hz, hb, hc⟩ := row
  have h := sll_computes_alu w hw
  rw [hb, hc, word_cast, word_cast, hz] at h
  refine ⟨w, hw, hz, hb ▸ encodes_cast _ _ _ _, hc ▸ encodes_cast _ _ _ _, ?_⟩
  cases zero <;> exact h
end

end ZirenDet.Bridge.Alu
