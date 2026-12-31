import Projects.Ziren.ZkmCoreMachine.Alu.Tables
import ZirenDet.Chips.AluAIR

/-! SLT and SLTU rows write the MIPS comparison result. -/

namespace ZirenDet.Bridge.Alu
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)

/-- The flags select the most significant differing limb. The LTU result at
that limb decides the comparison of the two little-endian values. -/
theorem compared {p0 p1 p2 p3 q0 q1 q2 q3 f0 f1 f2 f3 e i x y s : F}
    (hp0 : p0.val ≤ 255) (hp1 : p1.val ≤ 255) (hp2 : p2.val ≤ 255)
    (hq0 : q0.val ≤ 255) (hq1 : q1.val ≤ 255) (hq2 : q2.val ≤ 255)
    (b0 : f0 * (f0 - 1) = 0) (b1 : f1 * (f1 - 1) = 0)
    (b2 : f2 * (f2 - 1) = 0) (b3 : f3 * (f3 - 1) = 0)
    (total : (f0 + f1 + f2 + f3) * (f0 + f1 + f2 + f3 - 1) = 0)
    (none : 1 - e - (f0 + f1 + f2 + f3) = 0)
    (e3 : (f3 - 1) * (p3 - q3) = 0) (e2 : (f3 + f2 - 1) * (p2 - q2) = 0)
    (e1 : (f3 + f2 + f1 - 1) * (p1 - q1) = 0)
    (e0 : (f3 + f2 + f1 + f0 - 1) * (p0 - q0) = 0)
    (hx : x - (p3 * f3 + p2 * f2 + p1 * f1 + p0 * f0) = 0)
    (hy : y - (q3 * f3 + q2 * f2 + q1 * f1 + q0 * f0) = 0)
    (inv : (e - 1) * (i * (x - y) - 1) = 0)
    (hs : s * (s - 1) = 0) (lt : s - 1 = 0 ↔ x.val < y.val) :
    s = if num p0 p1 p2 p3 < num q0 q1 q2 q3 then 1 else 0 := by
  obtain rfl : e = 1 - (f0 + f1 + f2 + f3) := by linear_combination -none
  have ne : 1 - (f0 + f1 + f2 + f3) = 0 → x.val ≠ y.val := by
    intro z h
    rw [z, ZMod.val_injective KB h] at inv
    simp at inv
  have value : s = if x.val < y.val then 1 else 0 := by
    split
    · exact sub_eq_zero.mp (lt.mpr ‹_›)
    · exact (bit hs).resolve_right fun h => ‹¬ _› (lt.mp (sub_eq_zero.mpr h))
  rw [value]
  congr 1
  clear value inv lt hs none
  rcases bit b0 with rfl | rfl <;> rcases bit b1 with rfl | rfl <;>
    rcases bit b2 with rfl | rfl <;> rcases bit b3 with rfl | rfl <;>
    first
    | exact absurd total (by decide)
    | (try replace ne := ne (by decide)
       clear total b0 b1 b2 b3
       simp only [sub_eq_zero, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_self,
        zero_sub, neg_mul, neg_eq_zero, sub_zero, eq_comm (a := (1 : F))] at *
       subst_vars
       simp only [num, eq_iff_iff]
       omega)

/-- Bit seven splits off a masked byte. -/
private theorem masked {b m h msb : F} (hm : m.val < 128)
    (bh : h * (h - 1) = 0) (eq : b - (h * 128 + m) = 0) (top : msb - (b - m) * (128 : F)⁻¹ = 0) :
    msb = h ∧ b.val = m.val + 128 * h.val := by
  constructor
  · rw [sub_eq_zero.mp top, sub_eq_zero.mp eq, add_sub_cancel_right,
      mul_inv_cancel_right₀ c128_ne]
  · rw [sub_eq_zero.mp eq]
    rcases bit bh with rfl | rfl
    · simp
    · have v : (128 : F).val = 128 := rfl
      have o : (1 : F).val = 1 := rfl
      rw [one_mul, ZMod.val_add_of_lt (by rw [v]; unfold KB; omega), v, o]
      omega

private theorem written {a z r : F} {p : Prop} [Decidable p]
    (value : a - (1 - z) * r = 0) (zero : z * a = 0) (hr : r = if p then 1 else 0) :
    Encodes [a, 0, 0, 0] (if z = 0 then (if p then 1 else 0) else 0) := by
  by_cases hz : z = 0
  · rw [ite_eq_left hz, sub_eq_zero.mp value, hr, hz, sub_zero, one_mul]
    split <;> exact encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [ite_eq_right hz, (mul_eq_zero.mp zero).resolve_left hz]
    exact encodes_zero

section
open Chips.Lt.Lt_is_sltu

/-- An SLTU row writes the unsigned comparison, or zero for register zero. -/
theorem sltu_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SLTU (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have hb : w.v39 = 0 := by assumption
  have hc : w.v40 = 0 := by assumption
  have sign : (w.v43 - 1) * (w.v39 + w.v40 - 1) = 0 := by assumption
  have hs : w.v43 = 1 := by
    rw [hb, hc] at sign
    linear_combination -sign
  have value : w.v15 - (1 - w.v10) * (w.v39 * (1 - w.v40) + w.v43 * w.v41) = 0 := by assumption
  rw [hb, hs, zero_mul, zero_add, one_mul] at value
  have cmp : w.v41 = if num w.v20 w.v21 w.v22 w.v23 < num w.v25 w.v26 w.v27 w.v28 then 1 else 0 := by
    apply compared (f0 := w.v30) (f1 := w.v31) (f2 := w.v32) (f3 := w.v33) (e := w.v42)
      (i := w.v36) (x := w.v44) (y := w.v45) <;> assumption
  have r : out_mem_write_2_val w = [w.v15, 0, 0, 0] := by
    simp only [out_mem_write_2_val, List.cons.injEq, and_true, true_and]
    exact ⟨‹_›, ‹_›, ‹_›⟩
  rw [r]
  have h := written value ‹_› cmp
  simpa [Isa.alu, Isa.Opc.ADD, Isa.Opc.SUB, Isa.Opc.AND, Isa.Opc.OR, Isa.Opc.XOR, Isa.Opc.NOR,
    Isa.Opc.SLT, Isa.Opc.SLTU, BitVec.ult, in_program_op_a_0, in_mem_read_0_val,
    in_mem_read_1_val, toNat_word, *] using h
end

section
open Chips.Lt.Lt_is_slt

/-- Signed order from the sign bits and the masked magnitudes. -/
private theorem signed {b0 b1 b2 b3 c0 c1 c2 c3 m n h k : F}
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255)
    (hc0 : c0.val ≤ 255) (hc1 : c1.val ≤ 255) (hc2 : c2.val ≤ 255) (hc3 : c3.val ≤ 255)
    (hm : m.val < 128) (hn : n.val < 128)
    (eb : b3.val = m.val + 128 * h.val) (ec : c3.val = n.val + 128 * k.val) :
    (toWord [b0,b1,b2,b3]).slt (toWord [c0,c1,c2,c3]) = true ↔
      (k.val : ℤ) * 2147483648 + num b0 b1 b2 m < h.val * 2147483648 + num c0 c1 c2 n := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    toNat_word hb0 hb1 hb2 hb3, toNat_word hc0 hc1 hc2 hc3]
  simp only [num, eb, ec]
  split <;> split <;> omega

/-- An SLT row writes the signed two's complement comparison, or zero for register zero. -/
theorem slt_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SLT (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  obtain ⟨mb, vb⟩ := masked (b := w.v23) (m := w.v34) (h := w.v343) (msb := w.v37) ‹_› ‹_› ‹_› ‹_›
  obtain ⟨mc, vc⟩ := masked (b := w.v28) (m := w.v35) (h := w.v344) (msb := w.v38) ‹_› ‹_› ‹_› ‹_›
  have xb : w.v39 - w.v37 = 0 := by assumption
  have xc : w.v40 - w.v38 = 0 := by assumption
  replace xb := (sub_eq_zero.mp xb).trans mb
  replace xc := (sub_eq_zero.mp xc).trans mc
  have cmp : w.v41 = if num w.v20 w.v21 w.v22 w.v34 < num w.v25 w.v26 w.v27 w.v35 then 1 else 0 := by
    apply compared (f0 := w.v30) (f1 := w.v31) (f2 := w.v32) (f3 := w.v33) (e := w.v42)
      (i := w.v36) (x := w.v44) (y := w.v45) <;> assumption
  have order := signed (b0 := w.v20) (b1 := w.v21) (b2 := w.v22) (c0 := w.v25) (c1 := w.v26)
    (c2 := w.v27) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› vb vc
  have res : w.v39 * (1 - w.v40) + w.v43 * w.v41 =
      if (toWord (in_mem_read_0_val w)).slt (toWord (in_mem_read_1_val w)) then 1 else 0 := by
    have eq : w.v43 * (w.v39 - w.v40) = 0 := by assumption
    have ne : (w.v43 - 1) * (w.v39 + w.v40 - 1) = 0 := by assumption
    have s : w.v43 * (w.v43 - 1) = 0 := by assumption
    have p : w.v343 * (w.v343 - 1) = 0 := by assumption
    have q : w.v344 * (w.v344 - 1) = 0 := by assumption
    have B : num w.v20 w.v21 w.v22 w.v34 < 2147483648 := by unfold num; omega
    have C : num w.v25 w.v26 w.v27 w.v35 < 2147483648 := by unfold num; omega
    unfold in_mem_read_0_val in_mem_read_1_val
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
  have r : out_mem_write_2_val w = [w.v15, 0, 0, 0] := by
    simp only [out_mem_write_2_val, List.cons.injEq, and_true, true_and]
    exact ⟨‹_›, ‹_›, ‹_›⟩
  rw [r]
  exact written ‹_› ‹_› res
end

end ZirenDet.Bridge.Alu
