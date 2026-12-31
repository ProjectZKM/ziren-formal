import Projects.Ziren.ZkmCoreMachine.Alu.Tables
import ZirenDet.Chips.AluAIR

/-! AND, OR, XOR and NOR rows write the limbwise result of the Byte table. -/

namespace ZirenDet.Bridge.Alu
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open Ziren.Lookup (InTable Selector)

/-- The word operation selected by the four opcode flags. -/
def wordOp (x y : Isa.W) : Selector → Isa.W
  | .is_xor => x ^^^ y
  | .is_or => x ||| y
  | .is_and => x &&& y
  | .is_nor => ~~~(x ||| y)

private theorem limb {a b c : F} {k : Selector}
    (h : InTable (Ziren.Lookup.bitwise a.val b.val c.val k)) :
    ∃ x y : BitVec 8, b = cast x ∧ c = cast y ∧ a = cast (Ziren.Lookup.result x y k) := by
  obtain ⟨x, y, hb, hc, ha⟩ := (Ziren.Lookup.bitwise_iff _ _ _ _).mp h
  exact ⟨x, y, ZMod.val_injective KB (by rw [hb, cast_val]),
    ZMod.val_injective KB (by rw [hc, cast_val]), ZMod.val_injective KB (by rw [ha, cast_val])⟩

private theorem limbwise (k : Selector) (a b c d e f g h : BitVec 8) :
    wordOp (a ++ b ++ c ++ d) (e ++ f ++ g ++ h) k = Ziren.Lookup.result a e k ++
      Ziren.Lookup.result b f k ++ Ziren.Lookup.result c g k ++ Ziren.Lookup.result d h k := by
  have hand : (a ++ b ++ c ++ d) &&& (e ++ f ++ g ++ h) =
      (a &&& e) ++ (b &&& f) ++ (c &&& g) ++ (d &&& h) := by simp only [BitVec.and_append]
  have hor : (a ++ b ++ c ++ d) ||| (e ++ f ++ g ++ h) =
      (a ||| e) ++ (b ||| f) ++ (c ||| g) ++ (d ||| h) := by simp only [BitVec.or_append]
  have hxor : (a ++ b ++ c ++ d) ^^^ (e ++ f ++ g ++ h) =
      (a ^^^ e) ++ (b ^^^ f) ++ (c ^^^ g) ++ (d ^^^ h) := by simp only [BitVec.xor_append]
  have hnor : ~~~((a ++ b ++ c ++ d) ||| (e ++ f ++ g ++ h)) =
      ~~~(a ||| e) ++ ~~~(b ||| f) ++ ~~~(c ||| g) ++ ~~~(d ||| h) := by
    simp only [BitVec.or_append, BitVec.not_append]
  cases k
  · exact hxor
  · exact hor
  · exact hand
  · exact hnor

/-- Four table lookups determine the word result. -/
theorem lookups {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : F} {k : Selector}
    (h0 : InTable (Ziren.Lookup.bitwise a0.val b0.val c0.val k))
    (h1 : InTable (Ziren.Lookup.bitwise a1.val b1.val c1.val k))
    (h2 : InTable (Ziren.Lookup.bitwise a2.val b2.val c2.val k))
    (h3 : InTable (Ziren.Lookup.bitwise a3.val b3.val c3.val k)) :
    Encodes [a0,a1,a2,a3] (wordOp (toWord [b0,b1,b2,b3]) (toWord [c0,c1,c2,c3]) k) := by
  obtain ⟨x0, y0, rfl, rfl, rfl⟩ := limb h0
  obtain ⟨x1, y1, rfl, rfl, rfl⟩ := limb h1
  obtain ⟨x2, y2, rfl, rfl, rfl⟩ := limb h2
  obtain ⟨x3, y3, rfl, rfl, rfl⟩ := limb h3
  rw [word_cast, word_cast, limbwise]
  exact encodes_cast _ _ _ _

/-- Active lookups when `z = 0`. The R-type frame zeroes the limbs otherwise. -/
private theorem written {z g a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : F} {k : Selector}
    (gate : g - (1 - z) = 0)
    (h0 : g = 1 → InTable (Ziren.Lookup.bitwise a0.val b0.val c0.val k))
    (h1 : g = 1 → InTable (Ziren.Lookup.bitwise a1.val b1.val c1.val k))
    (h2 : g = 1 → InTable (Ziren.Lookup.bitwise a2.val b2.val c2.val k))
    (h3 : g = 1 → InTable (Ziren.Lookup.bitwise a3.val b3.val c3.val k))
    (z0 : z * a0 = 0) (z1 : z * a1 = 0) (z2 : z * a2 = 0) (z3 : z * a3 = 0) :
    Encodes [a0,a1,a2,a3]
      (if z = 0 then wordOp (toWord [b0,b1,b2,b3]) (toWord [c0,c1,c2,c3]) k else 0) := by
  by_cases hz : z = 0
  · have g1 : g = 1 := by rw [sub_eq_zero.mp gate, hz, sub_zero]
    rw [ite_eq_left hz]
    exact lookups (h0 g1) (h1 g1) (h2 g1) (h3 g1)
  · rw [ite_eq_right hz, (mul_eq_zero.mp z0).resolve_left hz, (mul_eq_zero.mp z1).resolve_left hz,
      (mul_eq_zero.mp z2).resolve_left hz, (mul_eq_zero.mp z3).resolve_left hz]
    exact encodes_zero

section
open Chips.Bitwise.Bitwise_is_and

/-- An AND row writes the bitwise conjunction, or zero for register zero. -/
theorem and_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.AND (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  obtain ⟨gate, z0, z1, z2, z3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3⟩ := hw
  simp only [Chips.Bitwise.byte_and.rel] at h0 h1 h2 h3
  refine written (k := .is_and) gate (fun g => ?_) (fun g => ?_) (fun g => ?_) (fun g => ?_)
    z0 z1 z2 z3
  · simpa only [g, mul_one] using h0
  · simpa only [g, mul_one] using h1
  · simpa only [g, mul_one] using h2
  · simpa only [g, mul_one] using h3
end

section
open Chips.Bitwise.Bitwise_is_or

/-- An OR row writes the bitwise disjunction, or zero for register zero. -/
theorem or_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.OR (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  obtain ⟨gate, z0, z1, z2, z3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3⟩ := hw
  simp only [Chips.Bitwise.byte_or.rel] at h0 h1 h2 h3
  refine written (k := .is_or) gate (fun g => ?_) (fun g => ?_) (fun g => ?_) (fun g => ?_)
    z0 z1 z2 z3
  · simpa only [g, mul_one] using h0
  · simpa only [g, mul_one] using h1
  · simpa only [g, mul_one] using h2
  · simpa only [g, mul_one] using h3
end

section
open Chips.Bitwise.Bitwise_is_xor

/-- A XOR row writes the bitwise exclusive or, or zero for register zero. -/
theorem xor_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.XOR (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  obtain ⟨gate, z0, z1, z2, z3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3⟩ := hw
  simp only [Chips.Bitwise.byte_xor.rel] at h0 h1 h2 h3
  refine written (k := .is_xor) gate (fun g => ?_) (fun g => ?_) (fun g => ?_) (fun g => ?_)
    z0 z1 z2 z3
  · simpa only [g, mul_one] using h0
  · simpa only [g, mul_one] using h1
  · simpa only [g, mul_one] using h2
  · simpa only [g, mul_one] using h3
end

section
open Chips.Bitwise.Bitwise_is_nor

/-- A NOR row writes the bitwise negated disjunction, or zero for register zero. -/
theorem nor_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.NOR (toWord (in_mem_read_0_val w)) (toWord (in_mem_read_1_val w))
      else 0) := by
  obtain ⟨gate, z0, z1, z2, z3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3⟩ := hw
  simp only [Chips.Bitwise.byte_nor.rel] at h0 h1 h2 h3
  refine written (k := .is_nor) gate (fun g => ?_) (fun g => ?_) (fun g => ?_) (fun g => ?_)
    z0 z1 z2 z3
  · simpa only [g, mul_one, sub_self, zero_mul, add_zero] using h0
  · simpa only [g, mul_one, sub_self, zero_mul, add_zero] using h1
  · simpa only [g, mul_one, sub_self, zero_mul, add_zero] using h2
  · simpa only [g, mul_one, sub_self, zero_mul, add_zero] using h3
end

end ZirenDet.Bridge.Alu
