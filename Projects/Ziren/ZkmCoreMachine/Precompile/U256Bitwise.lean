import Projects.Ziren.ZkmCoreMachine.Precompile.Word256
import Projects.Ziren.ZkmCoreMachine.Alu.Bitwise
import Projects.Ziren.ZkmCoreMachine.Forms.Link.U256Bitwise

set_option autoImplicit false
set_option maxRecDepth 100000

/-! `U256_AND`, `U256_OR`, `U256_XOR` and `U256_NOT` rows write the bitwise result of the slots
they read. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu (Encodes wordOp lookups)
open Ziren.Lookup (InTable Selector)
open ZirenDet.Forms.U256Bitwise

/-- The four table lookups of one word: `(operation, r, 0, y, x)`. -/
abbrev WordTable (y x r : Fin 4 → F) (k : Selector) : Prop :=
  InTable (Ziren.Lookup.bitwise (r 0).val (y 0).val (x 0).val k) ∧
  InTable (Ziren.Lookup.bitwise (r 1).val (y 1).val (x 1).val k) ∧
  InTable (Ziren.Lookup.bitwise (r 2).val (y 2).val (x 2).val k) ∧
  InTable (Ziren.Lookup.bitwise (r 3).val (y 3).val (x 3).val k)

private theorem word_table {y x r : Fin 4 → F} {k : Selector} (h : WordTable y x r k) :
    (∀ j, (r j).val ≤ 255) ∧
      toWord [r 0, r 1, r 2, r 3] = wordOp (toWord [y 0, y 1, y 2, y 3])
        (toWord [x 0, x 1, x 2, x 3]) k := by
  obtain ⟨bytes, value⟩ := lookups h.1 h.2.1 h.2.2.1 h.2.2.2
  refine ⟨fun j => ?_, value⟩
  fin_cases j <;> exact bytes _ (by simp)

/-- The same operation on 256 bits. -/
def slotOp (x y : BitVec 256) : Selector → BitVec 256
  | .is_xor => x ^^^ y
  | .is_or => x ||| y
  | .is_and => x &&& y
  | .is_nor => ~~~(x ||| y)

private def anyOp {n : ℕ} (x y : BitVec n) : Selector → BitVec n
  | .is_xor => x ^^^ y
  | .is_or => x ||| y
  | .is_and => x &&& y
  | .is_nor => ~~~(x ||| y)

private theorem op_words (k : Selector) (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Isa.W) :
    wordOp a7 b7 k ++ wordOp a6 b6 k ++ wordOp a5 b5 k ++ wordOp a4 b4 k ++ wordOp a3 b3 k ++
        wordOp a2 b2 k ++ wordOp a1 b1 k ++ wordOp a0 b0 k =
      anyOp (a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0)
        (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) k := by
  cases k <;> simp only [wordOp, anyOp, BitVec.and_append, BitVec.or_append, BitVec.xor_append,
    BitVec.not_append]

private theorem not_words (a0 a1 a2 a3 a4 a5 a6 a7 : Isa.W) :
    ~~~a7 ++ ~~~a6 ++ ~~~a5 ++ ~~~a4 ++ ~~~a3 ++ ~~~a2 ++ ~~~a1 ++ ~~~a0 =
      ~~~(a7 ++ a6 ++ a5 ++ a4 ++ a3 ++ a2 ++ a1 ++ a0) := by
  simp only [BitVec.not_append]

/-- Thirty-two table lookups determine the 256-bit result. -/
theorem table_slots {y x r : Fin 8 → Fin 4 → F} {k : Selector}
    (h0 : WordTable (y 0) (x 0) (r 0) k) (h1 : WordTable (y 1) (x 1) (r 1) k)
    (h2 : WordTable (y 2) (x 2) (r 2) k) (h3 : WordTable (y 3) (x 3) (r 3) k)
    (h4 : WordTable (y 4) (x 4) (r 4) k) (h5 : WordTable (y 5) (x 5) (r 5) k)
    (h6 : WordTable (y 6) (x 6) (r 6) k) (h7 : WordTable (y 7) (x 7) (r 7) k) :
    Encodes256 (words r) (slotOp (slot (words y)) (slot (words x)) k) := by
  obtain ⟨b0, v0⟩ := word_table h0
  obtain ⟨b1, v1⟩ := word_table h1
  obtain ⟨b2, v2⟩ := word_table h2
  obtain ⟨b3, v3⟩ := word_table h3
  obtain ⟨b4, v4⟩ := word_table h4
  obtain ⟨b5, v5⟩ := word_table h5
  obtain ⟨b6, v6⟩ := word_table h6
  obtain ⟨b7, v7⟩ := word_table h7
  have bytes : Bytes r := fun i => by fin_cases i <;> assumption
  refine ⟨byteWords bytes, ?_⟩
  simp only [words, slot_append, v0, v1, v2, v3, v4, v5, v6, v7]
  have key := op_words k (toWord [y 0 0, y 0 1, y 0 2, y 0 3]) (toWord [y 1 0, y 1 1, y 1 2, y 1 3])
    (toWord [y 2 0, y 2 1, y 2 2, y 2 3]) (toWord [y 3 0, y 3 1, y 3 2, y 3 3])
    (toWord [y 4 0, y 4 1, y 4 2, y 4 3]) (toWord [y 5 0, y 5 1, y 5 2, y 5 3])
    (toWord [y 6 0, y 6 1, y 6 2, y 6 3]) (toWord [y 7 0, y 7 1, y 7 2, y 7 3])
    (toWord [x 0 0, x 0 1, x 0 2, x 0 3]) (toWord [x 1 0, x 1 1, x 1 2, x 1 3])
    (toWord [x 2 0, x 2 1, x 2 2, x 2 3]) (toWord [x 3 0, x 3 1, x 3 2, x 3 3])
    (toWord [x 4 0, x 4 1, x 4 2, x 4 3]) (toWord [x 5 0, x 5 1, x 5 2, x 5 3])
    (toWord [x 6 0, x 6 1, x 6 2, x 6 3]) (toWord [x 7 0, x 7 1, x 7 2, x 7 3])
  cases k <;> exact key

/-- One byte of `U256_NOT`. -/
private theorem not_byte {r x : F} (hx : x.val ≤ 255) (e : (r - (255 - x)) = 0) :
    r.val = 255 - x.val := by
  have : r = ((255 - x.val : ℕ) : F) := by
    rw [Nat.cast_sub hx, ZMod.natCast_zmod_val]
    push_cast
    linear_combination e
  rw [this, ZMod.val_natCast_of_lt (by unfold KB; omega)]

/-- The four complement equations of one word. -/
abbrev WordNot (x r : Fin 4 → F) : Prop :=
  (r 0 - (255 - x 0)) = 0 ∧ (r 1 - (255 - x 1)) = 0 ∧ (r 2 - (255 - x 2)) = 0 ∧
    (r 3 - (255 - x 3)) = 0

private theorem word_not {x r : Fin 4 → F} (hx : ∀ j, (x j).val ≤ 255) (h : WordNot x r) :
    (∀ j, (r j).val ≤ 255) ∧ toWord [r 0, r 1, r 2, r 3] = ~~~toWord [x 0, x 1, x 2, x 3] := by
  have e0 := not_byte (hx 0) h.1
  have e1 := not_byte (hx 1) h.2.1
  have e2 := not_byte (hx 2) h.2.2.1
  have e3 := not_byte (hx 3) h.2.2.2
  have := hx 0
  have := hx 1
  have := hx 2
  have := hx 3
  constructor
  · have r0 : (r 0).val ≤ 255 := by omega
    have r1 : (r 1).val ≤ 255 := by omega
    have r2 : (r 2).val ≤ 255 := by omega
    have r3 : (r 3).val ≤ 255 := by omega
    intro j
    fin_cases j <;> assumption
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_not]
    simp only [toWord, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
    omega

/-- Thirty-two complement equations determine the 256-bit complement. -/
theorem not_slots {x r : Fin 8 → Fin 4 → F} (hx : Bytes x)
    (h0 : WordNot (x 0) (r 0)) (h1 : WordNot (x 1) (r 1)) (h2 : WordNot (x 2) (r 2))
    (h3 : WordNot (x 3) (r 3)) (h4 : WordNot (x 4) (r 4)) (h5 : WordNot (x 5) (r 5))
    (h6 : WordNot (x 6) (r 6)) (h7 : WordNot (x 7) (r 7)) :
    Encodes256 (words r) (~~~slot (words x)) := by
  obtain ⟨b0, v0⟩ := word_not (hx 0) h0
  obtain ⟨b1, v1⟩ := word_not (hx 1) h1
  obtain ⟨b2, v2⟩ := word_not (hx 2) h2
  obtain ⟨b3, v3⟩ := word_not (hx 3) h3
  obtain ⟨b4, v4⟩ := word_not (hx 4) h4
  obtain ⟨b5, v5⟩ := word_not (hx 5) h5
  obtain ⟨b6, v6⟩ := word_not (hx 6) h6
  obtain ⟨b7, v7⟩ := word_not (hx 7) h7
  have bytes : Bytes r := fun i => by fin_cases i <;> assumption
  refine ⟨byteWords bytes, ?_⟩
  simp only [words, slot_append, v0, v1, v2, v3, v4, v5, v6, v7]
  exact not_words _ _ _ _ _ _ _ _

/-- The slot `x` before the call. -/
abbrev bitwiseX (row : U256BitwiseCols) : Fin 8 → Fin 4 → F := fun i => (row.x i).prev_value

/-- The slot `y`. -/
abbrev bitwiseY (row : U256BitwiseCols) : Fin 8 → Fin 4 → F := fun i => (row.y i).access.value

section
open U256Bitwise_is_and

/-- A `U256_AND` row writes the bitwise conjunction of `y` and `x` to the slot `x`. -/
theorem u256_and (row : U256BitwiseCols) (aux : Aux) (h : Constraints row aux) :
    Encodes256 (words row.result)
      (slot (words (bitwiseY row)) &&& slot (words (bitwiseX row))) := by
  obtain ⟨-, -, -, -, -, -, -, -, b4, b5, -, -, -, -, -⟩ := h
  simp only [Group.byte_send__4, Group.byte_send__5, Chips.U256Bitwise.byte_and.rel] at b4 b5
  casesm* _ ∧ _
  refine table_slots (y := bitwiseY row) (x := bitwiseX row) (k := .is_and)
    ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ <;> with_reducible assumption

end

section
open Chips.U256Bitwise.U256Bitwise_is_and

/-- The same statement on the ports of the raw extraction: `mem_write[2i+1]` is word `i` of
the result, `mem_read[2i]` word `i` of `y` and `mem_read[2i+1]` word `i` of `x`. -/
theorem u256_and_raw (w : W) (hw : constraints w) :
    Encodes256 [out_mem_write_1_val w, out_mem_write_3_val w, out_mem_write_5_val w,
      out_mem_write_7_val w, out_mem_write_9_val w, out_mem_write_11_val w,
      out_mem_write_13_val w, out_mem_write_15_val w]
      (slot [in_mem_read_0_val w, in_mem_read_2_val w, in_mem_read_4_val w, in_mem_read_6_val w,
        in_mem_read_8_val w, in_mem_read_10_val w, in_mem_read_12_val w,
        in_mem_read_14_val w] &&&
        slot [in_mem_read_1_val w, in_mem_read_3_val w, in_mem_read_5_val w, in_mem_read_7_val w,
          in_mem_read_9_val w, in_mem_read_11_val w, in_mem_read_13_val w,
          in_mem_read_15_val w]) := by
  obtain ⟨row, aux, rfl⟩ := U256Bitwise_is_and.toRaw_surjective w
  exact u256_and row aux ((U256Bitwise_is_and.link row aux).mp hw)

end

section
open U256Bitwise_is_or

/-- A `U256_OR` row writes the bitwise disjunction of `y` and `x` to the slot `x`. -/
theorem u256_or (row : U256BitwiseCols) (aux : Aux) (h : Constraints row aux) :
    Encodes256 (words row.result)
      (slot (words (bitwiseY row)) ||| slot (words (bitwiseX row))) := by
  obtain ⟨-, -, -, -, -, -, -, -, b4, b5, -, -, -, -, -⟩ := h
  simp only [Group.byte_send__4, Group.byte_send__5, Chips.U256Bitwise.byte_or.rel] at b4 b5
  casesm* _ ∧ _
  refine table_slots (y := bitwiseY row) (x := bitwiseX row) (k := .is_or)
    ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ <;> with_reducible assumption

end

section
open Chips.U256Bitwise.U256Bitwise_is_or

/-- The same statement on the ports of the raw extraction: `mem_write[2i+1]` is word `i` of
the result, `mem_read[2i]` word `i` of `y` and `mem_read[2i+1]` word `i` of `x`. -/
theorem u256_or_raw (w : W) (hw : constraints w) :
    Encodes256 [out_mem_write_1_val w, out_mem_write_3_val w, out_mem_write_5_val w,
      out_mem_write_7_val w, out_mem_write_9_val w, out_mem_write_11_val w,
      out_mem_write_13_val w, out_mem_write_15_val w]
      (slot [in_mem_read_0_val w, in_mem_read_2_val w, in_mem_read_4_val w, in_mem_read_6_val w,
        in_mem_read_8_val w, in_mem_read_10_val w, in_mem_read_12_val w,
        in_mem_read_14_val w] |||
        slot [in_mem_read_1_val w, in_mem_read_3_val w, in_mem_read_5_val w, in_mem_read_7_val w,
          in_mem_read_9_val w, in_mem_read_11_val w, in_mem_read_13_val w,
          in_mem_read_15_val w]) := by
  obtain ⟨row, aux, rfl⟩ := U256Bitwise_is_or.toRaw_surjective w
  exact u256_or row aux ((U256Bitwise_is_or.link row aux).mp hw)

end

section
open U256Bitwise_is_xor

/-- A `U256_XOR` row writes the bitwise exclusive disjunction of `y` and `x` to the slot `x`. -/
theorem u256_xor (row : U256BitwiseCols) (aux : Aux) (h : Constraints row aux) :
    Encodes256 (words row.result)
      (slot (words (bitwiseY row)) ^^^ slot (words (bitwiseX row))) := by
  obtain ⟨-, -, -, -, -, -, -, -, b4, b5, -, -, -, -, -⟩ := h
  simp only [Group.byte_send__4, Group.byte_send__5, Chips.U256Bitwise.byte_xor.rel] at b4 b5
  casesm* _ ∧ _
  refine table_slots (y := bitwiseY row) (x := bitwiseX row) (k := .is_xor)
    ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ <;> with_reducible assumption

end

section
open Chips.U256Bitwise.U256Bitwise_is_xor

/-- The same statement on the ports of the raw extraction: `mem_write[2i+1]` is word `i` of
the result, `mem_read[2i]` word `i` of `y` and `mem_read[2i+1]` word `i` of `x`. -/
theorem u256_xor_raw (w : W) (hw : constraints w) :
    Encodes256 [out_mem_write_1_val w, out_mem_write_3_val w, out_mem_write_5_val w,
      out_mem_write_7_val w, out_mem_write_9_val w, out_mem_write_11_val w,
      out_mem_write_13_val w, out_mem_write_15_val w]
      (slot [in_mem_read_0_val w, in_mem_read_2_val w, in_mem_read_4_val w, in_mem_read_6_val w,
        in_mem_read_8_val w, in_mem_read_10_val w, in_mem_read_12_val w,
        in_mem_read_14_val w] ^^^
        slot [in_mem_read_1_val w, in_mem_read_3_val w, in_mem_read_5_val w, in_mem_read_7_val w,
          in_mem_read_9_val w, in_mem_read_11_val w, in_mem_read_13_val w,
          in_mem_read_15_val w]) := by
  obtain ⟨row, aux, rfl⟩ := U256Bitwise_is_xor.toRaw_surjective w
  exact u256_xor row aux ((U256Bitwise_is_xor.link row aux).mp hw)

end

section
open U256Bitwise_is_not

/-- A `U256_NOT` row writes the bitwise complement of `x` to the slot `x`. -/
theorem u256_not (row : U256BitwiseCols) (aux : Aux) (h : Constraints row aux) :
    Encodes256 (words row.result) (~~~slot (words (bitwiseX row))) := by
  obtain ⟨-, -, -, e, -, m0, m1, -, -⟩ := h
  simp only [Group.eval, Group.memory_send__0, Group.memory_send__1] at e m0 m1
  casesm* _ ∧ _
  have hx : Bytes (bitwiseX row) := by slot_bytes
  refine not_slots hx ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ <;>
    with_reducible assumption

end

section
open Chips.U256Bitwise.U256Bitwise_is_not

/-- The complement on the ports of the raw extraction. A `U256_NOT` row accesses only `x`:
`mem_read[i]` is word `i` of `x` and `mem_write[i]` word `i` of the result. -/
theorem u256_not_raw (w : W) (hw : constraints w) :
    Encodes256 [out_mem_write_0_val w, out_mem_write_1_val w, out_mem_write_2_val w,
      out_mem_write_3_val w, out_mem_write_4_val w, out_mem_write_5_val w,
      out_mem_write_6_val w, out_mem_write_7_val w]
      (~~~slot [in_mem_read_0_val w, in_mem_read_1_val w, in_mem_read_2_val w, in_mem_read_3_val w,
        in_mem_read_4_val w, in_mem_read_5_val w, in_mem_read_6_val w, in_mem_read_7_val w]) := by
  obtain ⟨row, aux, rfl⟩ := U256Bitwise_is_not.toRaw_surjective w
  exact u256_not row aux ((U256Bitwise_is_not.link row aux).mp hw)

end

end ZirenDet.Bridge.Precompile
