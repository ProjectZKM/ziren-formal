import Projects.Ziren.ZkmCoreMachine.Precompile.Borrow256
import Projects.Ziren.ZkmCoreMachine.Forms.Link.U256Compare

set_option autoImplicit false
set_option maxRecDepth 100000

/-! `U256_LT`, `U256_GT`, `U256_SLT`, `U256_SGT`, `U256_EQ` and `U256_ISZERO` rows write the
comparison of the slots they read as a bit. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet
open ZirenDet.Forms.U256Compare

/-- The slot `x` before the call. -/
abbrev compareX (row : U256CompareCols) : Fin 8 → Fin 4 → F := fun i => (row.x i).prev_value

/-- The slot `y`. -/
abbrev compareY (row : U256CompareCols) : Fin 8 → Fin 4 → F := fun i => (row.y i).access.value

section
open U256Compare_is_lt

/-- A `U256_LT` row writes one exactly when `y < x`, and zero otherwise. -/
theorem u256_lt (row : U256CompareCols) (aux : Aux) (h : Constraints row aux) :
    row.flag = if slot (words (compareY row)) < slot (words (compareX row)) then 1 else 0 := by
  have rows : SubRows (compareY row) (compareX row) row.borrow row.diff := h.eval__0
  obtain ⟨-, -, -, -, -, e, b0, b1, m0, m1, m2, -, -⟩ := h
  simp only [Group.eval__1, Group.byte_send__0, Group.byte_send__1, Group.memory_send__0,
    Group.memory_send__1, Group.memory_send__2] at e b0 b1 m0 m1 m2
  casesm* _ ∧ _
  exact lt_flag (by slot_bytes) (by slot_bytes) (by diff_limbs) rows (by with_reducible assumption)

end

section
open Chips.U256Compare.U256Compare_is_lt

/-- The same statement on the ports of the raw extraction: `mem_write[1]` holds the flag,
`mem_read[2i]` is word `i` of `y` and `mem_read[2i+1]` word `i` of `x`. -/
theorem u256_lt_raw (w : W) (hw : constraints w) :
    out_mem_write_1_val w =
      [if slot [in_mem_read_0_val w, in_mem_read_2_val w, in_mem_read_4_val w, in_mem_read_6_val w,
        in_mem_read_8_val w, in_mem_read_10_val w, in_mem_read_12_val w,
        in_mem_read_14_val w] <
          slot [in_mem_read_1_val w, in_mem_read_3_val w, in_mem_read_5_val w, in_mem_read_7_val w,
          in_mem_read_9_val w, in_mem_read_11_val w, in_mem_read_13_val w,
          in_mem_read_15_val w] then 1 else 0] := by
  obtain ⟨row, aux, rfl⟩ := U256Compare_is_lt.toRaw_surjective w
  exact congrArg (fun f => [f]) (u256_lt row aux ((U256Compare_is_lt.link row aux).mp hw))

end

section
open U256Compare_is_gt

/-- A `U256_GT` row writes one exactly when `y > x`, stated as `x < y`, and zero otherwise. -/
theorem u256_gt (row : U256CompareCols) (aux : Aux) (h : Constraints row aux) :
    row.flag = if slot (words (compareX row)) < slot (words (compareY row)) then 1 else 0 := by
  have rows : SubRows (compareX row) (compareY row) row.borrow row.diff := swapRows h.eval__0
  obtain ⟨-, -, -, -, -, e, b0, b1, m0, m1, m2, -, -⟩ := h
  simp only [Group.eval__1, Group.byte_send__0, Group.byte_send__1, Group.memory_send__0,
    Group.memory_send__1, Group.memory_send__2] at e b0 b1 m0 m1 m2
  casesm* _ ∧ _
  exact lt_flag (by slot_bytes) (by slot_bytes) (by diff_limbs) rows (by with_reducible assumption)

end

section
open Chips.U256Compare.U256Compare_is_gt

/-- The same statement on the ports of the raw extraction: `mem_write[1]` holds the flag,
`mem_read[2i]` is word `i` of `y` and `mem_read[2i+1]` word `i` of `x`. -/
theorem u256_gt_raw (w : W) (hw : constraints w) :
    out_mem_write_1_val w =
      [if slot [in_mem_read_1_val w, in_mem_read_3_val w, in_mem_read_5_val w, in_mem_read_7_val w,
        in_mem_read_9_val w, in_mem_read_11_val w, in_mem_read_13_val w,
        in_mem_read_15_val w] <
          slot [in_mem_read_0_val w, in_mem_read_2_val w, in_mem_read_4_val w, in_mem_read_6_val w,
          in_mem_read_8_val w, in_mem_read_10_val w, in_mem_read_12_val w,
          in_mem_read_14_val w] then 1 else 0] := by
  obtain ⟨row, aux, rfl⟩ := U256Compare_is_gt.toRaw_surjective w
  exact congrArg (fun f => [f]) (u256_gt row aux ((U256Compare_is_gt.link row aux).mp hw))

end

section
open U256Compare_is_slt

/-- A `U256_SLT` row writes one exactly when `y < x` as two's complement integers, and zero
otherwise. -/
theorem u256_slt (row : U256CompareCols) (aux : Aux) (h : Constraints row aux) :
    row.flag =
      if (slot (words (compareY row))).slt (slot (words (compareX row))) then 1 else 0 := by
  have rows : SubRows (compareY row) (compareX row) row.borrow row.diff := h.eval__0
  obtain ⟨-, -, -, -, -, e, b0, b1, m0, m1, m2, -, -⟩ := h
  simp only [Group.eval__1, Group.byte_send__0, Group.byte_send__1, Group.memory_send__0,
    Group.memory_send__1, Group.memory_send__2] at e b0 b1 m0 m1 m2
  casesm* _ ∧ _
  have top : ∀ (byte m : F), (∃ low : F, (byte - ((m * 128) + low)) = 0 ∧ low.val ≤ 127) →
      ∃ low : F, (byte - ((m * 128) + low)) = 0 ∧ low.val ≤ 127 := fun _ _ t => t
  obtain ⟨lx, ex, hlx⟩ := top ((row.x 7).prev_value 3) row.msb_x
    ⟨_, by with_reducible assumption, by with_reducible assumption⟩
  obtain ⟨ly, ey, hly⟩ := top ((row.y 7).access.value 3) row.msb_y
    ⟨_, by with_reducible assumption, by with_reducible assumption⟩
  have sign :
      (row.sign_differs - ((row.msb_x + row.msb_y) - ((row.msb_x * 2) * row.msb_y))) = 0 := by
    with_reducible assumption
  exact slt_flag (a := compareY row) (b := compareX row) (ma := row.msb_y) (mb := row.msb_x)
    (sd := row.sign_differs) (flag := row.flag)
    (by slot_bytes) (by slot_bytes) (by diff_limbs) rows (by with_reducible assumption)
    hly ey (by with_reducible assumption) hlx ex
    (by linear_combination sign) (by with_reducible assumption)

end

section
open Chips.U256Compare.U256Compare_is_slt

/-- The same statement on the ports of the raw extraction. -/
theorem u256_slt_raw (w : W) (hw : constraints w) :
    out_mem_write_1_val w =
      [if (slot [in_mem_read_0_val w, in_mem_read_2_val w, in_mem_read_4_val w, in_mem_read_6_val w,
        in_mem_read_8_val w, in_mem_read_10_val w, in_mem_read_12_val w,
        in_mem_read_14_val w]).slt
          (slot [in_mem_read_1_val w, in_mem_read_3_val w, in_mem_read_5_val w, in_mem_read_7_val w,
          in_mem_read_9_val w, in_mem_read_11_val w, in_mem_read_13_val w,
          in_mem_read_15_val w]) then 1 else 0] := by
  obtain ⟨row, aux, rfl⟩ := U256Compare_is_slt.toRaw_surjective w
  exact congrArg (fun f => [f]) (u256_slt row aux ((U256Compare_is_slt.link row aux).mp hw))

end

section
open U256Compare_is_sgt

/-- A `U256_SGT` row writes one exactly when `y > x`, stated as `x < y`, as two's complement
integers, and zero otherwise. -/
theorem u256_sgt (row : U256CompareCols) (aux : Aux) (h : Constraints row aux) :
    row.flag =
      if (slot (words (compareX row))).slt (slot (words (compareY row))) then 1 else 0 := by
  have rows : SubRows (compareX row) (compareY row) row.borrow row.diff := swapRows h.eval__0
  obtain ⟨-, -, -, -, -, e, b0, b1, m0, m1, m2, -, -⟩ := h
  simp only [Group.eval__1, Group.byte_send__0, Group.byte_send__1, Group.memory_send__0,
    Group.memory_send__1, Group.memory_send__2] at e b0 b1 m0 m1 m2
  casesm* _ ∧ _
  have top : ∀ (byte m : F), (∃ low : F, (byte - ((m * 128) + low)) = 0 ∧ low.val ≤ 127) →
      ∃ low : F, (byte - ((m * 128) + low)) = 0 ∧ low.val ≤ 127 := fun _ _ t => t
  obtain ⟨lx, ex, hlx⟩ := top ((row.x 7).prev_value 3) row.msb_x
    ⟨_, by with_reducible assumption, by with_reducible assumption⟩
  obtain ⟨ly, ey, hly⟩ := top ((row.y 7).access.value 3) row.msb_y
    ⟨_, by with_reducible assumption, by with_reducible assumption⟩
  have sign :
      (row.sign_differs - ((row.msb_x + row.msb_y) - ((row.msb_x * 2) * row.msb_y))) = 0 := by
    with_reducible assumption
  exact slt_flag (a := compareX row) (b := compareY row) (ma := row.msb_x) (mb := row.msb_y)
    (sd := row.sign_differs) (flag := row.flag)
    (by slot_bytes) (by slot_bytes) (by diff_limbs) rows (by with_reducible assumption)
    hlx ex (by with_reducible assumption) hly ey
    (by linear_combination sign) (by with_reducible assumption)

end

section
open Chips.U256Compare.U256Compare_is_sgt

/-- The same statement on the ports of the raw extraction. -/
theorem u256_sgt_raw (w : W) (hw : constraints w) :
    out_mem_write_1_val w =
      [if (slot [in_mem_read_1_val w, in_mem_read_3_val w, in_mem_read_5_val w, in_mem_read_7_val w,
        in_mem_read_9_val w, in_mem_read_11_val w, in_mem_read_13_val w,
        in_mem_read_15_val w]).slt
          (slot [in_mem_read_0_val w, in_mem_read_2_val w, in_mem_read_4_val w, in_mem_read_6_val w,
          in_mem_read_8_val w, in_mem_read_10_val w, in_mem_read_12_val w,
          in_mem_read_14_val w]) then 1 else 0] := by
  obtain ⟨row, aux, rfl⟩ := U256Compare_is_sgt.toRaw_surjective w
  exact congrArg (fun f => [f]) (u256_sgt row aux ((U256Compare_is_sgt.link row aux).mp hw))

end

section
open U256Compare_is_eq

/-- A `U256_EQ` row writes one exactly when `y = x`, and zero otherwise. -/
theorem u256_eq (row : U256CompareCols) (aux : Aux) (h : Constraints row aux) :
    row.flag = if slot (words (compareY row)) = slot (words (compareX row)) then 1 else 0 := by
  have rows : SubRows (compareY row) (compareX row) row.borrow row.diff := h.eval__0
  obtain ⟨-, -, -, -, -, e, b0, b1, m0, m1, m2, -, -⟩ := h
  simp only [Group.eval__1, Group.byte_send__0, Group.byte_send__1, Group.memory_send__0,
    Group.memory_send__1, Group.memory_send__2] at e b0 b1 m0 m1 m2
  casesm* _ ∧ _
  exact eq_flag (inv := row.diff_sum_inv) (by slot_bytes) (by slot_bytes) (by diff_limbs) rows
    (by with_reducible assumption) (by with_reducible assumption)

end

section
open Chips.U256Compare.U256Compare_is_eq

/-- The same statement on the ports of the raw extraction. -/
theorem u256_eq_raw (w : W) (hw : constraints w) :
    out_mem_write_1_val w =
      [if slot [in_mem_read_0_val w, in_mem_read_2_val w, in_mem_read_4_val w, in_mem_read_6_val w,
        in_mem_read_8_val w, in_mem_read_10_val w, in_mem_read_12_val w,
        in_mem_read_14_val w] =
          slot [in_mem_read_1_val w, in_mem_read_3_val w, in_mem_read_5_val w, in_mem_read_7_val w,
          in_mem_read_9_val w, in_mem_read_11_val w, in_mem_read_13_val w,
          in_mem_read_15_val w] then 1 else 0] := by
  obtain ⟨row, aux, rfl⟩ := U256Compare_is_eq.toRaw_surjective w
  exact congrArg (fun f => [f]) (u256_eq row aux ((U256Compare_is_eq.link row aux).mp hw))

end

/-- The 32 limbs of a slot are zero. -/
private theorem zero_slot {w : Fin 8 → Fin 4 → F}
    (h : (w 0 0 = 0 ∧ w 0 1 = 0 ∧ w 0 2 = 0 ∧ w 0 3 = 0) ∧
      (w 1 0 = 0 ∧ w 1 1 = 0 ∧ w 1 2 = 0 ∧ w 1 3 = 0) ∧
      (w 2 0 = 0 ∧ w 2 1 = 0 ∧ w 2 2 = 0 ∧ w 2 3 = 0) ∧
      (w 3 0 = 0 ∧ w 3 1 = 0 ∧ w 3 2 = 0 ∧ w 3 3 = 0) ∧
      (w 4 0 = 0 ∧ w 4 1 = 0 ∧ w 4 2 = 0 ∧ w 4 3 = 0) ∧
      (w 5 0 = 0 ∧ w 5 1 = 0 ∧ w 5 2 = 0 ∧ w 5 3 = 0) ∧
      (w 6 0 = 0 ∧ w 6 1 = 0 ∧ w 6 2 = 0 ∧ w 6 3 = 0) ∧
      (w 7 0 = 0 ∧ w 7 1 = 0 ∧ w 7 2 = 0 ∧ w 7 3 = 0)) :
    Bytes w ∧ slot (words w) = 0 := by
  casesm* _ ∧ _
  have zero : ∀ i j, w i j = 0 := fun i j => by fin_cases i <;> fin_cases j <;> assumption
  have bytes : Bytes w := fun i j => by rw [zero i j, ZMod.val_zero]; omega
  refine ⟨bytes, ?_⟩
  rw [slot_words bytes]
  simp only [value, wordVal, zero, ZMod.val_zero]
  rfl

section
open U256Compare_is_iszero

/-- A `U256_ISZERO` row writes one exactly when `x = 0`, and zero otherwise. -/
theorem u256_iszero (row : U256CompareCols) (aux : Aux) (h : Constraints row aux) :
    row.flag = if slot (words (compareX row)) = 0 then 1 else 0 := by
  have rows : SubRows (compareY row) (compareX row) row.borrow row.diff := h.eval__1
  obtain ⟨-, -, -, z, -, e, b0, b1, m0, m1, -, -⟩ := h
  simp only [Group.eval__0, Group.eval__2, Group.byte_send__0, Group.byte_send__1,
    Group.memory_send__0, Group.memory_send__1] at z e b0 b1 m0 m1
  casesm* _ ∧ _
  obtain ⟨hy, y0⟩ := zero_slot (w := compareY row)
    (by refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      with_reducible assumption)
  have flag := eq_flag (inv := row.diff_sum_inv) hy (by slot_bytes) (by diff_limbs) rows
    (by with_reducible assumption) (by with_reducible assumption)
  rw [y0] at flag
  by_cases zero : slot (words (compareX row)) = 0
  · rw [flag, ite_eq_left zero, ite_eq_left zero.symm]
  · rw [flag, ite_eq_right zero, ite_eq_right (fun h => zero h.symm)]

end

section
open Chips.U256Compare.U256Compare_is_iszero

/-- The same statement on the ports of the raw extraction. A `U256_ISZERO` row accesses only
`x`: `mem_read[i]` is word `i` of `x` and `mem_write[0]` holds the flag. -/
theorem u256_iszero_raw (w : W) (hw : constraints w) :
    out_mem_write_0_val w =
      [if slot [in_mem_read_0_val w, in_mem_read_1_val w, in_mem_read_2_val w, in_mem_read_3_val w,
        in_mem_read_4_val w, in_mem_read_5_val w, in_mem_read_6_val w,
        in_mem_read_7_val w] = 0 then 1 else 0] := by
  obtain ⟨row, aux, rfl⟩ := U256Compare_is_iszero.toRaw_surjective w
  exact congrArg (fun f => [f])
    (u256_iszero row aux ((U256Compare_is_iszero.link row aux).mp hw))

end

end ZirenDet.Bridge.Precompile
