import Projects.Ziren.ZkmCoreMachine.Integer.Address
import ZirenDet.Chips.LoadWord
import ZirenDet.Chips.LoadNarrow

/-! LW, LL, LB, LBU, LH and LHU rows. A row reads the memory word at the aligned address and
writes the selected and extended part to the destination register. The word read is a premise of
the memory bus. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu

section
open Chips.LoadWord.LoadWord_is_lw

/-- An LW row reads the word at the sum of base and offset, which is aligned, and writes
it to the destination, or zero for register zero. The memory word and the base keep their values. -/
theorem lw_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 = 0 ∧
    Encodes (out_mem_write_2_val w)
      (if in_program_op_a_0 w = 0 then toWord (in_mem_read_0_val w) else 0) ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_0_val w ∧ out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.LoadWord.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v341
  refine ⟨acc, ?_, ?_, ?_, rfl, rfl⟩
  · rw [show w.v30 = 0 from fact!] at low
    exact low.symm
  · refine gated_word (z := w.v9) fact! fact! fact! fact! fun hz => ?_
    change w.v9 = 0 at hz
    have e {a m : F} (h : a - m * (1 - w.v9) = 0) : a = m := by
      rw [hz] at h
      linear_combination h
    rw [e (a := w.v14) (m := w.v34) fact!, e (a := w.v15) (m := w.v35) fact!,
      e (a := w.v16) (m := w.v36) fact!, e (a := w.v17) (m := w.v37) fact!]
    exact encodes_limbs fact! fact! fact! fact! rfl
  · change w.v344 = w.v341
    rw [sub_eq_zero.mp (show w.v344 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v341 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
end

section
open Chips.LoadWord.LoadWord_is_ll

/-- An LL row loads a word exactly like LW. -/
theorem ll_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 = 0 ∧
    Encodes (out_mem_write_2_val w)
      (if in_program_op_a_0 w = 0 then toWord (in_mem_read_0_val w) else 0) ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_0_val w ∧ out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.LoadWord.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v346
  refine ⟨acc, ?_, ?_, ?_, rfl, rfl⟩
  · rw [show w.v30 = 0 from fact!] at low
    exact low.symm
  · refine gated_word (z := w.v9) fact! fact! fact! fact! fun hz => ?_
    change w.v9 = 0 at hz
    have e {a m : F} (h : a - m * (1 - w.v9) = 0) : a = m := by
      rw [hz] at h
      linear_combination h
    rw [e (a := w.v14) (m := w.v34) fact!, e (a := w.v15) (m := w.v35) fact!,
      e (a := w.v16) (m := w.v36) fact!, e (a := w.v17) (m := w.v37) fact!]
    exact encodes_limbs fact! fact! fact! fact! rfl
  · change w.v349 = w.v346
    rw [sub_eq_zero.mp (show w.v349 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v346 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
end

section
open Chips.LoadNarrow.LoadNarrow_is_lb

/-- An LB row writes the sign extension of the addressed byte of the memory word, or zero for
register zero. -/
theorem lb_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (byteAt (toWord (in_mem_read_0_val w))
        ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)).signExtend 32
      else 0) ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_0_val w ∧ out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v363
  have lt : (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  have flags := offset_flags (f1 := w.v47) (f2 := w.v48) (f3 := w.v49) low lt fact! fact! fact!
    fact!
  have val := chosen_byte (x := w.v50) (m0 := w.v34) (m1 := w.v35) (m2 := w.v36) (m3 := w.v37) lt
    fact! fact! fact! fact! flags fact!
  have hx : w.v50.val ≤ 255 := by
    have := (byteAt (toWord [w.v34, w.v35, w.v36, w.v37])
      ((toWord [w.v19, w.v20, w.v21, w.v22] + toWord [w.v5, w.v6, w.v7, w.v8]).toNat % 4)).isLt
    omega
  obtain ⟨sv, fill, one⟩ := sign_split (x := w.v52) (s := w.v53) (r := w.v364) fact! fact! fact!
  rw [show w.v52 = w.v50 from sub_eq_zero.mp fact!] at sv
  refine ⟨acc, ?_, ?_, rfl, rfl⟩
  · refine loaded (z := w.v9) (x0 := w.v50) (x1 := w.v51 + w.v54) (x2 := w.v55) (x3 := w.v55) fact!
      fact! fact! fact! fact! fact! fact! fact! ?_
    rw [show w.v51 = 0 from fact!, zero_add,
      sub_eq_zero.mp (show w.v54 - w.v53 * 255 = 0 from fact!),
      sub_eq_zero.mp (show w.v55 - w.v53 * 255 = 0 from fact!)]
    refine encodes_nat hx (by omega) (by omega) (by omega) ?_
    have val' : w.v50.val = (byteAt (toWord (in_mem_read_0_val w))
      ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)).toNat := val
    rw [sext8_nat, ← val', num, fill]
    split <;> omega
  · change w.v367 = w.v363
    rw [sub_eq_zero.mp (show w.v367 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v363 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
end

section
open Chips.LoadNarrow.LoadNarrow_is_lbu

/-- An LBU row writes the zero extension of the addressed byte of the memory word, or zero
for register zero. -/
theorem lbu_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (byteAt (toWord (in_mem_read_0_val w))
        ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)).zeroExtend 32
      else 0) ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_0_val w ∧ out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v369
  have lt : (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  have flags := offset_flags (f1 := w.v47) (f2 := w.v48) (f3 := w.v49) low lt fact! fact! fact!
    fact!
  have val := chosen_byte (x := w.v50) (m0 := w.v34) (m1 := w.v35) (m2 := w.v36) (m3 := w.v37) lt
    fact! fact! fact! fact! flags fact!
  have hx : w.v50.val ≤ 255 := by
    have := (byteAt (toWord [w.v34, w.v35, w.v36, w.v37])
      ((toWord [w.v19, w.v20, w.v21, w.v22] + toWord [w.v5, w.v6, w.v7, w.v8]).toNat % 4)).isLt
    omega
  refine ⟨acc, ?_, ?_, rfl, rfl⟩
  · refine loaded (z := w.v9) (x0 := w.v50) (x1 := w.v51 + w.v54) (x2 := w.v55) (x3 := w.v55) fact!
      fact! fact! fact! fact! fact! fact! fact! ?_
    rw [show w.v51 = 0 from fact!, show w.v54 = 0 from fact!, show w.v55 = 0 from fact!, zero_add]
    refine encodes_nat hx (by decide) (by decide) (by decide) ?_
    have val' : w.v50.val = (byteAt (toWord (in_mem_read_0_val w))
      ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)).toNat := val
    rw [zext_nat _ (by decide), ← val', num, ZMod.val_zero]
    omega
  · change w.v372 = w.v369
    rw [sub_eq_zero.mp (show w.v372 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v369 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
end

section
open Chips.LoadNarrow.LoadNarrow_is_lh

/-- An LH row has an even address. It writes the sign extension of the addressed half of the
memory word, or zero for register zero. -/
theorem lh_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 % 2 = 0 ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (halfAt (toWord (in_mem_read_0_val w))
        ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)).signExtend 32
      else 0) ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_0_val w ∧ out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v374
  have lt : (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  have flags := offset_flags (f1 := w.v47) (f2 := w.v48) (f3 := w.v49) low lt fact! fact! fact!
    fact!
  obtain ⟨even, hx, hy, val⟩ := chosen_half (x := w.v50) (y := w.v51) (m0 := w.v34) (m1 := w.v35)
    (m2 := w.v36) (m3 := w.v37) lt fact! fact! fact! fact! flags fact! fact! fact!
  obtain ⟨sv, fill, one⟩ := sign_split (x := w.v52) (s := w.v53) (r := w.v375) fact! fact! fact!
  rw [show w.v52 = w.v51 from sub_eq_zero.mp fact!] at sv
  refine ⟨acc, by omega, ?_, ?_, rfl, rfl⟩
  · refine loaded (z := w.v9) (x0 := w.v50) (x1 := w.v51 + w.v54) (x2 := w.v55) (x3 := w.v55) fact!
      fact! fact! fact! fact! fact! fact! fact! ?_
    rw [show w.v54 = 0 from fact!, add_zero,
      sub_eq_zero.mp (show w.v55 - w.v53 * 255 = 0 from fact!)]
    refine encodes_nat hx hy (by omega) (by omega) ?_
    have val' : w.v50.val + 256 * w.v51.val = (halfAt (toWord (in_mem_read_0_val w))
      ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)).toNat := val
    rw [sext16_nat, ← val', num, fill]
    split <;> omega
  · change w.v378 = w.v374
    rw [sub_eq_zero.mp (show w.v378 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v374 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
end

section
open Chips.LoadNarrow.LoadNarrow_is_lhu

/-- An LHU row has an even address. It writes the zero extension of the addressed half of the
memory word, or zero for register zero. -/
theorem lhu_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 % 2 = 0 ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      (halfAt (toWord (in_mem_read_0_val w))
        ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)).zeroExtend 32
      else 0) ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_0_val w ∧ out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.LoadNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v380
  have lt : (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  have flags := offset_flags (f1 := w.v47) (f2 := w.v48) (f3 := w.v49) low lt fact! fact! fact!
    fact!
  obtain ⟨even, hx, hy, val⟩ := chosen_half (x := w.v50) (y := w.v51) (m0 := w.v34) (m1 := w.v35)
    (m2 := w.v36) (m3 := w.v37) lt fact! fact! fact! fact! flags fact! fact! fact!
  refine ⟨acc, by omega, ?_, ?_, rfl, rfl⟩
  · refine loaded (z := w.v9) (x0 := w.v50) (x1 := w.v51 + w.v54) (x2 := w.v55) (x3 := w.v55) fact!
      fact! fact! fact! fact! fact! fact! fact! ?_
    rw [show w.v54 = 0 from fact!, show w.v55 = 0 from fact!, add_zero]
    refine encodes_nat hx hy (by decide) (by decide) ?_
    have val' : w.v50.val + 256 * w.v51.val = (halfAt (toWord (in_mem_read_0_val w))
      ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)).toNat := val
    rw [zext_nat _ (by decide), ← val', num, ZMod.val_zero]
    omega
  · change w.v383 = w.v380
    rw [sub_eq_zero.mp (show w.v383 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v380 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
end

end ZirenDet.Bridge.Integer
