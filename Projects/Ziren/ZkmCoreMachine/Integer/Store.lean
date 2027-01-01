import Projects.Ziren.ZkmCoreMachine.Integer.Address
import ZirenDet.Chips.StoreWord
import ZirenDet.Chips.StoreNarrow

/-! SW, SC, SB and SH rows. A row reads the memory word at the aligned address and writes it
back with the source register, or with its low byte or half at the addressed position. The word
read is a premise of the memory bus. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu
open private glue from Projects.Ziren.ZkmCoreMachine.Alu.Word

/-- A word with byte `k` replaced by `v`. -/
def storeByte (x : Isa.W) (k : ℕ) (v : BitVec 8) : Isa.W :=
  (if k = 3 then v else byteAt x 3) ++ (if k = 2 then v else byteAt x 2) ++
    (if k = 1 then v else byteAt x 1) ++ (if k = 0 then v else byteAt x 0)

/-- A word with bytes `k` and `k + 1` replaced by the low and the high byte of `v`. -/
def storeHalf (x : Isa.W) (k : ℕ) (v : BitVec 16) : Isa.W :=
  storeByte (storeByte x k (v.extractLsb' 0 8)) (k + 1) (v.extractLsb' 8 8)

theorem storeByte_nat (x : Isa.W) (k : ℕ) (v : BitVec 8) :
    (storeByte x k v).toNat = (if k = 0 then v else byteAt x 0).toNat + 256 *
      ((if k = 1 then v else byteAt x 1).toNat + 256 * ((if k = 2 then v else byteAt x 2).toNat +
        256 * (if k = 3 then v else byteAt x 3).toNat)) := by
  simp only [storeByte, glue]

/-- A byte store changes the addressed byte only. -/
theorem byteAt_storeByte (j : ℕ) (u : BitVec 8) (x : Isa.W) (i : ℕ) (hi : i < 4) :
    byteAt (storeByte x j u) i = if j = i then u else byteAt x i := by
  apply BitVec.eq_of_toNat_eq
  have b0 := (if j = 0 then u else byteAt x 0).isLt
  have b1 := (if j = 1 then u else byteAt x 1).isLt
  have b2 := (if j = 2 then u else byteAt x 2).isLt
  have b3 := (if j = 3 then u else byteAt x 3).isLt
  rw [byteAt, BitVec.extractLsb'_toNat, storeByte_nat, Nat.shiftRight_eq_div_pow]
  interval_cases i <;> omega

/-- The written word of a byte store. -/
theorem stored_byte {f1 f2 f3 m0 m1 m2 m3 a n0 n1 n2 n3 : F} {k : ℕ} {v : BitVec 8} (hk : k < 4)
    (h0 : m0.val ≤ 255) (h1 : m1.val ≤ 255) (h2 : m2.val ≤ 255) (h3 : m3.val ≤ 255)
    (ha : a.val ≤ 255) (hv : a.val = v.toNat)
    (hf : f1 = (if k = 1 then 1 else 0) ∧ f2 = (if k = 2 then 1 else 0) ∧
      f3 = (if k = 3 then 1 else 0))
    (e0 : n0 - (a * (1 - f1 - f2 - f3) + (1 - (1 - f1 - f2 - f3)) * m0) = 0)
    (e1 : n1 - (a * f1 + (1 - f1) * m1) = 0) (e2 : n2 - (a * f2 + (1 - f2) * m2) = 0)
    (e3 : n3 - (a * f3 + (1 - f3) * m3) = 0) :
    Encodes [n0,n1,n2,n3] (storeByte (toWord [m0,m1,m2,m3]) k v) := by
  obtain ⟨rfl, rfl, rfl⟩ := hf
  obtain ⟨p0, p1, p2, p3⟩ := byteAt_word h0 h1 h2 h3
  interval_cases k <;>
    (obtain rfl : n0 = _ := by simpa [sub_eq_zero] using e0
     obtain rfl : n1 = _ := by simpa [sub_eq_zero] using e1
     obtain rfl : n2 = _ := by simpa [sub_eq_zero] using e2
     obtain rfl : n3 = _ := by simpa [sub_eq_zero] using e3
     refine encodes_nat (by assumption) (by assumption) (by assumption) (by assumption) ?_
     simp [storeByte_nat, p0, p1, p2, p3, num, hv])

/-- The written word of a half store. Odd addresses have no row. -/
theorem stored_half {f1 f2 f3 m0 m1 m2 m3 a0 a1 n0 n1 n2 n3 : F} {k : ℕ} {v : BitVec 16}
    (hk : k < 4) (h0 : m0.val ≤ 255) (h1 : m1.val ≤ 255) (h2 : m2.val ≤ 255) (h3 : m3.val ≤ 255)
    (ha0 : a0.val ≤ 255) (ha1 : a1.val ≤ 255) (hv : v.toNat = a0.val + 256 * a1.val)
    (hf : f1 = (if k = 1 then 1 else 0) ∧ f2 = (if k = 2 then 1 else 0) ∧
      f3 = (if k = 3 then 1 else 0))
    (even : f1 + f3 = 0)
    (e0 : n0 - (a0 * (1 - f1 - f2 - f3) + (1 - (1 - f1 - f2 - f3)) * m0) = 0)
    (e1 : n1 - (a1 * (1 - f1 - f2 - f3) + (1 - (1 - f1 - f2 - f3)) * m1) = 0)
    (e2 : n2 - (a0 * f2 + (1 - f2) * m2) = 0) (e3 : n3 - (a1 * f2 + (1 - f2) * m3) = 0) :
    k % 2 = 0 ∧ Encodes [n0,n1,n2,n3] (storeHalf (toWord [m0,m1,m2,m3]) k v) := by
  obtain ⟨rfl, rfl, rfl⟩ := hf
  obtain ⟨p0, p1, p2, p3⟩ := byteAt_word h0 h1 h2 h3
  have lo : (v.extractLsb' 0 8).toNat = a0.val := by
    rw [BitVec.extractLsb'_toNat, hv, Nat.shiftRight_zero]
    omega
  have hi : (v.extractLsb' 8 8).toNat = a1.val := by
    rw [BitVec.extractLsb'_toNat, hv, Nat.shiftRight_eq_div_pow]
    omega
  interval_cases k
  · obtain rfl : n0 = _ := by simpa [sub_eq_zero] using e0
    obtain rfl : n1 = _ := by simpa [sub_eq_zero] using e1
    obtain rfl : n2 = _ := by simpa [sub_eq_zero] using e2
    obtain rfl : n3 = _ := by simpa [sub_eq_zero] using e3
    refine ⟨rfl, encodes_nat ha0 ha1 h2 h3 ?_⟩
    simp [storeHalf, storeByte_nat, byteAt_storeByte, p2, p3, num, lo, hi]
  · exact absurd even (by decide)
  · obtain rfl : n0 = _ := by simpa [sub_eq_zero] using e0
    obtain rfl : n1 = _ := by simpa [sub_eq_zero] using e1
    obtain rfl : n2 = _ := by simpa [sub_eq_zero] using e2
    obtain rfl : n3 = _ := by simpa [sub_eq_zero] using e3
    refine ⟨rfl, encodes_nat h0 h1 ha0 ha1 ?_⟩
    simp [storeHalf, storeByte_nat, byteAt_storeByte, p0, p1, num, lo, hi]
  · exact absurd even (by decide)

section
open Chips.StoreWord.StoreWord_is_sw

/-- An SW row has an aligned address and writes the source register to the memory word. The
registers keep their values. -/
theorem sw_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 = 0 ∧
    Encodes (out_mem_write_0_val w) (toWord (in_mem_read_2_val w)) ∧
    out_mem_write_2_val w = in_mem_read_2_val w ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.StoreWord.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v341
  have kept : out_mem_write_2_val w = in_mem_read_2_val w := by
    simp only [out_mem_write_2_val, in_mem_read_2_val]
    rw [show w.v14 = w.v10 from sub_eq_zero.mp fact!, show w.v15 = w.v11 from sub_eq_zero.mp fact!,
      show w.v16 = w.v12 from sub_eq_zero.mp fact!, show w.v17 = w.v13 from sub_eq_zero.mp fact!]
  refine ⟨acc, ?_, encodes_limbs fact! fact! fact! fact! rfl, ?_, ?_, rfl⟩
  · rw [show w.v30 = 0 from fact!] at low
    exact low.symm
  · exact kept
  · change w.v344 = w.v341
    rw [sub_eq_zero.mp (show w.v344 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v341 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
end

section
open Chips.StoreWord.StoreWord_is_sc

/-- An SC row stores like SW and then writes one to the source register, or zero for register
zero. -/
theorem sc_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 = 0 ∧
    Encodes (out_mem_write_0_val w) (toWord (in_mem_read_2_val w)) ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then 1 else 0) ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.StoreWord.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v346
  refine ⟨acc, ?_, encodes_limbs fact! fact! fact! fact! rfl, ?_, ?_, rfl⟩
  · rw [show w.v30 = 0 from fact!] at low
    exact low.symm
  · refine gated_word (z := w.v9) fact! fact! fact! fact! fun hz => ?_
    change w.v9 = 0 at hz
    have e {x : F} (h : (1 - w.v9) * x = 0) : x = 0 := by
      rw [hz] at h
      linear_combination h
    rw [show w.v14 = 1 from sub_eq_zero.mp (e fact!), e (x := w.v15) fact!, e (x := w.v16) fact!,
      e (x := w.v17) fact!]
    exact encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)
  · change w.v349 = w.v346
    rw [sub_eq_zero.mp (show w.v349 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v346 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
end

section
open Chips.StoreNarrow.StoreNarrow_is_sb

/-- An SB row replaces the addressed byte of the memory word by the low byte of the source
register. The registers keep their values. -/
theorem sb_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    Encodes (out_mem_write_0_val w) (storeByte (toWord (in_mem_read_0_val w))
      ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)
      (byteAt (toWord (in_mem_read_2_val w)) 0)) ∧
    out_mem_write_2_val w = in_mem_read_2_val w ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.StoreNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v355
  have kept : out_mem_write_2_val w = in_mem_read_2_val w := by
    simp only [out_mem_write_2_val, in_mem_read_2_val]
    rw [show w.v14 = w.v10 from sub_eq_zero.mp fact!, show w.v15 = w.v11 from sub_eq_zero.mp fact!,
      show w.v16 = w.v12 from sub_eq_zero.mp fact!, show w.v17 = w.v13 from sub_eq_zero.mp fact!]
  have lt : (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  have flags := offset_flags (f1 := w.v49) (f2 := w.v50) (f3 := w.v51) low lt fact! fact! fact!
    fact!
  have a0 : w.v14 = w.v10 := sub_eq_zero.mp fact!
  have a1 : w.v15 = w.v11 := sub_eq_zero.mp fact!
  have stored := stored_byte (a := w.v14) (n0 := w.v38) (n1 := w.v39) (n2 := w.v40) (n3 := w.v41)
    (m0 := w.v34) (m1 := w.v35) (m2 := w.v36) (m3 := w.v37)
    (v := byteAt (toWord [w.v10, w.v11, w.v12, w.v13]) 0) lt fact! fact! fact! fact! (a0 ▸ fact!)
    (by rw [a0]; exact (byteAt_word fact! fact! fact! fact!).1.symm) flags fact! fact! fact! fact!
  refine ⟨acc, stored, kept, ?_, rfl⟩
  · change w.v358 = w.v355
    rw [sub_eq_zero.mp (show w.v358 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v355 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
end

section
open Chips.StoreNarrow.StoreNarrow_is_sh

/-- An SH row has an even address. It replaces the addressed half of the memory word by the low
half of the source register. -/
theorem sh_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 % 2 = 0 ∧
    Encodes (out_mem_write_0_val w) (storeHalf (toWord (in_mem_read_0_val w))
      ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)
      (halfAt (toWord (in_mem_read_2_val w)) 0)) ∧
    out_mem_write_2_val w = in_mem_read_2_val w ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.StoreNarrow.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v360
  have kept : out_mem_write_2_val w = in_mem_read_2_val w := by
    simp only [out_mem_write_2_val, in_mem_read_2_val]
    rw [show w.v14 = w.v10 from sub_eq_zero.mp fact!, show w.v15 = w.v11 from sub_eq_zero.mp fact!,
      show w.v16 = w.v12 from sub_eq_zero.mp fact!, show w.v17 = w.v13 from sub_eq_zero.mp fact!]
  have lt : (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  have flags := offset_flags (f1 := w.v49) (f2 := w.v50) (f3 := w.v51) low lt fact! fact! fact!
    fact!
  have a0 : w.v14 = w.v10 := sub_eq_zero.mp fact!
  have a1 : w.v15 = w.v11 := sub_eq_zero.mp fact!
  obtain ⟨even, stored⟩ := stored_half (a0 := w.v14) (a1 := w.v15) (n0 := w.v38) (n1 := w.v39)
    (n2 := w.v40) (n3 := w.v41) (m0 := w.v34) (m1 := w.v35) (m2 := w.v36) (m3 := w.v37)
    (v := halfAt (toWord [w.v10, w.v11, w.v12, w.v13]) 0) lt fact! fact! fact! fact!
    (a0 ▸ fact!) (a1 ▸ fact!) (by rw [a0, a1]; exact (halfAt_word fact! fact! fact! fact!).1)
    flags fact! fact! fact! fact! fact!
  refine ⟨acc, by omega, stored, kept, ?_, rfl⟩
  · change w.v363 = w.v360
    rw [sub_eq_zero.mp (show w.v363 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v360 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
end

end ZirenDet.Bridge.Integer
