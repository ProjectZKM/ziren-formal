import Projects.Ziren.ZkmCoreMachine.Integer.Address
import ZirenDet.Chips.MemoryUnaligned

/-! LWL, LWR, SWL and SWR rows. A row reads the memory word at the aligned address. A load
merges bytes of it into the destination register. A store merges bytes of the source register
into it. The word read is a premise of the memory bus. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu
open private glue from Projects.Ziren.ZkmCoreMachine.Alu.Word

/-- The low `4 - k` bytes of `v` placed at bytes `k` to 3 of `x`. -/
def shiftIn (x v : Isa.W) (k : ℕ) : Isa.W :=
  (if k ≤ 3 then byteAt v (3 - k) else byteAt x 3) ++
    (if k ≤ 2 then byteAt v (2 - k) else byteAt x 2) ++
    (if k ≤ 1 then byteAt v (1 - k) else byteAt x 1) ++
    (if k ≤ 0 then byteAt v 0 else byteAt x 0)

/-- The high `k + 1` bytes of `v` placed at bytes 0 to `k` of `x`. -/
def shiftOut (x v : Isa.W) (k : ℕ) : Isa.W :=
  (if 3 ≤ k then byteAt v (6 - k) else byteAt x 3) ++
    (if 2 ≤ k then byteAt v (5 - k) else byteAt x 2) ++
    (if 1 ≤ k then byteAt v (4 - k) else byteAt x 1) ++ byteAt v (3 - k)

/-- The register written by LWL. -/
theorem left_loaded {z s f1 f2 f3 m0 m1 m2 m3 n0 n1 n2 n3 p0 p1 p2 p3 a0 a1 a2 a3 : F} {k : ℕ}
    (hk : k < 4) (hm0 : m0.val ≤ 255) (hm1 : m1.val ≤ 255) (hm2 : m2.val ≤ 255) (hm3 : m3.val ≤ 255)
    (hp0 : p0.val ≤ 255) (hp1 : p1.val ≤ 255) (hp2 : p2.val ≤ 255) (hp3 : p3.val ≤ 255)
    (hf : f1 = (if k = 1 then 1 else 0) ∧ f2 = (if k = 2 then 1 else 0) ∧
      f3 = (if k = 3 then 1 else 0))
    (hn0 : n0 - m0 = 0) (hn1 : n1 - m1 = 0) (hn2 : n2 - m2 = 0) (hn3 : n3 - m3 = 0)
    (hs : s - (1 - z) = 0) (g0 : z * a0 = 0) (g1 : z * a1 = 0) (g2 : z * a2 = 0)
    (g3 : z * a3 = 0)
    (e0 : s * (a0 - (n0 * f3 + p0 * (1 - f3))) = 0)
    (e1 : s * (a1 - (n1 * f3 + n0 * f2 + p1 * f1 + p1 * (1 - f1 - f2 - f3))) = 0)
    (e2 : s * (a2 - (n2 * f3 + n1 * f2 + n0 * f1 + p2 * (1 - f1 - f2 - f3))) = 0)
    (e3 : s * (a3 - (n3 * f3 + n2 * f2 + n1 * f1 + n0 * (1 - f1 - f2 - f3))) = 0) :
    Encodes [a0,a1,a2,a3]
      (if z = 0 then shiftIn (toWord [p0,p1,p2,p3]) (toWord [m0,m1,m2,m3]) (3 - k) else 0) := by
  refine gated_word g0 g1 g2 g3 fun hz => ?_
  subst hz
  obtain rfl : s = 1 := by linear_combination hs
  obtain rfl : n0 = m0 := sub_eq_zero.mp hn0
  obtain rfl : n1 = m1 := sub_eq_zero.mp hn1
  obtain rfl : n2 = m2 := sub_eq_zero.mp hn2
  obtain rfl : n3 = m3 := sub_eq_zero.mp hn3
  obtain ⟨rfl, rfl, rfl⟩ := hf
  obtain ⟨q0, q1, q2, q3⟩ := byteAt_word hm0 hm1 hm2 hm3
  obtain ⟨r0, r1, r2, r3⟩ := byteAt_word hp0 hp1 hp2 hp3
  interval_cases k <;>
    (obtain rfl : a0 = _ := by simpa [sub_eq_zero] using e0
     obtain rfl : a1 = _ := by simpa [sub_eq_zero] using e1
     obtain rfl : a2 = _ := by simpa [sub_eq_zero] using e2
     obtain rfl : a3 = _ := by simpa [sub_eq_zero] using e3
     refine encodes_nat (by assumption) (by assumption) (by assumption) (by assumption) ?_
     simp [shiftIn, -BitVec.toNat_append, glue, q0, q1, q2, q3, r0, r1, r2, num])

/-- The register written by LWR. -/
theorem right_loaded {z s f1 f2 f3 m0 m1 m2 m3 n0 n1 n2 n3 p0 p1 p2 p3 a0 a1 a2 a3 : F} {k : ℕ}
    (hk : k < 4) (hm0 : m0.val ≤ 255) (hm1 : m1.val ≤ 255) (hm2 : m2.val ≤ 255) (hm3 : m3.val ≤ 255)
    (hp0 : p0.val ≤ 255) (hp1 : p1.val ≤ 255) (hp2 : p2.val ≤ 255) (hp3 : p3.val ≤ 255)
    (hf : f1 = (if k = 1 then 1 else 0) ∧ f2 = (if k = 2 then 1 else 0) ∧
      f3 = (if k = 3 then 1 else 0))
    (hn0 : n0 - m0 = 0) (hn1 : n1 - m1 = 0) (hn2 : n2 - m2 = 0) (hn3 : n3 - m3 = 0)
    (hs : s - (1 - z) = 0) (g0 : z * a0 = 0) (g1 : z * a1 = 0) (g2 : z * a2 = 0)
    (g3 : z * a3 = 0)
    (e0 : s * (a0 - (n0 * (1 - f1 - f2 - f3) + n1 * f1 + n2 * f2 + n3 * f3)) = 0)
    (e1 : s * (a1 - (n1 * (1 - f1 - f2 - f3) + n2 * f1 + n3 * f2 + p1 * f3)) = 0)
    (e2 : s * (a2 - (n2 * (1 - f1 - f2 - f3) + n3 * f1 + p2 * (1 - f1 - (1 - f1 - f2 - f3)))) = 0)
    (e3 : s * (a3 - (n3 * (1 - f1 - f2 - f3) + p3 * (1 - (1 - f1 - f2 - f3)))) = 0) :
    Encodes [a0,a1,a2,a3]
      (if z = 0 then shiftOut (toWord [p0,p1,p2,p3]) (toWord [m0,m1,m2,m3]) (3 - k) else 0) := by
  refine gated_word g0 g1 g2 g3 fun hz => ?_
  subst hz
  obtain rfl : s = 1 := by linear_combination hs
  obtain rfl : n0 = m0 := sub_eq_zero.mp hn0
  obtain rfl : n1 = m1 := sub_eq_zero.mp hn1
  obtain rfl : n2 = m2 := sub_eq_zero.mp hn2
  obtain rfl : n3 = m3 := sub_eq_zero.mp hn3
  obtain ⟨rfl, rfl, rfl⟩ := hf
  obtain ⟨q0, q1, q2, q3⟩ := byteAt_word hm0 hm1 hm2 hm3
  obtain ⟨r0, r1, r2, r3⟩ := byteAt_word hp0 hp1 hp2 hp3
  interval_cases k <;>
    (obtain rfl : a0 = _ := by simpa [sub_eq_zero] using e0
     obtain rfl : a1 = _ := by simpa [sub_eq_zero] using e1
     obtain rfl : a2 = _ := by simpa [sub_eq_zero] using e2
     obtain rfl : a3 = _ := by simpa [sub_eq_zero] using e3
     refine encodes_nat (by assumption) (by assumption) (by assumption) (by assumption) ?_
     simp [shiftOut, -BitVec.toNat_append, glue, q0, q1, q2, q3, r1, r2, r3, num])

/-- The memory word written by SWL. -/
theorem left_stored {f1 f2 f3 m0 m1 m2 m3 n0 n1 n2 n3 p0 p1 p2 p3 a0 a1 a2 a3 : F} {k : ℕ}
    (hk : k < 4) (hm0 : m0.val ≤ 255) (hm1 : m1.val ≤ 255) (hm2 : m2.val ≤ 255) (hm3 : m3.val ≤ 255)
    (hp0 : p0.val ≤ 255) (hp1 : p1.val ≤ 255) (hp2 : p2.val ≤ 255) (hp3 : p3.val ≤ 255)
    (hf : f1 = (if k = 1 then 1 else 0) ∧ f2 = (if k = 2 then 1 else 0) ∧
      f3 = (if k = 3 then 1 else 0))
    (ha0 : a0 - p0 = 0) (ha1 : a1 - p1 = 0) (ha2 : a2 - p2 = 0) (ha3 : a3 - p3 = 0)
    (e0 : n0 - (a3 * (1 - f1 - f2 - f3) + a2 * f1 + a1 * f2 + a0 * f3) = 0)
    (e1 : n1 - (m1 * (1 - f1 - f2 - f3) + a3 * f1 + a2 * f2 + a1 * f3) = 0)
    (e2 : n2 - (m2 * ((1 - f1 - f2 - f3) + f1) + a3 * f2 + a2 * f3) = 0)
    (e3 : n3 - (m3 * (1 - f3) + a3 * f3) = 0) :
    Encodes [n0,n1,n2,n3] (shiftOut (toWord [m0,m1,m2,m3]) (toWord [p0,p1,p2,p3]) k) := by
  obtain rfl : a0 = p0 := sub_eq_zero.mp ha0
  obtain rfl : a1 = p1 := sub_eq_zero.mp ha1
  obtain rfl : a2 = p2 := sub_eq_zero.mp ha2
  obtain rfl : a3 = p3 := sub_eq_zero.mp ha3
  obtain ⟨rfl, rfl, rfl⟩ := hf
  obtain ⟨q0, q1, q2, q3⟩ := byteAt_word hm0 hm1 hm2 hm3
  obtain ⟨r0, r1, r2, r3⟩ := byteAt_word ‹a0.val ≤ 255› ‹a1.val ≤ 255› ‹a2.val ≤ 255›
    ‹a3.val ≤ 255›
  interval_cases k <;>
    (obtain rfl : n0 = _ := by simpa [sub_eq_zero] using e0
     obtain rfl : n1 = _ := by simpa [sub_eq_zero] using e1
     obtain rfl : n2 = _ := by simpa [sub_eq_zero] using e2
     obtain rfl : n3 = _ := by simpa [sub_eq_zero] using e3
     refine encodes_nat (by assumption) (by assumption) (by assumption) (by assumption) ?_
     simp [shiftOut, -BitVec.toNat_append, glue, q1, q2, q3, r0, r1, r2, r3, num])

/-- The memory word written by SWR. -/
theorem right_stored {f1 f2 f3 m0 m1 m2 m3 n0 n1 n2 n3 p0 p1 p2 p3 a0 a1 a2 a3 : F} {k : ℕ}
    (hk : k < 4) (hm0 : m0.val ≤ 255) (hm1 : m1.val ≤ 255) (hm2 : m2.val ≤ 255) (hm3 : m3.val ≤ 255)
    (hp0 : p0.val ≤ 255) (hp1 : p1.val ≤ 255) (hp2 : p2.val ≤ 255) (hp3 : p3.val ≤ 255)
    (hf : f1 = (if k = 1 then 1 else 0) ∧ f2 = (if k = 2 then 1 else 0) ∧
      f3 = (if k = 3 then 1 else 0))
    (ha0 : a0 - p0 = 0) (ha1 : a1 - p1 = 0) (ha2 : a2 - p2 = 0) (ha3 : a3 - p3 = 0)
    (e0 : n0 - (a0 * (1 - f1 - f2 - f3) + m0 * (1 - (1 - f1 - f2 - f3))) = 0)
    (e1 : n1 - (a1 * (1 - f1 - f2 - f3) + a0 * f1 + m1 * (f2 + f3)) = 0)
    (e2 : n2 - (a2 * (1 - f1 - f2 - f3) + a1 * f1 + a0 * f2 + m2 * f3) = 0)
    (e3 : n3 - (a3 * (1 - f1 - f2 - f3) + a2 * f1 + a1 * f2 + a0 * f3) = 0) :
    Encodes [n0,n1,n2,n3] (shiftIn (toWord [m0,m1,m2,m3]) (toWord [p0,p1,p2,p3]) k) := by
  obtain rfl : a0 = p0 := sub_eq_zero.mp ha0
  obtain rfl : a1 = p1 := sub_eq_zero.mp ha1
  obtain rfl : a2 = p2 := sub_eq_zero.mp ha2
  obtain rfl : a3 = p3 := sub_eq_zero.mp ha3
  obtain ⟨rfl, rfl, rfl⟩ := hf
  obtain ⟨q0, q1, q2, q3⟩ := byteAt_word hm0 hm1 hm2 hm3
  obtain ⟨r0, r1, r2, r3⟩ := byteAt_word ‹a0.val ≤ 255› ‹a1.val ≤ 255› ‹a2.val ≤ 255›
    ‹a3.val ≤ 255›
  interval_cases k <;>
    (obtain rfl : n0 = _ := by simpa [sub_eq_zero] using e0
     obtain rfl : n1 = _ := by simpa [sub_eq_zero] using e1
     obtain rfl : n2 = _ := by simpa [sub_eq_zero] using e2
     obtain rfl : n3 = _ := by simpa [sub_eq_zero] using e3
     refine encodes_nat (by assumption) (by assumption) (by assumption) (by assumption) ?_
     simp [shiftIn, -BitVec.toNat_append, glue, q0, q1, q2, r0, r1, r2, r3, num])

section
open Chips.MemoryUnaligned.MemoryUnaligned_is_lwl

/-- An LWL row writes the memory bytes from the aligned address up to the addressed byte to
the high bytes of the destination register and keeps its other bytes. Register zero receives
zero. The memory word and the base register are kept. -/
theorem lwl_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      shiftIn (toWord (in_mem_read_2_val w)) (toWord (in_mem_read_0_val w))
        (3 - (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)
      else 0) ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_0_val w ∧ out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v363
  have lt : (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  have flags := offset_flags (f1 := w.v51) (f2 := w.v52) (f3 := w.v53) low lt fact! fact! fact!
    fact!
  have bus : out_mem_write_0_addr w = in_mem_read_0_addr w := by
    change w.v366 = w.v363
    rw [sub_eq_zero.mp (show w.v366 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v363 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
  have value := left_loaded (z := w.v9) (s := w.v54) (m0 := w.v34) (m1 := w.v35) (m2 := w.v36)
    (m3 := w.v37) (n0 := w.v38) (n1 := w.v39) (n2 := w.v40) (n3 := w.v41) (p0 := w.v10)
    (p1 := w.v11) (p2 := w.v12) (p3 := w.v13) (a0 := w.v14) (a1 := w.v15) (a2 := w.v16)
    (a3 := w.v17) lt fact! fact! fact! fact! fact! fact! fact! fact! flags fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact!
  refine ⟨acc, value, bus, ?_, rfl⟩
  simp only [out_mem_write_0_val, in_mem_read_0_val]
  rw [show w.v38 = w.v34 from sub_eq_zero.mp fact!, show w.v39 = w.v35 from sub_eq_zero.mp fact!,
    show w.v40 = w.v36 from sub_eq_zero.mp fact!, show w.v41 = w.v37 from sub_eq_zero.mp fact!]
end

section
open Chips.MemoryUnaligned.MemoryUnaligned_is_lwr

/-- An LWR row writes the memory bytes from the addressed byte to the end of the word to the
low bytes of the destination register and keeps its other bytes. Register zero receives zero. -/
theorem lwr_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      shiftOut (toWord (in_mem_read_2_val w)) (toWord (in_mem_read_0_val w))
        (3 - (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)
      else 0) ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_0_val w = in_mem_read_0_val w ∧ out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v368
  have lt : (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  have flags := offset_flags (f1 := w.v51) (f2 := w.v52) (f3 := w.v53) low lt fact! fact! fact!
    fact!
  have bus : out_mem_write_0_addr w = in_mem_read_0_addr w := by
    change w.v371 = w.v368
    rw [sub_eq_zero.mp (show w.v371 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v368 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
  have value := right_loaded (z := w.v9) (s := w.v55) (m0 := w.v34) (m1 := w.v35) (m2 := w.v36)
    (m3 := w.v37) (n0 := w.v38) (n1 := w.v39) (n2 := w.v40) (n3 := w.v41) (p0 := w.v10)
    (p1 := w.v11) (p2 := w.v12) (p3 := w.v13) (a0 := w.v14) (a1 := w.v15) (a2 := w.v16)
    (a3 := w.v17) lt fact! fact! fact! fact! fact! fact! fact! fact! flags fact! fact! fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact!
  refine ⟨acc, value, bus, ?_, rfl⟩
  simp only [out_mem_write_0_val, in_mem_read_0_val]
  rw [show w.v38 = w.v34 from sub_eq_zero.mp fact!, show w.v39 = w.v35 from sub_eq_zero.mp fact!,
    show w.v40 = w.v36 from sub_eq_zero.mp fact!, show w.v41 = w.v37 from sub_eq_zero.mp fact!]
end

section
open Chips.MemoryUnaligned.MemoryUnaligned_is_swl

/-- An SWL row writes the high bytes of the source register to the memory bytes from the
aligned address up to the addressed byte. The registers keep their values. -/
theorem swl_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    Encodes (out_mem_write_0_val w) (shiftOut (toWord (in_mem_read_0_val w))
      (toWord (in_mem_read_2_val w))
      ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)) ∧
    out_mem_write_2_val w = in_mem_read_2_val w ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v373
  have lt : (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  have flags := offset_flags (f1 := w.v51) (f2 := w.v52) (f3 := w.v53) low lt fact! fact! fact!
    fact!
  have bus : out_mem_write_0_addr w = in_mem_read_0_addr w := by
    change w.v376 = w.v373
    rw [sub_eq_zero.mp (show w.v376 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v373 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
  have value := left_stored (m0 := w.v34) (m1 := w.v35) (m2 := w.v36) (m3 := w.v37) (n0 := w.v38)
    (n1 := w.v39) (n2 := w.v40) (n3 := w.v41) (p0 := w.v10) (p1 := w.v11) (p2 := w.v12)
    (p3 := w.v13) (a0 := w.v14) (a1 := w.v15) (a2 := w.v16) (a3 := w.v17) lt fact! fact! fact!
    fact! fact! fact! fact! fact! flags fact! fact! fact! fact! fact! fact! fact! fact!
  refine ⟨acc, value, ?_, bus, rfl⟩
  simp only [out_mem_write_2_val, in_mem_read_2_val]
  rw [show w.v14 = w.v10 from sub_eq_zero.mp fact!, show w.v15 = w.v11 from sub_eq_zero.mp fact!,
    show w.v16 = w.v12 from sub_eq_zero.mp fact!, show w.v17 = w.v13 from sub_eq_zero.mp fact!]
end

section
open Chips.MemoryUnaligned.MemoryUnaligned_is_swr

/-- An SWR row writes the low bytes of the source register to the memory bytes from the
addressed byte to the end of the word. The registers keep their values. -/
theorem swr_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Accesses (toWord (in_mem_read_1_val w)) (toWord (in_program_op_c w)) (in_mem_read_0_addr w) ∧
    Encodes (out_mem_write_0_val w) (shiftIn (toWord (in_mem_read_0_val w))
      (toWord (in_mem_read_2_val w))
      ((toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4)) ∧
    out_mem_write_2_val w = in_mem_read_2_val w ∧
    out_mem_write_0_addr w = in_mem_read_0_addr w ∧
    out_mem_write_1_val w = in_mem_read_1_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1, Chips.MemoryUnaligned.byte_and.rel] at hw
  casesm* _ ∧ _
  obtain ⟨acc, low⟩ := address! w w.v378
  have lt : (toWord (in_mem_read_1_val w) + toWord (in_program_op_c w)).toNat % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  have flags := offset_flags (f1 := w.v51) (f2 := w.v52) (f3 := w.v53) low lt fact! fact! fact!
    fact!
  have bus : out_mem_write_0_addr w = in_mem_read_0_addr w := by
    change w.v381 = w.v378
    rw [sub_eq_zero.mp (show w.v381 - (w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 -
      w.v30) = 0 from fact!), sub_eq_zero.mp (show w.v378 - (w.v26 + w.v27 * 256 + w.v28 * 65536 +
      w.v29 * 16777216 - w.v30) = 0 from fact!)]
  have value := right_stored (m0 := w.v34) (m1 := w.v35) (m2 := w.v36) (m3 := w.v37) (n0 := w.v38)
    (n1 := w.v39) (n2 := w.v40) (n3 := w.v41) (p0 := w.v10) (p1 := w.v11) (p2 := w.v12)
    (p3 := w.v13) (a0 := w.v14) (a1 := w.v15) (a2 := w.v16) (a3 := w.v17) lt fact! fact! fact!
    fact! fact! fact! fact! fact! flags fact! fact! fact! fact! fact! fact! fact! fact!
  refine ⟨acc, value, ?_, bus, rfl⟩
  simp only [out_mem_write_2_val, in_mem_read_2_val]
  rw [show w.v14 = w.v10 from sub_eq_zero.mp fact!, show w.v15 = w.v11 from sub_eq_zero.mp fact!,
    show w.v16 = w.v12 from sub_eq_zero.mp fact!, show w.v17 = w.v13 from sub_eq_zero.mp fact!]
end

end ZirenDet.Bridge.Integer
