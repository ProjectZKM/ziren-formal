import Projects.Ziren.ZkmCoreMachine.Integer.Lift
import ZirenDet.Chips.MovCond

/-! MOVN, MOVZ and WSBH rows. The executor names the conditional moves MNE and MEQ. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu
open private glue from Projects.Ziren.ZkmCoreMachine.Alu.Word

/-- One half of a word is zero exactly when its flag is one. -/
theorem half_zero {x y f i : F} (hx : x.val ≤ 255) (hy : y.val ≤ 255)
    (z : f * (x + y * 256) = 0) (e : f - (1 - (x + y * 256) * i) = 0) :
    (f = 1 ∧ x = 0 ∧ y = 0) ∨ (f = 0 ∧ ¬ (x = 0 ∧ y = 0)) := by
  by_cases h : x + y * 256 = 0
  · refine Or.inl ⟨by rw [h] at e; linear_combination e, ?_⟩
    have : (x.val + y.val * 256 : ℤ) = 0 := by
      refine exact ?_ (by omega) (by omega)
      push_cast [ZMod.natCast_zmod_val]
      exact h
    exact ⟨(ZMod.val_eq_zero x).mp (by omega), (ZMod.val_eq_zero y).mp (by omega)⟩
  · refine Or.inr ⟨(mul_eq_zero.mp z).resolve_right h, fun ⟨hx, hy⟩ => h ?_⟩
    rw [hx, hy]
    decide

/-- The product of the two half flags is the zero test of the word. -/
theorem word_zero {x0 x1 x2 x3 f g i j t : F} (h0 : x0.val ≤ 255) (h1 : x1.val ≤ 255)
    (h2 : x2.val ≤ 255) (h3 : x3.val ≤ 255)
    (z : f * (x0 + x1 * 256) = 0) (e : f - (1 - (x0 + x1 * 256) * i) = 0)
    (y : g * (x2 + x3 * 256) = 0) (d : g - (1 - (x2 + x3 * 256) * j) = 0) (ht : t - f * g = 0) :
    t = if toWord [x0,x1,x2,x3] = 0 then 1 else 0 := by
  have word : toWord [x0,x1,x2,x3] = 0 ↔ (x0 = 0 ∧ x1 = 0) ∧ x2 = 0 ∧ x3 = 0 := by
    rw [← BitVec.toNat_inj, toNat_word h0 h1 h2 h3, zero_nat]
    simp only [num, ← ZMod.val_eq_zero]
    omega
  simp only [word]
  rw [sub_eq_zero.mp ht]
  rcases half_zero h0 h1 z e with ⟨rfl, a⟩ | ⟨rfl, a⟩ <;>
    rcases half_zero h2 h3 y d with ⟨rfl, b⟩ | ⟨rfl, b⟩ <;> simp only [a, b] <;> decide

/-- Columns of the zero test. -/
theorem zero_witness (x y : F) :
    ∃ f i : F, f * (x + y * 256) = 0 ∧ f - (1 - (x + y * 256) * i) = 0 := by
  by_cases h : x + y * 256 = 0
  · exact ⟨1, 0, by rw [h, mul_zero], by rw [mul_zero, sub_zero, sub_self]⟩
  · exact ⟨0, (x + y * 256)⁻¹, zero_mul _, by rw [mul_inv_cancel₀ h, sub_self, sub_self]⟩

/-- The result is copied from the operand or from the previous register value. -/
private theorem choose {m z x y p : F} (hz : z = 0) (a : m * ((z - 1) * (x - y)) = 0)
    (b : (1 - m) * (x - p) = 0) (hm : m = 0 ∨ m = 1) : x = if m = 1 then y else p := by
  subst hz
  rcases hm with rfl | rfl
  · rw [ite_eq_right (by decide)]
    linear_combination b
  · rw [ite_eq_left rfl]
    linear_combination -a

section
open Chips.MovCond.MovCond_is_mne

/-- A MOVN row copies its first operand when the second is nonzero and keeps the previous value
otherwise. It writes zero for register zero. -/
theorem movn_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0)
    (ic : in_program_imm_c w = 0) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      if toWord (in_mem_read_1_val w) ≠ 0 then toWord (in_mem_read_0_val w)
        else toWord (in_mem_read_2_val w)
      else 0) := by
  change w.v24 = 0 at ib
  change w.v25 = 0 at ic
  simp only [constraints, constraints_0, constraints_1, ib, ic, sub_zero, mul_one] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v23) fact! fact! fact! fact! fun hz => ?_
  change w.v23 = 0 at hz
  have r0 : in_mem_read_0_val w = [w.v35, w.v36, w.v37, w.v38] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have r1 : in_mem_read_1_val w = [w.v40, w.v41, w.v42, w.v43] := by
    simp only [in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have flag := word_zero (x0 := w.v40) (x1 := w.v41) (x2 := w.v42) (x3 := w.v43) (f := w.v2)
    (g := w.v4) (i := w.v3) (j := w.v5) (t := w.v6) fact! fact! fact! fact! fact! fact! fact!
    fact! fact!
  have moved : w.v7 = if toWord [w.v40, w.v41, w.v42, w.v43] ≠ 0 then 1 else 0 := by
    have e : w.v7 - (1 - w.v6) = 0 := fact!
    rw [flag] at e
    rw [sub_eq_zero.mp e]
    split <;> simp [*]
  have binary : w.v7 = 0 ∨ w.v7 = 1 := by
    rw [moved]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have x0 := choose (m := w.v7) (z := w.v23) (x := w.v30) (y := w.v35) (p := w.v26) hz fact! fact!
    binary
  have x1 := choose (m := w.v7) (z := w.v23) (x := w.v31) (y := w.v36) (p := w.v27) hz fact! fact!
    binary
  have x2 := choose (m := w.v7) (z := w.v23) (x := w.v32) (y := w.v37) (p := w.v28) hz fact! fact!
    binary
  have x3 := choose (m := w.v7) (z := w.v23) (x := w.v33) (y := w.v38) (p := w.v29) hz fact! fact!
    binary
  refine encodes_limbs fact! fact! fact! fact! ?_
  rw [r0, r1, x0, x1, x2, x3, moved]
  by_cases h : toWord [w.v40, w.v41, w.v42, w.v43] ≠ 0
  · simp only [h, ne_eq, not_false_eq_true, ite_true]
  · simp only [h, ite_false, zero_ne_one]
    rfl
end

section
open Chips.MovCond.MovCond_is_meq

/-- A MOVZ row copies its first operand when the second is zero and keeps the previous value
otherwise. It writes zero for register zero. -/
theorem movz_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0)
    (ic : in_program_imm_c w = 0) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      if toWord (in_mem_read_1_val w) = 0 then toWord (in_mem_read_0_val w)
        else toWord (in_mem_read_2_val w)
      else 0) := by
  change w.v24 = 0 at ib
  change w.v25 = 0 at ic
  simp only [constraints, constraints_0, constraints_1, ib, ic, sub_zero, mul_one] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v23) fact! fact! fact! fact! fun hz => ?_
  change w.v23 = 0 at hz
  have r0 : in_mem_read_0_val w = [w.v35, w.v36, w.v37, w.v38] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have r1 : in_mem_read_1_val w = [w.v40, w.v41, w.v42, w.v43] := by
    simp only [in_mem_read_1_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have flag := word_zero (x0 := w.v40) (x1 := w.v41) (x2 := w.v42) (x3 := w.v43) (f := w.v2)
    (g := w.v4) (i := w.v3) (j := w.v5) (t := w.v6) fact! fact! fact! fact! fact! fact! fact!
    fact! fact!
  have moved : w.v7 = if toWord [w.v40, w.v41, w.v42, w.v43] = 0 then 1 else 0 := by
    have e : w.v7 - w.v6 = 0 := fact!
    rw [flag] at e
    rw [sub_eq_zero.mp e]
  have binary : w.v7 = 0 ∨ w.v7 = 1 := by
    rw [moved]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have x0 := choose (m := w.v7) (z := w.v23) (x := w.v30) (y := w.v35) (p := w.v26) hz fact! fact!
    binary
  have x1 := choose (m := w.v7) (z := w.v23) (x := w.v31) (y := w.v36) (p := w.v27) hz fact! fact!
    binary
  have x2 := choose (m := w.v7) (z := w.v23) (x := w.v32) (y := w.v37) (p := w.v28) hz fact! fact!
    binary
  have x3 := choose (m := w.v7) (z := w.v23) (x := w.v33) (y := w.v38) (p := w.v29) hz fact! fact!
    binary
  refine encodes_limbs fact! fact! fact! fact! ?_
  rw [r0, r1, x0, x1, x2, x3, moved]
  by_cases h : toWord [w.v40, w.v41, w.v42, w.v43] = 0
  · simp only [h, ite_true]
  · simp only [h, ite_false, zero_ne_one]
    rfl
end

/-- Columns of the selected result. -/
private theorem select_witness (m : F) {x0 x1 x2 x3 p0 p1 p2 p3 : F} {b p : Isa.W}
    (hb : Encodes [x0,x1,x2,x3] b) (hq : Encodes [p0,p1,p2,p3] p) (zero : Bool)
    (hp : zero = true → p = 0) (hm : m = 0 ∨ m = 1) :
    ∃ r0 r1 r2 r3 : F, r0.val ≤ 255 ∧ r1.val ≤ 255 ∧ r2.val ≤ 255 ∧ r3.val ≤ 255 ∧
      flag zero * r0 = 0 ∧ flag zero * r1 = 0 ∧ flag zero * r2 = 0 ∧ flag zero * r3 = 0 ∧
      m * ((flag zero - 1) * (r0 - x0)) = 0 ∧ m * ((flag zero - 1) * (r1 - x1)) = 0 ∧
      m * ((flag zero - 1) * (r2 - x2)) = 0 ∧ m * ((flag zero - 1) * (r3 - x3)) = 0 ∧
      (1 - m) * (r0 - p0) = 0 ∧ (1 - m) * (r1 - p1) = 0 ∧ (1 - m) * (r2 - p2) = 0 ∧
      (1 - m) * (r3 - p3) = 0 := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hp0, hp1, hp2, hp3⟩ := bounds hq
  cases zero
  · rcases hm with rfl | rfl
    · exact ⟨p0, p1, p2, p3, by simp [flag, *]⟩
    · exact ⟨x0, x1, x2, x3, by simp [flag, *]⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs (hp rfl ▸ hq)
    exact ⟨0, 0, 0, 0, by simp [flag]⟩

section
open Chips.MovCond.MovCond_is_mne

/-- All operands and previous values have a satisfying MOVN row. Register zero holds zero. -/
theorem movn_exists (b c p : Isa.W) (zero : Bool) (hp : zero = true → p = 0) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (in_mem_read_1_val w) c ∧ Encodes (in_mem_read_2_val w) p ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else if c ≠ 0 then b else p) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, hc⟩ := limbs c
  obtain ⟨p0, p1, p2, p3, hq⟩ := limbs p
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hc
  obtain ⟨hp0, hp1, hp2, hp3⟩ := bounds hq
  obtain ⟨f, i, hf, hi⟩ := zero_witness y0 y1
  obtain ⟨g, j, hg, hj⟩ := zero_witness y2 y3
  have flag := word_zero hy0 hy1 hy2 hy3 hf hi hg hj (sub_self (f * g))
  obtain ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3, h⟩ := select_witness (1 - f * g) hb hq zero hp
    (by rw [flag]; split <;> decide)
  casesm* _ ∧ _
  have row : ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = Alu.flag zero ∧ in_mem_read_0_val w = [x0, x1, x2, x3] ∧
      in_mem_read_1_val w = [y0, y1, y2, y3] ∧ in_mem_read_2_val w = [p0, p1, p2, p3] := by
    refine ⟨
      { v0 := 0, v1 := 4, v2 := f, v3 := i, v4 := g, v5 := j, v6 := f * g, v7 := 1 - f * g,
        v11 := 0, v12 := 0, v13 := 0, v14 := 1, v15 := 2, v16 := 0, v17 := 0, v18 := 0, v19 := 3,
        v20 := 0, v21 := 0, v22 := 0, v23 := Alu.flag zero, v24 := 0, v25 := 0, v26 := p0, v27 :=
          p1,
        v28 := p2, v29 := p3, v30 := r0, v31 := r1, v32 := r2, v33 := r3, v34 := 0, v35 := x0,
        v36 := x1, v37 := x2, v38 := x3, v39 := 0, v40 := y0, v41 := y1, v42 := y2, v43 := y3,
        v44 := 0, v341 := 2, v342 := x0, v343 := x1, v344 := x2, v345 := x3, v346 := 3,
        v347 := y0, v348 := y1, v349 := y2, v350 := y3, v351 := 5, v352 := 8, v353 := 2,
        v354 := x0, v355 := x1, v356 := x2, v357 := x3, v358 := 3, v359 := y0, v360 := y1,
        v361 := y2, v362 := y3, v363 := 0 }, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, sub_zero, mul_one, zero_mul, sub_self]
    repeat' apply And.intro
    all_goals first | with_reducible assumption | rfl | decide
  obtain ⟨w, hw, ib, ic, hz, eb, ec, ep⟩ := row
  have h := movn_computes w hw ib ic
  rw [eb, ec, ep, hb.2, hc.2, hq.2, hz] at h
  refine ⟨w, hw, ib, ic, hz, eb ▸ hb, ec ▸ hc, ep ▸ hq, ?_⟩
  cases zero <;> exact h
end

section
open Chips.MovCond.MovCond_is_meq

/-- All operands and previous values have a satisfying MOVZ row. Register zero holds zero. -/
theorem movz_exists (b c p : Isa.W) (zero : Bool) (hp : zero = true → p = 0) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (in_mem_read_1_val w) c ∧ Encodes (in_mem_read_2_val w) p ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else if c = 0 then b else p) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, hc⟩ := limbs c
  obtain ⟨p0, p1, p2, p3, hq⟩ := limbs p
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hc
  obtain ⟨hp0, hp1, hp2, hp3⟩ := bounds hq
  obtain ⟨f, i, hf, hi⟩ := zero_witness y0 y1
  obtain ⟨g, j, hg, hj⟩ := zero_witness y2 y3
  have flag := word_zero hy0 hy1 hy2 hy3 hf hi hg hj (sub_self (f * g))
  obtain ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3, h⟩ := select_witness (f * g) hb hq zero hp
    (by rw [flag]; split <;> decide)
  casesm* _ ∧ _
  have row : ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 0 ∧
      in_program_op_a_0 w = Alu.flag zero ∧ in_mem_read_0_val w = [x0, x1, x2, x3] ∧
      in_mem_read_1_val w = [y0, y1, y2, y3] ∧ in_mem_read_2_val w = [p0, p1, p2, p3] := by
    refine ⟨
      { v0 := 0, v1 := 4, v2 := f, v3 := i, v4 := g, v5 := j, v6 := f * g, v7 := f * g, v11 := 0,
        v12 := 0, v13 := 0, v14 := 1, v15 := 2, v16 := 0, v17 := 0, v18 := 0, v19 := 3, v20 := 0,
        v21 := 0, v22 := 0, v23 := Alu.flag zero, v24 := 0, v25 := 0, v26 := p0, v27 := p1, v28 :=
          p2,
        v29 := p3, v30 := r0, v31 := r1, v32 := r2, v33 := r3, v34 := 0, v35 := x0, v36 := x1,
        v37 := x2, v38 := x3, v39 := 0, v40 := y0, v41 := y1, v42 := y2, v43 := y3, v44 := 0,
        v364 := 2, v365 := x0, v366 := x1, v367 := x2, v368 := x3, v369 := 3, v370 := y0,
        v371 := y1, v372 := y2, v373 := y3, v374 := 5, v375 := 8, v376 := 2, v377 := x0,
        v378 := x1, v379 := x2, v380 := x3, v381 := 3, v382 := y0, v383 := y1, v384 := y2,
        v385 := y3, v386 := 0 }, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, sub_zero, mul_one, zero_mul, sub_self]
    repeat' apply And.intro
    all_goals first | with_reducible assumption | rfl | decide
  obtain ⟨w, hw, ib, ic, hz, eb, ec, ep⟩ := row
  have h := movz_computes w hw ib ic
  rw [eb, ec, ep, hb.2, hc.2, hq.2, hz] at h
  refine ⟨w, hw, ib, ic, hz, eb ▸ hb, ec ▸ hc, ep ▸ hq, ?_⟩
  cases zero <;> exact h
end

/-- Swapping the bytes of both halves reorders the limbs. -/
theorem swapped {x0 x1 x2 x3 : F} (h0 : x0.val ≤ 255) (h1 : x1.val ≤ 255) (h2 : x2.val ≤ 255)
    (h3 : x3.val ≤ 255) :
    Encodes [x1,x0,x3,x2] (Isa.alu Isa.Opc.WSBH (toWord [x0,x1,x2,x3]) 0) := by
  refine encodes_limbs h1 h0 h3 h2 (BitVec.eq_of_toNat_eq ?_)
  have e : ∀ b : Isa.W, Isa.alu Isa.Opc.WSBH b 0 = (b.extractLsb' 16 8) ++ (b.extractLsb' 24 8) ++
      (b.extractLsb' 0 8) ++ (b.extractLsb' 8 8) := fun _ => rfl
  rw [e, toNat_word h1 h0 h3 h2, glue, glue, glue]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, toNat_word h0 h1 h2 h3, num]
  omega

section
open Chips.MovCond.MovCond_is_wsbh

/-- A WSBH row swaps the bytes of each half of its operand, or writes zero for register zero. -/
theorem wsbh_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0) :
    Encodes (out_mem_write_2_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.WSBH (toWord (in_mem_read_0_val w)) 0 else 0) := by
  change w.v24 = 0 at ib
  simp only [constraints, constraints_0, constraints_1, ib, sub_zero, mul_one] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v23) fact! fact! fact! fact! fun hz => ?_
  change w.v23 = 0 at hz
  have r0 : in_mem_read_0_val w = [w.v35, w.v36, w.v37, w.v38] := by
    simp only [in_mem_read_0_val, List.cons.injEq, and_true]
    exact ⟨sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!, sub_eq_zero.mp fact!⟩
  have result {x y : F} (e : x - (1 - w.v23) * y = 0) : x = y := by
    rw [hz] at e
    linear_combination e
  rw [r0, result (x := w.v30) (y := w.v36) fact!, result (x := w.v31) (y := w.v35) fact!,
    result (x := w.v32) (y := w.v38) fact!, result (x := w.v33) (y := w.v37) fact!]
  exact swapped fact! fact! fact! fact!

/-- Every operand has a satisfying WSBH row. -/
theorem wsbh_exists (b : Isa.W) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else Isa.alu Isa.Opc.WSBH b 0) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  have row : ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [x0, x1, x2, x3] := by
    refine ⟨
      { v0 := 0, v1 := 4, v7 := 0, v11 := 0, v12 := 0, v13 := 0, v14 := 1, v15 := 2, v16 := 0,
        v17 := 0, v18 := 0, v19 := 0, v20 := 0, v21 := 0, v22 := 0, v23 := flag zero, v24 := 0,
        v25 := 1, v26 := 0, v27 := 0, v28 := 0, v29 := 0, v30 := limb zero x1,
        v31 := limb zero x0, v32 := limb zero x3, v33 := limb zero x2, v34 := 0, v35 := x0,
        v36 := x1, v37 := x2, v38 := x3, v39 := 0, v40 := 0, v41 := 0, v42 := 0, v43 := 0,
        v44 := 0, v387 := 2, v388 := x0, v389 := x1, v390 := x2, v391 := x3, v392 := 0, v393 := 0,
        v394 := 0, v395 := 0, v396 := 0, v397 := 5, v398 := 8, v399 := 2, v400 := x0, v401 := x1,
        v402 := x2, v403 := x3, v404 := 0, v405 := 0, v406 := 0, v407 := 0, v408 := 0, v409 := 0 },
          ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, sub_zero, mul_one, zero_mul, sub_self]
    cases zero <;> simp only [flag, limb, Bool.false_eq_true, ite_true, ite_false, sub_zero,
      one_mul, zero_mul, sub_self] <;> repeat' apply And.intro
    all_goals first | with_reducible assumption | rfl | decide
  obtain ⟨w, hw, ib, hz, eb⟩ := row
  have h := wsbh_computes w hw ib
  rw [eb, hb.2, hz] at h
  refine ⟨w, hw, ib, hz, eb ▸ hb, ?_⟩
  cases zero <;> exact h
end

end ZirenDet.Bridge.Integer
