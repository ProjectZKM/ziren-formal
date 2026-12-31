import Projects.Ziren.ZkmCoreMachine.Integer.Shift
import ZirenDet.Chips.ShiftLeftImm

/-! SLL rows with an immediate amount. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open ZirenDet.Bridge.Alu
open private low3 byteFlags from Projects.Ziren.ZkmCoreMachine.Alu.ShiftLeft
open private carry byteFlagWitness from Projects.Ziren.ZkmCoreMachine.Alu.Existence
open Chips.ShiftLeftImm.ShiftLeftImm

/-- The three low bits select the power of two. -/
private theorem power {a b c m : F} (ha : a * (a - 1) = 0) (hb : b * (b - 1) = 0)
    (hc : c * (c - 1) = 0) (hm : m - (1 + a) * (1 + b * 3) * (1 + c * 15) = 0) :
    ∃ k ≤ 7, a + b * 2 + c * 4 = ((k : ℕ) : F) ∧ m = ((2 ^ k : ℕ) : F) := by
  rw [sub_eq_zero.mp hm]
  rcases bit ha with rfl | rfl <;> rcases bit hb with rfl | rfl <;> rcases bit hc with rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨7, by decide⟩

/-- An SLL row with an immediate amount writes the shifted operand, or zero for register zero. -/
theorem sll_imm_computes_alu (w : W) (hw : constraints w) :
    Encodes (out_mem_write_1_val w) (if in_program_op_a_0 w = 0 then
      Isa.alu Isa.Opc.SLL (toWord (in_mem_read_0_val w)) (toWord [in_program_op_c w, 0, 0, 0])
      else 0) := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  refine gated_word (z := w.v27) fact! fact! fact! fact! fun hz => ?_
  change w.v27 = 0 at hz
  obtain ⟨k, hk, hs, hm⟩ := power (a := w.v2) (b := w.v3) (c := w.v4) (m := w.v7) fact! fact! fact!
    fact!
  have bits := low3 (a := w.v2) (b := w.v3) (c := w.v4) fact! fact! fact! hk hs
  have zero : (0 : F) * (0 - 1) = 0 := by decide
  have low := low_amount (q0 := w.v2) (q1 := w.v3) (q2 := w.v4) (q3 := w.v5) (q4 := w.v6)
    (q5 := 0) (q6 := 0) (q7 := 0) (s := w.v26) (r1 := 0) (r2 := 0) (r3 := 0)
    fact! fact! fact! fact! fact! zero zero zero (by
      rw [zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
      exact fact!)
  have part : toWord [w.v8, w.v9, w.v10, w.v11] = toWord [w.v37, w.v38, w.v39, w.v40] <<< k := by
    apply shifted (m := w.v7) (c0 := w.v12) (c1 := w.v13) (c2 := w.v14) (c3 := w.v15) hk hm <;>
      with_reducible assumption
  have whole : Encodes [w.v32, w.v33, w.v34, w.v35]
      (toWord [w.v8, w.v9, w.v10, w.v11] <<< (8 * (w.v5.val + 2 * w.v6.val))) := by
    apply byteFlags (g0 := w.v16) (g1 := w.v17) (g2 := w.v18) (g3 := w.v19) (z := w.v27) <;>
      with_reducible assumption
  rw [part, ← BitVec.shiftLeft_add, ← bits, ← low] at whole
  exact whole

/-- A real row accepts only amounts below 32. -/
theorem sll_imm_amount (w : W) (hw : constraints w) : (in_program_op_c w).val < 32 := by
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have b0 := bit_val_le (k := w.v2) fact!
  have b1 := bit_val_le (k := w.v3) fact!
  have b2 := bit_val_le (k := w.v4) fact!
  have b3 := bit_val_le (k := w.v5) fact!
  have b4 := bit_val_le (k := w.v6) fact!
  have e : w.v2 + w.v3 * 2 + w.v4 * 4 + w.v5 * 8 + w.v6 * 16 - w.v26 = 0 := by assumption
  have v : in_program_op_c w = ((w.v2.val + w.v3.val * 2 + w.v4.val * 4 + w.v5.val * 8 +
      w.v6.val * 16 : ℕ) : F) := by
    push_cast [ZMod.natCast_zmod_val]
    exact (sub_eq_zero.mp e).symm
  rw [v, val_nat (by omega)]
  omega

/-- Every register value and five-bit amount has a satisfying SLL row. -/
theorem sll_imm_exists (b : Isa.W) (c : BitVec 5) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      Encodes (in_mem_read_0_val w) b ∧ in_program_op_c w = (c.toNat : F) ∧
      Encodes (out_mem_write_1_val w) (if zero then 0 else
        Isa.alu Isa.Opc.SLL b (c.setWidth 32)) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := split b
  have row : ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧
      in_mem_read_0_val w = [cast x0, cast x1, cast x2, cast x3] ∧
      in_program_op_c w = (c.toNat : F) := by
    have b (n : ℕ) : ((n % 2 : ℕ) : F) * (((n % 2 : ℕ) : F) - 1) = 0 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    let n := c.toNat
    have hb0 := b n
    have hb1 := b (n / 2)
    have hb2 := b (n / 4)
    have hb3 := b (n / 8)
    have hb4 := b (n / 16)
    have sum : ((n % 2 : ℕ) : F) + ((n / 2 % 2 : ℕ) : F) * 2 + ((n / 4 % 2 : ℕ) : F) * 4 +
        ((n / 8 % 2 : ℕ) : F) * 8 + ((n / 16 % 2 : ℕ) : F) * 16 - (n : F) = 0 := by
      have e : n % 2 + n / 2 % 2 * 2 + n / 4 % 2 * 4 + n / 8 % 2 * 8 + n / 16 % 2 * 16 = n := by
        have : n < 2 ^ 5 := c.isLt
        omega
      have := congrArg (fun n : ℕ => (n : F)) e
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
      exact sub_eq_zero.mpr this
    obtain ⟨k, hk, _, hm⟩ := power hb0 hb1 hb2 (sub_self _)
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
    refine ⟨{ v0 := 0, v1 := 4, v2 := (n % 2 : ℕ), v3 := (n / 2 % 2 : ℕ), v4 := (n / 4 % 2 : ℕ),
              v5 := (n / 8 % 2 : ℕ), v6 := (n / 16 % 2 : ℕ), v7 := ((2 ^ k : ℕ) : F), v8 := r0,
              v9 := r1, v10 := r2, v11 := r3, v12 := c0, v13 := c1, v14 := c2, v15 := c3,
              v16 := g0, v17 := g1, v18 := g2, v19 := g3, v21 := 0, v22 := 0, v23 := 0, v24 := 1,
              v25 := 2, v26 := (n : F), v27 := flag zero, v28 := 0, v29 := 0, v30 := 0, v31 := 0,
              v32 := a0, v33 := a1, v34 := a2, v35 := a3, v36 := 0, v37 := cast x0,
              v38 := cast x1, v39 := cast x2, v40 := cast x3, v41 := 0, v335 := 5, v336 := 8,
              v337 := 0 }, ?_, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1]
    repeat' apply And.intro
    all_goals first | exact cast_le _ | with_reducible assumption | exact sub_eq_zero.mpr hm.symm |
      decide
  obtain ⟨w, hw, hz, eb, ec⟩ := row
  have h := sll_imm_computes_alu w hw
  rw [eb, word_cast, ec, hz, amount5] at h
  refine ⟨w, hw, hz, eb ▸ encodes_cast _ _ _ _, ec, ?_⟩
  cases zero <;> exact h

end ZirenDet.Bridge.Integer
