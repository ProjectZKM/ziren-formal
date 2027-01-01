import Projects.Ziren.ZkmCoreMachine.Integer.Branch
import ZirenDet.Chips.Jump

/-! Jump rows. The executor names JR and JALR `Jump`, J and JAL `Jumpi` and BAL `JumpDirect`. A
row receives the address of the delay slot, sends the target as the address after it and writes
the address after the delay slot to the link register. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord carries)
open ZirenDet.Bridge.Alu
open private canonical reduced from Projects.Ziren.ZkmCoreMachine.Integer.Branch

/-- The state transition of a jump. The row receives the delay slot, spends five ticks and sends
the delay slot and the target. The target is canonical and nonzero. -/
def Jumps (target : Isa.W) (received sent : List F) (delay : F) : Prop :=
  ∃ shard clk : F, received = [shard, clk, delay] ∧ sent = [shard, clk + 5, delay, pc target] ∧
    target.toNat < KB ∧ target ≠ 0

/-- The link register of a jump. It receives the canonical word that is four more than the
delay slot in the field, or zero for register zero. -/
def Links (written : List F) (zero delay : F) : Prop :=
  ∃ link : Isa.W, Encodes written link ∧ link.toNat < KB ∧ (zero = 0 → pc link = delay + 4) ∧
    (zero ≠ 0 → link = 0)

/-- The link is the 32-bit sum unless the delay slot is one of the last four values below the
modulus. -/
theorem Links.next {written : List F} {zero : F} {delay : Isa.W}
    (h : Links written zero (pc delay)) (hz : zero = 0) (lt : delay.toNat + 4 < KB) :
    Encodes written (delay + 4) := by
  obtain ⟨link, enc, canon, eq, _⟩ := h
  have sum : (delay + 4).toNat = delay.toNat + 4 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (lt.trans (by decide))
  have : link = delay + 4 := by
    refine pc_injective canon (by omega) ((eq hz).trans ?_)
    rw [pc, pc, sum, Nat.cast_add, Nat.cast_ofNat]
  rwa [← this]

private theorem linked {z a0 a1 a2 a3 m d : F} (h0 : a0.val ≤ 255) (h1 : a1.val ≤ 255)
    (h2 : a2.val ≤ 255) (h3 : a3.val ≤ 255) (hm : m * (m - 1) = 0) (top : m * (a3 - 127) = 0)
    (rest : m * (a0 + a1 + a2) = 0) (lt : (a3 * (1 - m)).val < 127) (g0 : z * a0 = 0)
    (g1 : z * a1 = 0) (g2 : z * a2 = 0) (g3 : z * a3 = 0)
    (e : (z - 1) * (a0 + a1 * 256 + a2 * 65536 + a3 * 16777216 - (d + 4)) = 0) :
    Links [a0,a1,a2,a3] z d := by
  refine ⟨toWord [a0,a1,a2,a3], encodes_limbs h0 h1 h2 h3 rfl, ?_, fun hz => ?_, fun hz => ?_⟩
  · rw [toNat_word h0 h1 h2 h3]
    exact canonical h0 h1 h2 hm top rest lt
  · rw [← reduced h0 h1 h2 h3]
    rw [hz] at e
    linear_combination -e
  · rw [(mul_eq_zero.mp g0).resolve_left hz, (mul_eq_zero.mp g1).resolve_left hz,
      (mul_eq_zero.mp g2).resolve_left hz, (mul_eq_zero.mp g3).resolve_left hz]
    exact encodes_zero.2

private theorem jumped {t0 t1 t2 t3 m inv shard clk tick d next dest now slot : F}
    (h0 : t0.val ≤ 255) (h1 : t1.val ≤ 255) (h2 : t2.val ≤ 255) (h3 : t3.val ≤ 255)
    (hm : m * (m - 1) = 0) (top : m * (t3 - 127) = 0) (rest : m * (t0 + t1 + t2) = 0)
    (lt : (t3 * (1 - m)).val < 127)
    (nz : (t0 + t1 * 256 + t2 * 65536 + t3 * 16777216) * inv - 1 = 0)
    (e1 : tick - (clk + 5) = 0) (e2 : next - d = 0)
    (e3 : dest - (t0 + t1 * 256 + t2 * 65536 + t3 * 16777216) = 0) (e4 : now - clk = 0)
    (e5 : slot - d = 0) :
    Jumps (toWord [t0,t1,t2,t3]) [shard, now, slot] [shard, tick, next, dest] d := by
  refine ⟨shard, clk, ?_, ?_, ?_, fun z => ?_⟩
  · rw [sub_eq_zero.mp e4, sub_eq_zero.mp e5]
  · rw [sub_eq_zero.mp e1, sub_eq_zero.mp e2, sub_eq_zero.mp e3, reduced h0 h1 h2 h3]
  · rw [toNat_word h0 h1 h2 h3]
    exact canonical h0 h1 h2 hm top rest lt
  · rw [reduced h0 h1 h2 h3, z, pc, zero_nat, Nat.cast_zero, zero_mul] at nz
    exact absurd nz (by decide)

section
open Chips.Jump.Jump_is_jump

/-- A Jump row continues at the value of its register operand after the delay slot and links.
The register keeps its value. -/
theorem jump_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 0) :
    ∃ delay : F, Jumps (toWord (in_mem_read_0_val w)) (in_state_recv w) (out_state_send w) delay ∧
      Links (out_mem_write_2_val w) (in_program_op_a_0 w) delay ∧
      out_mem_write_0_val w = in_mem_read_0_val w := by
  change w.v13 = 0 at ib
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have g0 : w.v40 - w.v24 = 0 := fact!
  have s0 : w.v24 * (1 - w.v13) = w.v40 := by linear_combination (-1 : F) * g0 - w.v24 * ib
  have g1 : w.v41 - w.v25 = 0 := fact!
  have s1 : w.v25 * (1 - w.v13) = w.v41 := by linear_combination (-1 : F) * g1 - w.v25 * ib
  have g2 : w.v42 - w.v26 = 0 := fact!
  have s2 : w.v26 * (1 - w.v13) = w.v42 := by linear_combination (-1 : F) * g2 - w.v26 * ib
  have g3 : w.v43 - w.v27 = 0 := fact!
  have s3 : w.v27 * (1 - w.v13) = w.v43 := by linear_combination (-1 : F) * g3 - w.v27 * ib
  have read : in_mem_read_0_val w = [w.v40, w.v41, w.v42, w.v43] := by
    simp only [in_mem_read_0_val]
    rw [sub_eq_zero.mp (show w.v352 - w.v24 * (1 - w.v13) = 0 from fact!),
      sub_eq_zero.mp (show w.v353 - w.v25 * (1 - w.v13) = 0 from fact!),
      sub_eq_zero.mp (show w.v354 - w.v26 * (1 - w.v13) = 0 from fact!),
      sub_eq_zero.mp (show w.v355 - w.v27 * (1 - w.v13) = 0 from fact!), s0, s1, s2, s3]
  have kept : out_mem_write_0_val w = [w.v40, w.v41, w.v42, w.v43] := by
    simp only [out_mem_write_0_val]
    rw [sub_eq_zero.mp (show w.v365 - w.v24 * (1 - w.v13) = 0 from fact!),
      sub_eq_zero.mp (show w.v366 - w.v25 * (1 - w.v13) = 0 from fact!),
      sub_eq_zero.mp (show w.v367 - w.v26 * (1 - w.v13) = 0 from fact!),
      sub_eq_zero.mp (show w.v368 - w.v27 * (1 - w.v13) = 0 from fact!), s0, s1, s2, s3]
  refine ⟨w.v35 + w.v36 * 256 + w.v37 * 65536 + w.v38 * 16777216, ?_, ?_, kept.trans read.symm⟩
  · rw [read]
    exact jumped (m := w.v44) (inv := w.v45) (clk := w.v2 * 65536 + w.v1) (s0 ▸ fact!)
      (s1 ▸ fact!) (s2 ▸ fact!) (s3 ▸ fact!) fact! fact! fact! fact! fact! fact! fact! fact! fact!
      fact!
  · exact linked (z := w.v12) (m := w.v49) fact! fact! fact! fact! fact! fact! fact! fact! fact!
      fact! fact!
      fact! fact!
end

section
open Chips.Jump.Jump_is_jumpi

/-- A Jumpi row continues at its immediate operand after the delay slot and links. -/
theorem jumpi_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 1)
    (hb : ∀ v ∈ in_program_op_b w, v.val ≤ 255) :
    ∃ delay : F, Jumps (toWord (in_program_op_b w)) (in_state_recv w) (out_state_send w) delay ∧
      Links (out_mem_write_2_val w) (in_program_op_a_0 w) delay := by
  change w.v13 = 1 at ib
  simp only [in_program_op_b, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hb
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have i0 : w.v13 * (w.v24 - w.v4) = 0 := fact!
  have g0 : w.v40 - w.v24 = 0 := fact!
  have s0 : w.v4 = w.v40 := by linear_combination (-1 : F) * i0 + (w.v24 - w.v4) * ib - g0
  have i1 : w.v13 * (w.v25 - w.v5) = 0 := fact!
  have g1 : w.v41 - w.v25 = 0 := fact!
  have s1 : w.v5 = w.v41 := by linear_combination (-1 : F) * i1 + (w.v25 - w.v5) * ib - g1
  have i2 : w.v13 * (w.v26 - w.v6) = 0 := fact!
  have g2 : w.v42 - w.v26 = 0 := fact!
  have s2 : w.v6 = w.v42 := by linear_combination (-1 : F) * i2 + (w.v26 - w.v6) * ib - g2
  have i3 : w.v13 * (w.v27 - w.v7) = 0 := fact!
  have g3 : w.v43 - w.v27 = 0 := fact!
  have s3 : w.v7 = w.v43 := by linear_combination (-1 : F) * i3 + (w.v27 - w.v7) * ib - g3
  refine ⟨w.v35 + w.v36 * 256 + w.v37 * 65536 + w.v38 * 16777216, ?_, ?_⟩
  · rw [show in_program_op_b w = [w.v40, w.v41, w.v42, w.v43] by
      simp only [in_program_op_b, s0, s1, s2, s3]]
    exact jumped (m := w.v44) (inv := w.v45) (clk := w.v2 * 65536 + w.v1) (s0 ▸ hb0) (s1 ▸ hb1)
      (s2 ▸ hb2) (s3 ▸ hb3) fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
  · exact linked (z := w.v12) (m := w.v49) fact! fact! fact! fact! fact! fact! fact! fact! fact!
      fact! fact!
      fact! fact!
end

section
open Chips.Jump.Jump_is_jumpdirect

/-- A JumpDirect row continues at the delay slot plus its immediate operand modulo 2^32 and
links. The delay slot is canonical. -/
theorem jumpdirect_computes (w : W) (hw : constraints w) (ib : in_program_imm_b w = 1)
    (hb : ∀ v ∈ in_program_op_b w, v.val ≤ 255) :
    ∃ delay : Isa.W, delay.toNat < KB ∧
      Jumps (delay + toWord (in_program_op_b w)) (in_state_recv w) (out_state_send w) (pc delay) ∧
      Links (out_mem_write_2_val w) (in_program_op_a_0 w) (pc delay) := by
  change w.v13 = 1 at ib
  simp only [in_program_op_b, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hb
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have imm {x y : F} (h : w.v13 * (x - y) = 0) : y = x := by
    rw [ib] at h
    linear_combination -h
  have s0 : w.v4 = w.v24 := imm fact!
  have s1 : w.v5 = w.v25 := imm fact!
  have s2 : w.v6 = w.v26 := imm fact!
  have s3 : w.v7 = w.v27 := imm fact!
  have d0 : w.v35.val ≤ 255 := fact!
  have d1 : w.v36.val ≤ 255 := fact!
  have d2 : w.v37.val ≤ 255 := fact!
  have d3 : w.v38.val ≤ 255 := fact!
  refine ⟨toWord [w.v35, w.v36, w.v37, w.v38], ?_, ?_, ?_⟩
  · rw [toNat_word d0 d1 d2 d3]
    exact canonical (m := w.v39) d0 d1 d2 fact! fact! fact! fact!
  · rw [show in_program_op_b w = [w.v24, w.v25, w.v26, w.v27] by
        simp only [in_program_op_b, s0, s1, s2, s3],
      carries (a0 := w.v40) (a1 := w.v41) (a2 := w.v42) (a3 := w.v43) d0 d1 d2 d3 (s0 ▸ hb0)
        (s1 ▸ hb1) (s2 ▸ hb2) (s3 ▸ hb3) fact! fact! fact! fact! fact! fact! fact! fact! rfl rfl
        rfl rfl,
      ← reduced d0 d1 d2 d3]
    exact jumped (m := w.v44) (inv := w.v45) (clk := w.v2 * 65536 + w.v1) fact! fact! fact! fact!
      fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
  · rw [← reduced d0 d1 d2 d3]
    exact linked (z := w.v12) (m := w.v49) fact! fact! fact! fact! fact! fact! fact! fact! fact!
      fact! fact!
      fact! fact!
end

end ZirenDet.Bridge.Integer
