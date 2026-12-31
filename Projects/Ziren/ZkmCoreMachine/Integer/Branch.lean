import Projects.Ziren.ZkmCoreMachine.Integer.Immediate
import Projects.Ziren.ZkmCoreMachine.Integer.MovCond
import Projects.Ziren.ZkmCoreMachine.Integer.Shift
import ZirenDet.Chips.Branch

/-! Branch rows. A row receives the current clock and the address of the delay slot. It sends
the delay slot and the address of the instruction after it. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord carries)
open ZirenDet.Bridge.Alu
open private maskWitness from Projects.Ziren.ZkmCoreMachine.Alu.Existence

/-- A program counter on the state bus. -/
def pc (x : Isa.W) : F := (x.toNat : F)

/-- The state transition of a branch with the given condition and byte offset. Both
addresses are canonical and the target is nonzero. The fall-through address is stated in the
field and equals the 32-bit sum below the modulus. -/
def Branches (taken : Prop) (offset : Isa.W) (received sent : List F) : Prop :=
  ∃ (shard clk : F) (delay target : Isa.W), received = [shard, clk, pc delay] ∧
    sent = [shard, clk + 5, pc delay, pc target] ∧ delay.toNat < KB ∧ target.toNat < KB ∧
    target ≠ 0 ∧ (taken → target = delay + offset) ∧ (¬ taken → pc target = pc delay + 4)

theorem pc_injective {x y : Isa.W} (hx : x.toNat < KB) (hy : y.toNat < KB) (h : pc x = pc y) :
    x = y := by
  have e := congrArg ZMod.val h
  rw [pc, pc, val_nat hx, val_nat hy] at e
  exact BitVec.eq_of_toNat_eq e

/-- A branch that is not taken continues four bytes after the delay slot. -/
theorem falls_through {taken : Prop} {offset : Isa.W} {received sent : List F}
    (h : Branches taken offset received sent) (hn : ¬ taken) :
    ∃ (shard clk : F) (delay target : Isa.W), received = [shard, clk, pc delay] ∧
      sent = [shard, clk + 5, pc delay, pc target] ∧
      (delay.toNat + 4 < KB → target = delay + 4) := by
  obtain ⟨shard, clk, delay, target, hr, hs, _, ht, _, _, hf⟩ := h
  refine ⟨shard, clk, delay, target, hr, hs, fun lt => ?_⟩
  have sum : (delay + 4).toNat = delay.toNat + 4 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (lt.trans (by decide))
  refine pc_injective ht (by omega) ((hf hn).trans ?_)
  rw [pc, pc, sum, Nat.cast_add, Nat.cast_ofNat]

/-- The range checker accepts exactly canonical field elements. -/
private theorem canonical {n0 n1 n2 n3 m : F} (h0 : n0.val ≤ 255) (h1 : n1.val ≤ 255)
    (h2 : n2.val ≤ 255) (hm : m * (m - 1) = 0) (top : m * (n3 - 127) = 0)
    (rest : m * (n0 + n1 + n2) = 0) (lt : (n3 * (1 - m)).val < 127) : num n0 n1 n2 n3 < KB := by
  unfold num KB
  rcases bit hm with rfl | rfl
  · rw [sub_zero, mul_one] at lt
    omega
  · rw [one_mul] at top rest
    have t : n3.val = 127 := by rw [sub_eq_zero.mp top]; rfl
    have : (n0.val + n1.val + n2.val : ℤ) = 0 := by
      refine exact ?_ (by omega) (by omega)
      push_cast [ZMod.natCast_zmod_val]
      exact rest
    omega

/-- The limbs reduce to the program counter. -/
private theorem reduced {n0 n1 n2 n3 : F} (h0 : n0.val ≤ 255) (h1 : n1.val ≤ 255)
    (h2 : n2.val ≤ 255) (h3 : n3.val ≤ 255) :
    n0 + n1 * 256 + n2 * 65536 + n3 * 16777216 = pc (toWord [n0,n1,n2,n3]) := by
  rw [pc, toNat_word h0 h1 h2 h3, num]
  push_cast [ZMod.natCast_zmod_val]
  ring

/-- The columns shared by the six branches determine the transition. -/
private theorem transition {n0 n1 n2 n3 t0 t1 t2 t3 c0 c1 c2 c3 m k i b shard clk tick next target
    now slot : F}
    (hn0 : n0.val ≤ 255) (hn1 : n1.val ≤ 255) (hn2 : n2.val ≤ 255) (hn3 : n3.val ≤ 255)
    (ht0 : t0.val ≤ 255) (ht1 : t1.val ≤ 255) (ht2 : t2.val ≤ 255) (ht3 : t3.val ≤ 255)
    (hc0 : c0.val ≤ 255) (hc1 : c1.val ≤ 255) (hc2 : c2.val ≤ 255) (hc3 : c3.val ≤ 255)
    (inv : (t0 + t1 * 256 + t2 * 65536 + t3 * 16777216) * i - 1 = 0)
    (hm : m * (m - 1) = 0) (mt : m * (n3 - 127) = 0) (mr : m * (n0 + n1 + n2) = 0)
    (ml : (n3 * (1 - m)).val < 127)
    (hk : k * (k - 1) = 0) (kt : k * (t3 - 127) = 0) (kr : k * (t0 + t1 + t2) = 0)
    (kl : (t3 * (1 - k)).val < 127) (hb : b * (b - 1) = 0)
    (s0 : b * ((n0 + c0 - t0) * (256 : F)⁻¹ * ((n0 + c0 - t0) * (256 : F)⁻¹ - 1)) = 0)
    (s1 : b * ((n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) * (256 : F)⁻¹ *
      ((n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) * (256 : F)⁻¹ - 1)) = 0)
    (s2 : b * ((n2 + c2 - t2 + (n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) * (256 : F)⁻¹) *
      (256 : F)⁻¹ * ((n2 + c2 - t2 + (n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) *
      (256 : F)⁻¹) * (256 : F)⁻¹ - 1)) = 0)
    (s3 : b * ((n3 + c3 - t3 + (n2 + c2 - t2 + (n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) *
      (256 : F)⁻¹) * (256 : F)⁻¹) * (256 : F)⁻¹ * ((n3 + c3 - t3 + (n2 + c2 - t2 +
      (n1 + c1 - t1 + (n0 + c0 - t0) * (256 : F)⁻¹) * (256 : F)⁻¹) * (256 : F)⁻¹) *
      (256 : F)⁻¹ - 1)) = 0)
    (fall : (b - 1) * (n0 + n1 * 256 + n2 * 65536 + n3 * 16777216 + 4 -
      (t0 + t1 * 256 + t2 * 65536 + t3 * 16777216)) = 0)
    (e1 : tick - (clk + 5) = 0) (e2 : next - (n0 + n1 * 256 + n2 * 65536 + n3 * 16777216) = 0)
    (e3 : target - (t0 + t1 * 256 + t2 * 65536 + t3 * 16777216) = 0) (e4 : now - clk = 0)
    (e5 : slot - (n0 + n1 * 256 + n2 * 65536 + n3 * 16777216) = 0) :
    Branches (b = 1) (toWord [c0,c1,c2,c3]) [shard, now, slot] [shard, tick, next, target] := by
  rw [reduced hn0 hn1 hn2 hn3] at fall e2 e5
  rw [reduced ht0 ht1 ht2 ht3] at inv fall e3
  refine ⟨shard, clk, toWord [n0,n1,n2,n3], toWord [t0,t1,t2,t3], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_eq_zero.mp e4, sub_eq_zero.mp e5]
  · rw [sub_eq_zero.mp e1, sub_eq_zero.mp e2, sub_eq_zero.mp e3]
  · rw [toNat_word hn0 hn1 hn2 hn3]
    exact canonical hn0 hn1 hn2 hm mt mr ml
  · rw [toNat_word ht0 ht1 ht2 ht3]
    exact canonical ht0 ht1 ht2 hk kt kr kl
  · intro z
    rw [z, pc, zero_nat, Nat.cast_zero, zero_mul] at inv
    exact absurd inv (by decide)
  · rintro rfl
    rw [one_mul] at s0 s1 s2 s3
    exact (carries hn0 hn1 hn2 hn3 hc0 hc1 hc2 hc3 ht0 ht1 ht2 ht3 s0 s1 s2 s3
      rfl rfl rfl rfl).symm
  · intro h
    rw [(bit hb).resolve_right h] at fall
    linear_combination fall

/-- Equality of two words through the two half differences. -/
theorem word_equal {a0 a1 a2 a3 b0 b1 b2 b3 f g i j t : F} (ha0 : a0.val ≤ 255)
    (ha1 : a1.val ≤ 255) (ha2 : a2.val ≤ 255) (ha3 : a3.val ≤ 255) (hb0 : b0.val ≤ 255)
    (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255)
    (z : f * (a0 - b0 + (a1 - b1) * 256) = 0)
    (e : f - (1 - (a0 - b0 + (a1 - b1) * 256) * i) = 0)
    (y : g * (a2 - b2 + (a3 - b3) * 256) = 0)
    (d : g - (1 - (a2 - b2 + (a3 - b3) * 256) * j) = 0) (ht : t - f * g = 0) :
    t = if toWord [a0,a1,a2,a3] = toWord [b0,b1,b2,b3] then 1 else 0 := by
  have half {x y u v f i : F} (hx : x.val ≤ 255) (hy : y.val ≤ 255) (hu : u.val ≤ 255)
      (hv : v.val ≤ 255) (z : f * (x - u + (y - v) * 256) = 0)
      (e : f - (1 - (x - u + (y - v) * 256) * i) = 0) :
      (f = 1 ∧ x.val + 256 * y.val = u.val + 256 * v.val) ∨
      (f = 0 ∧ x.val + 256 * y.val ≠ u.val + 256 * v.val) := by
    by_cases h : x - u + (y - v) * 256 = 0
    · refine Or.inl ⟨by rw [h] at e; linear_combination e, ?_⟩
      have : (x.val + 256 * y.val : ℤ) = u.val + 256 * v.val := by
        refine exact ?_ (by omega) (by omega)
        push_cast [ZMod.natCast_zmod_val]
        linear_combination h
      omega
    · refine Or.inr ⟨(mul_eq_zero.mp z).resolve_right h, fun c => h ?_⟩
      have := congrArg (fun n : ℕ => (n : F)) c
      push_cast [ZMod.natCast_zmod_val] at this
      linear_combination this
  have word : toWord [a0,a1,a2,a3] = toWord [b0,b1,b2,b3] ↔
      a0.val + 256 * a1.val = b0.val + 256 * b1.val ∧
      a2.val + 256 * a3.val = b2.val + 256 * b3.val := by
    rw [← BitVec.toNat_inj, toNat_word ha0 ha1 ha2 ha3, toNat_word hb0 hb1 hb2 hb3]
    simp only [num]
    omega
  simp only [word]
  rw [sub_eq_zero.mp ht]
  rcases half ha0 ha1 hb0 hb1 z e with ⟨rfl, a⟩ | ⟨rfl, a⟩ <;>
    rcases half ha2 ha3 hb2 hb3 y d with ⟨rfl, b⟩ | ⟨rfl, b⟩ <;> simp only [a, b] <;> simp

/-- The looked-up bit is the sign of the operand. -/
theorem sign_bit {a0 a1 a2 a3 m r : F} (h0 : a0.val ≤ 255) (h1 : a1.val ≤ 255)
    (h2 : a2.val ≤ 255) (h3 : a3.val ≤ 255) (hm : m * (m - 1) = 0) (hr : r.val ≤ 127)
    (e : a3 - (m * 128 + r) = 0) : m = if (toWord [a0,a1,a2,a3]).toInt < 0 then 1 else 0 := by
  have v : (a3.val : ℤ) = m.val * 128 + r.val := by
    have := bit_val_le hm
    refine exact ?_ (by omega) (by omega)
    push_cast [ZMod.natCast_zmod_val]
    linear_combination e
  have sign : (toWord [a0,a1,a2,a3]).toInt < 0 ↔ 2147483648 ≤ num a0 a1 a2 a3 := by
    have lt : num a0 a1 a2 a3 < 4294967296 := by unfold num; omega
    rw [BitVec.toInt_eq_toNat_cond, toNat_word h0 h1 h2 h3]
    split <;> omega
  simp only [sign, num]
  rcases bit hm with rfl | rfl
  · rw [ZMod.val_zero] at v
    exact (ite_eq_right (by omega)).symm
  · rw [show (1 : F).val = 1 from rfl] at v
    exact (ite_eq_left (by omega)).symm

theorem toInt_zero_iff (x : Isa.W) : x = 0 ↔ x.toInt = 0 := by
  rw [show (0 : ℤ) = (0 : Isa.W).toInt from rfl, BitVec.toInt_inj]

/-- A flag column with its two gated equations decides the branch. -/
private theorem decide_flag {b q : F} {p : Prop} [Decidable p] (hb : b * (b - 1) = 0)
    (hq : q = if p then 1 else 0) (x : b * (q - 1) = 0) (y : (b - 1) * q = 0) : b = 1 ↔ p := by
  rcases bit hb with rfl | rfl
  · by_cases h : p
    · rw [hq, ite_eq_left h] at y
      exact absurd y (by decide)
    · simp [h]
  · by_cases h : p
    · simp [h]
    · rw [hq, ite_eq_right h] at x
      exact absurd x (by decide)

private theorem decide_not {b q : F} {p : Prop} [Decidable p] (hb : b * (b - 1) = 0)
    (hq : q = if p then 1 else 0) (x : b * q = 0) (y : (b - 1) * (q - 1) = 0) : b = 1 ↔ ¬ p := by
  rcases bit hb with rfl | rfl
  · by_cases h : p
    · simp [h]
    · rw [hq, ite_eq_right h] at y
      exact absurd y (by decide)
  · by_cases h : p
    · rw [hq, ite_eq_left h] at x
      exact absurd x (by decide)
    · simp [h]

theorem Branches.congr {p q : Prop} {o : Isa.W} {r s : List F} (h : p ↔ q)
    (b : Branches p o r s) : Branches q o r s := by rwa [← propext h]

section
open Chips.Branch.Branch_is_beq

/-- A BEQ row jumps by its offset exactly when its operands are equal. Its registers keep their
values. -/
theorem beq_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Branches (toWord (in_mem_read_1_val w) = toWord (in_mem_read_0_val w))
      (toWord (in_program_op_c w)) (in_state_recv w) (out_state_send w) ∧
    out_mem_write_1_val w = in_mem_read_1_val w ∧ out_mem_write_0_val w = in_mem_read_0_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have ea0 : w.v10 = w.v14 := (sub_eq_zero.mp fact!).symm
  have ea1 : w.v11 = w.v15 := (sub_eq_zero.mp fact!).symm
  have ea2 : w.v12 = w.v16 := (sub_eq_zero.mp fact!).symm
  have ea3 : w.v13 = w.v17 := (sub_eq_zero.mp fact!).symm
  have ra : in_mem_read_1_val w = [w.v14, w.v15, w.v16, w.v17] := by
    simp only [in_mem_read_1_val, ea0, ea1, ea2, ea3]
  have eq := word_equal (a0 := w.v14) (a1 := w.v15) (a2 := w.v16) (a3 := w.v17) (b0 := w.v19)
    (b1 := w.v20) (b2 := w.v21) (b3 := w.v22) (f := w.v43) (g := w.v45) (i := w.v44)
    (j := w.v46) (t := w.v47) (ea0 ▸ fact!) (ea1 ▸ fact!) (ea2 ▸ fact!) (ea3 ▸ fact!) fact! fact!
    fact! fact! fact! fact! fact! fact! fact!
  have taken := decide_flag (b := w.v42) fact! eq fact! fact!
  refine ⟨?_, ra.symm, rfl⟩
  rw [ra]
  refine Branches.congr taken ?_
  exact transition (n0 := w.v25) (n1 := w.v26) (n2 := w.v27) (n3 := w.v28) (t0 := w.v30)
    (t1 := w.v31) (t2 := w.v32) (t3 := w.v33) (m := w.v29) (k := w.v34) (i := w.v35) (clk := w.v2 *
      65536 + w.v1)
    fact! fact! fact! fact! fact! fact! fact! fact! hc0 hc1 hc2 hc3 fact! fact! fact! fact! fact!
      fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
end

section
open Chips.Branch.Branch_is_bne

/-- A BNE row jumps by its offset exactly when its operands differ. Its registers keep their
values. -/
theorem bne_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Branches (toWord (in_mem_read_1_val w) ≠ toWord (in_mem_read_0_val w))
      (toWord (in_program_op_c w)) (in_state_recv w) (out_state_send w) ∧
    out_mem_write_1_val w = in_mem_read_1_val w ∧ out_mem_write_0_val w = in_mem_read_0_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have ea0 : w.v10 = w.v14 := (sub_eq_zero.mp fact!).symm
  have ea1 : w.v11 = w.v15 := (sub_eq_zero.mp fact!).symm
  have ea2 : w.v12 = w.v16 := (sub_eq_zero.mp fact!).symm
  have ea3 : w.v13 = w.v17 := (sub_eq_zero.mp fact!).symm
  have ra : in_mem_read_1_val w = [w.v14, w.v15, w.v16, w.v17] := by
    simp only [in_mem_read_1_val, ea0, ea1, ea2, ea3]
  have eq := word_equal (a0 := w.v14) (a1 := w.v15) (a2 := w.v16) (a3 := w.v17) (b0 := w.v19)
    (b1 := w.v20) (b2 := w.v21) (b3 := w.v22) (f := w.v43) (g := w.v45) (i := w.v44)
    (j := w.v46) (t := w.v47) (ea0 ▸ fact!) (ea1 ▸ fact!) (ea2 ▸ fact!) (ea3 ▸ fact!) fact! fact!
    fact! fact! fact! fact! fact! fact! fact!
  have taken := decide_not (b := w.v42) fact! eq fact! fact!
  refine ⟨?_, ra.symm, rfl⟩
  rw [ra]
  refine Branches.congr taken ?_
  exact transition (n0 := w.v25) (n1 := w.v26) (n2 := w.v27) (n3 := w.v28) (t0 := w.v30)
    (t1 := w.v31) (t2 := w.v32) (t3 := w.v33) (m := w.v29) (k := w.v34) (i := w.v35) (clk := w.v2 *
      65536 + w.v1)
    fact! fact! fact! fact! fact! fact! fact! fact! hc0 hc1 hc2 hc3 fact! fact! fact! fact! fact!
      fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
end

section
open Chips.Branch.Branch_is_bltz

/-- A BLTZ row jumps by its offset exactly when its operand is negative. Its registers keep their
values. -/
theorem bltz_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Branches ((toWord (in_mem_read_1_val w)).toInt < 0)
      (toWord (in_program_op_c w)) (in_state_recv w) (out_state_send w) ∧
    out_mem_write_1_val w = in_mem_read_1_val w ∧ out_mem_write_0_val w = in_mem_read_0_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have ea0 : w.v10 = w.v14 := (sub_eq_zero.mp fact!).symm
  have ea1 : w.v11 = w.v15 := (sub_eq_zero.mp fact!).symm
  have ea2 : w.v12 = w.v16 := (sub_eq_zero.mp fact!).symm
  have ea3 : w.v13 = w.v17 := (sub_eq_zero.mp fact!).symm
  have ra : in_mem_read_1_val w = [w.v14, w.v15, w.v16, w.v17] := by
    simp only [in_mem_read_1_val, ea0, ea1, ea2, ea3]
  have sign := sign_bit (a0 := w.v14) (a1 := w.v15) (a2 := w.v16) (a3 := w.v17) (m := w.v48)
    (r := w.v364) (ea0 ▸ fact!) (ea1 ▸ fact!) (ea2 ▸ fact!) (ea3 ▸ fact!) fact! fact! fact!
  have taken := decide_flag (b := w.v42) fact! sign fact! fact!
  refine ⟨?_, ra.symm, rfl⟩
  rw [ra]
  refine Branches.congr taken ?_
  exact transition (n0 := w.v25) (n1 := w.v26) (n2 := w.v27) (n3 := w.v28) (t0 := w.v30)
    (t1 := w.v31) (t2 := w.v32) (t3 := w.v33) (m := w.v29) (k := w.v34) (i := w.v35) (clk := w.v2 *
      65536 + w.v1)
    fact! fact! fact! fact! fact! fact! fact! fact! hc0 hc1 hc2 hc3 fact! fact! fact! fact! fact!
      fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
end

section
open Chips.Branch.Branch_is_blez

/-- A BLEZ row jumps by its offset exactly when its operand is at most zero. Its registers keep
their values. -/
theorem blez_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255)
    (hb : toWord (in_mem_read_0_val w) = 0) :
    Branches ((toWord (in_mem_read_1_val w)).toInt ≤ 0)
      (toWord (in_program_op_c w)) (in_state_recv w) (out_state_send w) ∧
    out_mem_write_1_val w = in_mem_read_1_val w ∧ out_mem_write_0_val w = in_mem_read_0_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have ea0 : w.v10 = w.v14 := (sub_eq_zero.mp fact!).symm
  have ea1 : w.v11 = w.v15 := (sub_eq_zero.mp fact!).symm
  have ea2 : w.v12 = w.v16 := (sub_eq_zero.mp fact!).symm
  have ea3 : w.v13 = w.v17 := (sub_eq_zero.mp fact!).symm
  have ra : in_mem_read_1_val w = [w.v14, w.v15, w.v16, w.v17] := by
    simp only [in_mem_read_1_val, ea0, ea1, ea2, ea3]
  have eq := word_equal (a0 := w.v14) (a1 := w.v15) (a2 := w.v16) (a3 := w.v17) (b0 := w.v19)
    (b1 := w.v20) (b2 := w.v21) (b3 := w.v22) (f := w.v43) (g := w.v45) (i := w.v44)
    (j := w.v46) (t := w.v47) (ea0 ▸ fact!) (ea1 ▸ fact!) (ea2 ▸ fact!) (ea3 ▸ fact!) fact! fact!
    fact! fact! fact! fact! fact! fact! fact!
  have sign := sign_bit (a0 := w.v14) (a1 := w.v15) (a2 := w.v16) (a3 := w.v17) (m := w.v48)
    (r := w.v370) (ea0 ▸ fact!) (ea1 ▸ fact!) (ea2 ▸ fact!) (ea3 ▸ fact!) fact! fact! fact!
  have positive : w.v49 = if 0 < (toWord [w.v14, w.v15, w.v16, w.v17]).toInt then 1 else 0 := by
    have e : w.v49 - (1 - w.v48) * (1 - w.v47) = 0 := fact!
    rw [sign, eq, show toWord [w.v19, w.v20, w.v21, w.v22] = 0 from hb] at e
    simp only [toInt_zero_iff (toWord [w.v14, w.v15, w.v16, w.v17])] at e
    rw [sub_eq_zero.mp e]
    split <;> split <;> split <;> first | omega | decide
  have taken := decide_not (b := w.v42) fact! positive fact! fact!
  rw [not_lt] at taken
  refine ⟨?_, ra.symm, rfl⟩
  rw [ra]
  refine Branches.congr taken ?_
  exact transition (n0 := w.v25) (n1 := w.v26) (n2 := w.v27) (n3 := w.v28) (t0 := w.v30)
    (t1 := w.v31) (t2 := w.v32) (t3 := w.v33) (m := w.v29) (k := w.v34) (i := w.v35) (clk := w.v2 *
      65536 + w.v1)
    fact! fact! fact! fact! fact! fact! fact! fact! hc0 hc1 hc2 hc3 fact! fact! fact! fact! fact!
      fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
end

section
open Chips.Branch.Branch_is_bgtz

/-- A BGTZ row jumps by its offset exactly when its operand is positive. Its registers keep their
values. -/
theorem bgtz_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255)
    (hb : toWord (in_mem_read_0_val w) = 0) :
    Branches (0 < (toWord (in_mem_read_1_val w)).toInt)
      (toWord (in_program_op_c w)) (in_state_recv w) (out_state_send w) ∧
    out_mem_write_1_val w = in_mem_read_1_val w ∧ out_mem_write_0_val w = in_mem_read_0_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have ea0 : w.v10 = w.v14 := (sub_eq_zero.mp fact!).symm
  have ea1 : w.v11 = w.v15 := (sub_eq_zero.mp fact!).symm
  have ea2 : w.v12 = w.v16 := (sub_eq_zero.mp fact!).symm
  have ea3 : w.v13 = w.v17 := (sub_eq_zero.mp fact!).symm
  have ra : in_mem_read_1_val w = [w.v14, w.v15, w.v16, w.v17] := by
    simp only [in_mem_read_1_val, ea0, ea1, ea2, ea3]
  have eq := word_equal (a0 := w.v14) (a1 := w.v15) (a2 := w.v16) (a3 := w.v17) (b0 := w.v19)
    (b1 := w.v20) (b2 := w.v21) (b3 := w.v22) (f := w.v43) (g := w.v45) (i := w.v44)
    (j := w.v46) (t := w.v47) (ea0 ▸ fact!) (ea1 ▸ fact!) (ea2 ▸ fact!) (ea3 ▸ fact!) fact! fact!
    fact! fact! fact! fact! fact! fact! fact!
  have sign := sign_bit (a0 := w.v14) (a1 := w.v15) (a2 := w.v16) (a3 := w.v17) (m := w.v48)
    (r := w.v376) (ea0 ▸ fact!) (ea1 ▸ fact!) (ea2 ▸ fact!) (ea3 ▸ fact!) fact! fact! fact!
  have positive : w.v49 = if 0 < (toWord [w.v14, w.v15, w.v16, w.v17]).toInt then 1 else 0 := by
    have e : w.v49 - (1 - w.v48) * (1 - w.v47) = 0 := fact!
    rw [sign, eq, show toWord [w.v19, w.v20, w.v21, w.v22] = 0 from hb] at e
    simp only [toInt_zero_iff (toWord [w.v14, w.v15, w.v16, w.v17])] at e
    rw [sub_eq_zero.mp e]
    split <;> split <;> split <;> first | omega | decide
  have taken := decide_flag (b := w.v42) fact! positive fact! fact!
  refine ⟨?_, ra.symm, rfl⟩
  rw [ra]
  refine Branches.congr taken ?_
  exact transition (n0 := w.v25) (n1 := w.v26) (n2 := w.v27) (n3 := w.v28) (t0 := w.v30)
    (t1 := w.v31) (t2 := w.v32) (t3 := w.v33) (m := w.v29) (k := w.v34) (i := w.v35) (clk := w.v2 *
      65536 + w.v1)
    fact! fact! fact! fact! fact! fact! fact! fact! hc0 hc1 hc2 hc3 fact! fact! fact! fact! fact!
      fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
end

section
open Chips.Branch.Branch_is_bgez

/-- A BGEZ row jumps by its offset exactly when its operand is nonnegative. Its registers keep
their values. -/
theorem bgez_computes (w : W) (hw : constraints w)
    (hc : ∀ v ∈ in_program_op_c w, v.val ≤ 255) :
    Branches (0 ≤ (toWord (in_mem_read_1_val w)).toInt)
      (toWord (in_program_op_c w)) (in_state_recv w) (out_state_send w) ∧
    out_mem_write_1_val w = in_mem_read_1_val w ∧ out_mem_write_0_val w = in_mem_read_0_val w := by
  simp only [in_program_op_c, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hc
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
  simp only [constraints, constraints_0, constraints_1] at hw
  casesm* _ ∧ _
  have ea0 : w.v10 = w.v14 := (sub_eq_zero.mp fact!).symm
  have ea1 : w.v11 = w.v15 := (sub_eq_zero.mp fact!).symm
  have ea2 : w.v12 = w.v16 := (sub_eq_zero.mp fact!).symm
  have ea3 : w.v13 = w.v17 := (sub_eq_zero.mp fact!).symm
  have ra : in_mem_read_1_val w = [w.v14, w.v15, w.v16, w.v17] := by
    simp only [in_mem_read_1_val, ea0, ea1, ea2, ea3]
  have sign := sign_bit (a0 := w.v14) (a1 := w.v15) (a2 := w.v16) (a3 := w.v17) (m := w.v48)
    (r := w.v382) (ea0 ▸ fact!) (ea1 ▸ fact!) (ea2 ▸ fact!) (ea3 ▸ fact!) fact! fact! fact!
  have taken := decide_not (b := w.v42) fact! sign fact! fact!
  rw [not_lt] at taken
  refine ⟨?_, ra.symm, rfl⟩
  rw [ra]
  refine Branches.congr taken ?_
  exact transition (n0 := w.v25) (n1 := w.v26) (n2 := w.v27) (n3 := w.v28) (t0 := w.v30)
    (t1 := w.v31) (t2 := w.v32) (t3 := w.v33) (m := w.v29) (k := w.v34) (i := w.v35) (clk := w.v2 *
      65536 + w.v1)
    fact! fact! fact! fact! fact! fact! fact! fact! hc0 hc1 hc2 hc3 fact! fact! fact! fact! fact!
      fact! fact!
    fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact! fact!
end

/-- Range-checker columns of a canonical program counter. -/
private theorem pc_witness {n0 n1 n2 n3 : F} {x : Isa.W} (h : Encodes [n0,n1,n2,n3] x)
    (lt : x.toNat < KB) :
    ∃ m : F, m * (m - 1) = 0 ∧ m * (n3 - 127) = 0 ∧ m * (n0 + n1 + n2) = 0 ∧
      (n3 * (1 - m)).val ≤ 255 ∧ (n3 * (1 - m)).val < 127 := by
  obtain ⟨h0, h1, h2, h3⟩ := bounds h
  rw [← h.2, toNat_word h0 h1 h2 h3] at lt
  simp only [num, KB] at lt
  by_cases c : n3.val < 127
  · exact ⟨0, by decide, zero_mul _, zero_mul _, by rwa [sub_zero, mul_one],
      by rwa [sub_zero, mul_one]⟩
  · have e3 : n3 = 127 := ZMod.val_injective KB (by rw [show (127 : F).val = 127 from rfl]; omega)
    have e0 : n0 = 0 := (ZMod.val_eq_zero _).mp (by omega)
    have e1 : n1 = 0 := (ZMod.val_eq_zero _).mp (by omega)
    have e2 : n2 = 0 := (ZMod.val_eq_zero _).mp (by omega)
    subst e0 e1 e2 e3
    exact ⟨1, by decide⟩

/-- Limbs of the target that satisfy the gated addition and the fall-through equation. -/
private theorem target_witness (n c : Isa.W) {b : F} {p : Prop} [Decidable p]
    (hb : b = if p then 1 else 0) (hn : n.toNat < KB) :
    ∃ t0 t1 t2 t3 : F, Encodes [t0,t1,t2,t3] (if p then n + c else n + 4) ∧
      let k0 := (digit n.toNat + digit c.toNat - t0) * (256 : F)⁻¹
      let k1 := (digit (n.toNat / 256) + digit (c.toNat / 256) - t1 + k0) * (256 : F)⁻¹
      let k2 := (digit (n.toNat / 65536) + digit (c.toNat / 65536) - t2 + k1) * (256 : F)⁻¹
      let k3 := (digit (n.toNat / 16777216) + digit (c.toNat / 16777216) - t3 + k2) * (256 : F)⁻¹
      b * (k0 * (k0 - 1)) = 0 ∧ b * (k1 * (k1 - 1)) = 0 ∧ b * (k2 * (k2 - 1)) = 0 ∧
      b * (k3 * (k3 - 1)) = 0 ∧
      (b - 1) * (digit n.toNat + digit (n.toNat / 256) * 256 + digit (n.toNat / 65536) * 65536 +
        digit (n.toNat / 16777216) * 16777216 + 4 -
        (t0 + t1 * 256 + t2 * 65536 + t3 * 16777216)) = 0 := by
  by_cases h : p
  · obtain ⟨t0, t1, t2, t3, h0, h1, h2, h3, k0, k1, k2, k3, sum⟩ := add_witness n.toNat c.toNat
    rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq] at sum
    rw [ite_eq_left h] at hb
    subst hb
    refine ⟨t0, t1, t2, t3, ?_, ?_⟩
    · rw [ite_eq_left h]
      exact encodes_limbs h0 h1 h2 h3 sum
    · simp only [one_mul, sub_self, zero_mul, and_true]
      exact ⟨k0, k1, k2, k3⟩
  · obtain ⟨t0, t1, t2, t3, ht⟩ := limbs (n + 4)
    obtain ⟨h0, h1, h2, h3⟩ := bounds ht
    have hx := encodes_digits n
    rw [ite_eq_right h] at hb
    subst hb
    refine ⟨t0, t1, t2, t3, by rwa [ite_eq_right h], zero_mul _, zero_mul _, zero_mul _,
      zero_mul _, ?_⟩
    rw [reduced (digit_le _) (digit_le _) (digit_le _) (digit_le _), reduced h0 h1 h2 h3, hx.2,
      ht.2]
    have sum : (n + 4).toNat = n.toNat + 4 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by unfold KB at hn; exact (Nat.add_lt_add_right hn 4).trans (by
        decide))
    rw [pc, pc, sum]
    push_cast
    ring

/-- Columns that test two halves for equality. -/
private theorem half_witness (d : F) : ∃ f i : F, f * d = 0 ∧ f - (1 - d * i) = 0 := by
  by_cases h : d = 0
  · exact ⟨1, 0, by rw [h, mul_zero], by rw [mul_zero, sub_zero, sub_self]⟩
  · exact ⟨0, d⁻¹, zero_mul _, by rw [mul_inv_cancel₀ h, sub_self, sub_self]⟩

private theorem gate_flag {b q : F} {p : Prop} [Decidable p] (hb : b = if p then 1 else 0)
    (hq : q = if p then 1 else 0) : b * (q - 1) = 0 ∧ (b - 1) * q = 0 ∧ b * (b - 1) = 0 := by
  subst hb hq
  split <;> decide

private theorem gate_not {b q : F} {p : Prop} [Decidable p] (hb : b = if p then 0 else 1)
    (hq : q = if p then 1 else 0) :
    b * q = 0 ∧ (b - 1) * (q - 1) = 0 ∧ b * (b - 1) = 0 := by
  subst hb hq
  split <;> decide

section
open Chips.Branch.Branch_is_beq

/-- Every operand pair, delay slot and offset with a canonical nonzero target has a satisfying
BEQ row. -/
theorem beq_exists (a b n c : Isa.W) (zero : Bool) (ha0 : zero = true → a = 0)
    (hn : n.toNat < KB) (ht : (if a = b then n + c else n + 4) ≠ 0)
    (lt : (if a = b then n + c else n + 4).toNat < KB) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_1_val w) a ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      in_state_recv w = [0, 0, pc n] ∧
      out_state_send w = [0, 5, pc n, pc (if a = b then n + c else n + 4)] := by
  obtain ⟨x0, x1, x2, x3, ha⟩ := limbs a
  obtain ⟨y0, y1, y2, y3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds ha
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hb
  have hc := encodes_digits c
  have hd := encodes_digits n
  obtain ⟨f, i, hf, hi⟩ := half_witness (x0 - y0 + (x1 - y1) * 256)
  obtain ⟨g, j, hg, hj⟩ := half_witness (x2 - y2 + (x3 - y3) * 256)
  have eq := word_equal hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 hf hi hg hj (sub_self (f * g))
  rw [ha.2, hb.2] at eq
  obtain ⟨r, s, _, hr, hs, low, _⟩ := maskWitness hx3
  replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
  have sign := sign_bit hx0 hx1 hx2 hx3 hs hr low
  rw [ha.2] at sign
  let q : F := if a = b then 1 else 0
  have hq : q = if a = b then 1 else 0 := rfl
  obtain ⟨q0, q1, q2⟩ := gate_flag (b := q) rfl eq
  obtain ⟨t0, t1, t2, t3, hw, k0, k1, k2, k3, fall⟩ := target_witness n c hq hn
  obtain ⟨m, hm⟩ := pc_witness hd hn
  obtain ⟨k, hk⟩ := pc_witness hw lt
  obtain ⟨ht0, ht1, ht2, ht3⟩ := bounds hw
  have e1 := reduced ht0 ht1 ht2 ht3
  have e2 := reduced (digit_le n.toNat) (digit_le (n.toNat / 256)) (digit_le (n.toNat / 65536))
    (digit_le (n.toNat / 16777216))
  rw [hw.2] at e1
  rw [hd.2] at e2
  have nonzero : pc (if a = b then n + c else n + 4) ≠ 0 := by
    intro h
    refine ht (pc_injective lt (by decide) (h.trans ?_))
    rw [pc, zero_nat, Nat.cast_zero]
  have z0 : flag zero * x0 = 0 ∧ flag zero * x1 = 0 ∧ flag zero * x2 = 0 ∧ flag zero * x3 = 0 := by
    cases zero
    · simp [flag]
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs (ha0 rfl ▸ ha)
      simp
  casesm* _ ∧ _
  refine ⟨
    { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := digit c.toNat,
      v6 := digit (c.toNat / 256), v7 := digit (c.toNat / 65536),
      v8 := digit (c.toNat / 16777216), v9 := flag zero, v10 := x0, v11 := x1, v12 := x2,
      v13 := x3, v14 := x0, v15 := x1, v16 := x2, v17 := x3, v18 := 0, v19 := y0, v20 := y1,
      v21 := y2, v22 := y3, v23 := 0, v24 := 0, v25 := digit n.toNat,
      v26 := digit (n.toNat / 256), v27 := digit (n.toNat / 65536),
      v28 := digit (n.toNat / 16777216), v29 := m, v30 := t0, v31 := t1, v32 := t2, v33 := t3,
      v34 := k, v35 := (pc (if a = b then n + c else n + 4))⁻¹, v42 := q, v43 := f, v44 := i,
      v45 := g, v46 := j, v47 := f * g, v351 := 5, v352 := pc n,
      v353 := pc (if a = b then n + c else n + 4), v354 := 0, v355 := pc n }, ?_, rfl, ha, hb, hc,
        rfl, rfl⟩
  simp only [constraints, constraints_0, constraints_1]
  repeat' apply And.intro
  all_goals first | with_reducible assumption | exact digit_le _ | exact sub_self _ |
    (rw [e1, mul_inv_cancel₀ nonzero, sub_self]) | (rw [q2, mul_zero]) | (rw [e1, sub_self]) |
    (rw [e2, sub_self]) | decide
end

section
open Chips.Branch.Branch_is_bne

/-- Every operand pair, delay slot and offset with a canonical nonzero target has a satisfying
BNE row. -/
theorem bne_exists (a b n c : Isa.W) (zero : Bool) (ha0 : zero = true → a = 0)
    (hn : n.toNat < KB) (ht : (if a ≠ b then n + c else n + 4) ≠ 0)
    (lt : (if a ≠ b then n + c else n + 4).toNat < KB) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_1_val w) a ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      in_state_recv w = [0, 0, pc n] ∧
      out_state_send w = [0, 5, pc n, pc (if a ≠ b then n + c else n + 4)] := by
  obtain ⟨x0, x1, x2, x3, ha⟩ := limbs a
  obtain ⟨y0, y1, y2, y3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds ha
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hb
  have hc := encodes_digits c
  have hd := encodes_digits n
  obtain ⟨f, i, hf, hi⟩ := half_witness (x0 - y0 + (x1 - y1) * 256)
  obtain ⟨g, j, hg, hj⟩ := half_witness (x2 - y2 + (x3 - y3) * 256)
  have eq := word_equal hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 hf hi hg hj (sub_self (f * g))
  rw [ha.2, hb.2] at eq
  obtain ⟨r, s, _, hr, hs, low, _⟩ := maskWitness hx3
  replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
  have sign := sign_bit hx0 hx1 hx2 hx3 hs hr low
  rw [ha.2] at sign
  let q : F := if a = b then 0 else 1
  have hq : q = if a ≠ b then 1 else 0 := by
    simp only [q, ne_eq, ite_not]
  obtain ⟨q0, q1, q2⟩ := gate_not (b := q) rfl eq
  obtain ⟨t0, t1, t2, t3, hw, k0, k1, k2, k3, fall⟩ := target_witness n c hq hn
  obtain ⟨m, hm⟩ := pc_witness hd hn
  obtain ⟨k, hk⟩ := pc_witness hw lt
  obtain ⟨ht0, ht1, ht2, ht3⟩ := bounds hw
  have e1 := reduced ht0 ht1 ht2 ht3
  have e2 := reduced (digit_le n.toNat) (digit_le (n.toNat / 256)) (digit_le (n.toNat / 65536))
    (digit_le (n.toNat / 16777216))
  rw [hw.2] at e1
  rw [hd.2] at e2
  have nonzero : pc (if a ≠ b then n + c else n + 4) ≠ 0 := by
    intro h
    refine ht (pc_injective lt (by decide) (h.trans ?_))
    rw [pc, zero_nat, Nat.cast_zero]
  have z0 : flag zero * x0 = 0 ∧ flag zero * x1 = 0 ∧ flag zero * x2 = 0 ∧ flag zero * x3 = 0 := by
    cases zero
    · simp [flag]
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs (ha0 rfl ▸ ha)
      simp
  casesm* _ ∧ _
  refine ⟨
    { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := digit c.toNat,
      v6 := digit (c.toNat / 256), v7 := digit (c.toNat / 65536),
      v8 := digit (c.toNat / 16777216), v9 := flag zero, v10 := x0, v11 := x1, v12 := x2,
      v13 := x3, v14 := x0, v15 := x1, v16 := x2, v17 := x3, v18 := 0, v19 := y0, v20 := y1,
      v21 := y2, v22 := y3, v23 := 0, v24 := 0, v25 := digit n.toNat,
      v26 := digit (n.toNat / 256), v27 := digit (n.toNat / 65536),
      v28 := digit (n.toNat / 16777216), v29 := m, v30 := t0, v31 := t1, v32 := t2, v33 := t3,
      v34 := k, v35 := (pc (if a ≠ b then n + c else n + 4))⁻¹, v42 := q, v43 := f, v44 := i,
      v45 := g, v46 := j, v47 := f * g, v356 := 5, v357 := pc n,
      v358 := pc (if a ≠ b then n + c else n + 4), v359 := 0, v360 := pc n }, ?_, rfl, ha, hb, hc,
        rfl, rfl⟩
  simp only [constraints, constraints_0, constraints_1]
  repeat' apply And.intro
  all_goals first | with_reducible assumption | exact digit_le _ | exact sub_self _ |
    (rw [e1, mul_inv_cancel₀ nonzero, sub_self]) | (rw [q2, mul_zero]) | (rw [e1, sub_self]) |
    (rw [e2, sub_self]) | decide
end

section
open Chips.Branch.Branch_is_bltz

/-- Every operand pair, delay slot and offset with a canonical nonzero target has a satisfying
BLTZ row. -/
theorem bltz_exists (a b n c : Isa.W) (zero : Bool) (ha0 : zero = true → a = 0)
    (hn : n.toNat < KB) (ht : (if a.toInt < 0 then n + c else n + 4) ≠ 0)
    (lt : (if a.toInt < 0 then n + c else n + 4).toNat < KB) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_1_val w) a ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      in_state_recv w = [0, 0, pc n] ∧
      out_state_send w = [0, 5, pc n, pc (if a.toInt < 0 then n + c else n + 4)] := by
  obtain ⟨x0, x1, x2, x3, ha⟩ := limbs a
  obtain ⟨y0, y1, y2, y3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds ha
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hb
  have hc := encodes_digits c
  have hd := encodes_digits n
  obtain ⟨f, i, hf, hi⟩ := half_witness (x0 - y0 + (x1 - y1) * 256)
  obtain ⟨g, j, hg, hj⟩ := half_witness (x2 - y2 + (x3 - y3) * 256)
  have eq := word_equal hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 hf hi hg hj (sub_self (f * g))
  rw [ha.2, hb.2] at eq
  obtain ⟨r, s, _, hr, hs, low, _⟩ := maskWitness hx3
  replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
  have sign := sign_bit hx0 hx1 hx2 hx3 hs hr low
  rw [ha.2] at sign
  let q : F := if a.toInt < 0 then 1 else 0
  have hq : q = if a.toInt < 0 then 1 else 0 := rfl
  obtain ⟨q0, q1, q2⟩ := gate_flag (b := q) rfl sign
  obtain ⟨t0, t1, t2, t3, hw, k0, k1, k2, k3, fall⟩ := target_witness n c hq hn
  obtain ⟨m, hm⟩ := pc_witness hd hn
  obtain ⟨k, hk⟩ := pc_witness hw lt
  obtain ⟨ht0, ht1, ht2, ht3⟩ := bounds hw
  have e1 := reduced ht0 ht1 ht2 ht3
  have e2 := reduced (digit_le n.toNat) (digit_le (n.toNat / 256)) (digit_le (n.toNat / 65536))
    (digit_le (n.toNat / 16777216))
  rw [hw.2] at e1
  rw [hd.2] at e2
  have nonzero : pc (if a.toInt < 0 then n + c else n + 4) ≠ 0 := by
    intro h
    refine ht (pc_injective lt (by decide) (h.trans ?_))
    rw [pc, zero_nat, Nat.cast_zero]
  have z0 : flag zero * x0 = 0 ∧ flag zero * x1 = 0 ∧ flag zero * x2 = 0 ∧ flag zero * x3 = 0 := by
    cases zero
    · simp [flag]
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs (ha0 rfl ▸ ha)
      simp
  casesm* _ ∧ _
  refine ⟨
    { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := digit c.toNat,
      v6 := digit (c.toNat / 256), v7 := digit (c.toNat / 65536),
      v8 := digit (c.toNat / 16777216), v9 := flag zero, v10 := x0, v11 := x1, v12 := x2,
      v13 := x3, v14 := x0, v15 := x1, v16 := x2, v17 := x3, v18 := 0, v19 := y0, v20 := y1,
      v21 := y2, v22 := y3, v23 := 0, v24 := 0, v25 := digit n.toNat,
      v26 := digit (n.toNat / 256), v27 := digit (n.toNat / 65536),
      v28 := digit (n.toNat / 16777216), v29 := m, v30 := t0, v31 := t1, v32 := t2, v33 := t3,
      v34 := k, v35 := (pc (if a.toInt < 0 then n + c else n + 4))⁻¹, v42 := q, v43 := f,
      v44 := i, v45 := g, v46 := j, v47 := f * g, v48 := s, v49 := (1 - s) * (1 - f * g),
      v361 := 5, v362 := pc n, v363 := pc (if a.toInt < 0 then n + c else n + 4), v364 := r,
      v365 := 0, v366 := pc n }, ?_, rfl, ha, hb, hc, rfl, rfl⟩
  simp only [constraints, constraints_0, constraints_1]
  repeat' apply And.intro
  all_goals first | with_reducible assumption | exact digit_le _ | exact sub_self _ |
    (rw [e1, mul_inv_cancel₀ nonzero, sub_self]) | (rw [q2, mul_zero]) | (rw [e1, sub_self]) |
    (rw [e2, sub_self]) | decide
end

section
open Chips.Branch.Branch_is_blez

/-- Every operand pair, delay slot and offset with a canonical nonzero target has a satisfying
BLEZ row. -/
theorem blez_exists (a b n c : Isa.W) (zero : Bool) (ha0 : zero = true → a = 0) (hb0 : b = 0)
    (hn : n.toNat < KB) (ht : (if a.toInt ≤ 0 then n + c else n + 4) ≠ 0)
    (lt : (if a.toInt ≤ 0 then n + c else n + 4).toNat < KB) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_1_val w) a ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      in_state_recv w = [0, 0, pc n] ∧
      out_state_send w = [0, 5, pc n, pc (if a.toInt ≤ 0 then n + c else n + 4)] := by
  obtain ⟨x0, x1, x2, x3, ha⟩ := limbs a
  obtain ⟨y0, y1, y2, y3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds ha
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hb
  have hc := encodes_digits c
  have hd := encodes_digits n
  obtain ⟨f, i, hf, hi⟩ := half_witness (x0 - y0 + (x1 - y1) * 256)
  obtain ⟨g, j, hg, hj⟩ := half_witness (x2 - y2 + (x3 - y3) * 256)
  have eq := word_equal hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 hf hi hg hj (sub_self (f * g))
  rw [ha.2, hb.2] at eq
  obtain ⟨r, s, _, hr, hs, low, _⟩ := maskWitness hx3
  replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
  have sign := sign_bit hx0 hx1 hx2 hx3 hs hr low
  rw [ha.2] at sign
  have positive : (1 - s) * (1 - f * g) = if 0 < a.toInt then 1 else 0 := by
    rw [sign, eq, hb0]
    simp only [toInt_zero_iff a]
    split <;> split <;> split <;> first | omega | decide
  let q : F := if 0 < a.toInt then 0 else 1
  have hq : q = if a.toInt ≤ 0 then 1 else 0 := by
    simp only [q, ← not_lt, ite_not]
  obtain ⟨q0, q1, q2⟩ := gate_not (b := q) rfl positive
  obtain ⟨t0, t1, t2, t3, hw, k0, k1, k2, k3, fall⟩ := target_witness n c hq hn
  obtain ⟨m, hm⟩ := pc_witness hd hn
  obtain ⟨k, hk⟩ := pc_witness hw lt
  obtain ⟨ht0, ht1, ht2, ht3⟩ := bounds hw
  have e1 := reduced ht0 ht1 ht2 ht3
  have e2 := reduced (digit_le n.toNat) (digit_le (n.toNat / 256)) (digit_le (n.toNat / 65536))
    (digit_le (n.toNat / 16777216))
  rw [hw.2] at e1
  rw [hd.2] at e2
  have nonzero : pc (if a.toInt ≤ 0 then n + c else n + 4) ≠ 0 := by
    intro h
    refine ht (pc_injective lt (by decide) (h.trans ?_))
    rw [pc, zero_nat, Nat.cast_zero]
  have z0 : flag zero * x0 = 0 ∧ flag zero * x1 = 0 ∧ flag zero * x2 = 0 ∧ flag zero * x3 = 0 := by
    cases zero
    · simp [flag]
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs (ha0 rfl ▸ ha)
      simp
  casesm* _ ∧ _
  refine ⟨
    { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := digit c.toNat,
      v6 := digit (c.toNat / 256), v7 := digit (c.toNat / 65536),
      v8 := digit (c.toNat / 16777216), v9 := flag zero, v10 := x0, v11 := x1, v12 := x2,
      v13 := x3, v14 := x0, v15 := x1, v16 := x2, v17 := x3, v18 := 0, v19 := y0, v20 := y1,
      v21 := y2, v22 := y3, v23 := 0, v24 := 0, v25 := digit n.toNat,
      v26 := digit (n.toNat / 256), v27 := digit (n.toNat / 65536),
      v28 := digit (n.toNat / 16777216), v29 := m, v30 := t0, v31 := t1, v32 := t2, v33 := t3,
      v34 := k, v35 := (pc (if a.toInt ≤ 0 then n + c else n + 4))⁻¹, v42 := q, v43 := f,
      v44 := i, v45 := g, v46 := j, v47 := f * g, v48 := s, v49 := (1 - s) * (1 - f * g),
      v367 := 5, v368 := pc n, v369 := pc (if a.toInt ≤ 0 then n + c else n + 4), v370 := r,
      v371 := 0, v372 := pc n }, ?_, rfl, ha, hb, hc, rfl, rfl⟩
  simp only [constraints, constraints_0, constraints_1]
  repeat' apply And.intro
  all_goals first | with_reducible assumption | exact digit_le _ | exact sub_self _ |
    (rw [e1, mul_inv_cancel₀ nonzero, sub_self]) | (rw [q2, mul_zero]) | (rw [e1, sub_self]) |
    (rw [e2, sub_self]) | decide
end

section
open Chips.Branch.Branch_is_bgtz

/-- Every operand pair, delay slot and offset with a canonical nonzero target has a satisfying
BGTZ row. -/
theorem bgtz_exists (a b n c : Isa.W) (zero : Bool) (ha0 : zero = true → a = 0) (hb0 : b = 0)
    (hn : n.toNat < KB) (ht : (if 0 < a.toInt then n + c else n + 4) ≠ 0)
    (lt : (if 0 < a.toInt then n + c else n + 4).toNat < KB) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_1_val w) a ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      in_state_recv w = [0, 0, pc n] ∧
      out_state_send w = [0, 5, pc n, pc (if 0 < a.toInt then n + c else n + 4)] := by
  obtain ⟨x0, x1, x2, x3, ha⟩ := limbs a
  obtain ⟨y0, y1, y2, y3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds ha
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hb
  have hc := encodes_digits c
  have hd := encodes_digits n
  obtain ⟨f, i, hf, hi⟩ := half_witness (x0 - y0 + (x1 - y1) * 256)
  obtain ⟨g, j, hg, hj⟩ := half_witness (x2 - y2 + (x3 - y3) * 256)
  have eq := word_equal hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 hf hi hg hj (sub_self (f * g))
  rw [ha.2, hb.2] at eq
  obtain ⟨r, s, _, hr, hs, low, _⟩ := maskWitness hx3
  replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
  have sign := sign_bit hx0 hx1 hx2 hx3 hs hr low
  rw [ha.2] at sign
  have positive : (1 - s) * (1 - f * g) = if 0 < a.toInt then 1 else 0 := by
    rw [sign, eq, hb0]
    simp only [toInt_zero_iff a]
    split <;> split <;> split <;> first | omega | decide
  let q : F := if 0 < a.toInt then 1 else 0
  have hq : q = if 0 < a.toInt then 1 else 0 := rfl
  obtain ⟨q0, q1, q2⟩ := gate_flag (b := q) rfl positive
  obtain ⟨t0, t1, t2, t3, hw, k0, k1, k2, k3, fall⟩ := target_witness n c hq hn
  obtain ⟨m, hm⟩ := pc_witness hd hn
  obtain ⟨k, hk⟩ := pc_witness hw lt
  obtain ⟨ht0, ht1, ht2, ht3⟩ := bounds hw
  have e1 := reduced ht0 ht1 ht2 ht3
  have e2 := reduced (digit_le n.toNat) (digit_le (n.toNat / 256)) (digit_le (n.toNat / 65536))
    (digit_le (n.toNat / 16777216))
  rw [hw.2] at e1
  rw [hd.2] at e2
  have nonzero : pc (if 0 < a.toInt then n + c else n + 4) ≠ 0 := by
    intro h
    refine ht (pc_injective lt (by decide) (h.trans ?_))
    rw [pc, zero_nat, Nat.cast_zero]
  have z0 : flag zero * x0 = 0 ∧ flag zero * x1 = 0 ∧ flag zero * x2 = 0 ∧ flag zero * x3 = 0 := by
    cases zero
    · simp [flag]
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs (ha0 rfl ▸ ha)
      simp
  casesm* _ ∧ _
  refine ⟨
    { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := digit c.toNat,
      v6 := digit (c.toNat / 256), v7 := digit (c.toNat / 65536),
      v8 := digit (c.toNat / 16777216), v9 := flag zero, v10 := x0, v11 := x1, v12 := x2,
      v13 := x3, v14 := x0, v15 := x1, v16 := x2, v17 := x3, v18 := 0, v19 := y0, v20 := y1,
      v21 := y2, v22 := y3, v23 := 0, v24 := 0, v25 := digit n.toNat,
      v26 := digit (n.toNat / 256), v27 := digit (n.toNat / 65536),
      v28 := digit (n.toNat / 16777216), v29 := m, v30 := t0, v31 := t1, v32 := t2, v33 := t3,
      v34 := k, v35 := (pc (if 0 < a.toInt then n + c else n + 4))⁻¹, v42 := q, v43 := f,
      v44 := i, v45 := g, v46 := j, v47 := f * g, v48 := s, v49 := (1 - s) * (1 - f * g),
      v373 := 5, v374 := pc n, v375 := pc (if 0 < a.toInt then n + c else n + 4), v376 := r,
      v377 := 0, v378 := pc n }, ?_, rfl, ha, hb, hc, rfl, rfl⟩
  simp only [constraints, constraints_0, constraints_1]
  repeat' apply And.intro
  all_goals first | with_reducible assumption | exact digit_le _ | exact sub_self _ |
    (rw [e1, mul_inv_cancel₀ nonzero, sub_self]) | (rw [q2, mul_zero]) | (rw [e1, sub_self]) |
    (rw [e2, sub_self]) | decide
end

section
open Chips.Branch.Branch_is_bgez

/-- Every operand pair, delay slot and offset with a canonical nonzero target has a satisfying
BGEZ row. -/
theorem bgez_exists (a b n c : Isa.W) (zero : Bool) (ha0 : zero = true → a = 0)
    (hn : n.toNat < KB) (ht : (if 0 ≤ a.toInt then n + c else n + 4) ≠ 0)
    (lt : (if 0 ≤ a.toInt then n + c else n + 4).toNat < KB) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_1_val w) a ∧
      Encodes (in_mem_read_0_val w) b ∧ Encodes (in_program_op_c w) c ∧
      in_state_recv w = [0, 0, pc n] ∧
      out_state_send w = [0, 5, pc n, pc (if 0 ≤ a.toInt then n + c else n + 4)] := by
  obtain ⟨x0, x1, x2, x3, ha⟩ := limbs a
  obtain ⟨y0, y1, y2, y3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds ha
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds hb
  have hc := encodes_digits c
  have hd := encodes_digits n
  obtain ⟨f, i, hf, hi⟩ := half_witness (x0 - y0 + (x1 - y1) * 256)
  obtain ⟨g, j, hg, hj⟩ := half_witness (x2 - y2 + (x3 - y3) * 256)
  have eq := word_equal hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 hf hi hg hj (sub_self (f * g))
  rw [ha.2, hb.2] at eq
  obtain ⟨r, s, _, hr, hs, low, _⟩ := maskWitness hx3
  replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
  have sign := sign_bit hx0 hx1 hx2 hx3 hs hr low
  rw [ha.2] at sign
  let q : F := if a.toInt < 0 then 0 else 1
  have hq : q = if 0 ≤ a.toInt then 1 else 0 := by
    simp only [q, ← not_lt, ite_not]
  obtain ⟨q0, q1, q2⟩ := gate_not (b := q) rfl sign
  obtain ⟨t0, t1, t2, t3, hw, k0, k1, k2, k3, fall⟩ := target_witness n c hq hn
  obtain ⟨m, hm⟩ := pc_witness hd hn
  obtain ⟨k, hk⟩ := pc_witness hw lt
  obtain ⟨ht0, ht1, ht2, ht3⟩ := bounds hw
  have e1 := reduced ht0 ht1 ht2 ht3
  have e2 := reduced (digit_le n.toNat) (digit_le (n.toNat / 256)) (digit_le (n.toNat / 65536))
    (digit_le (n.toNat / 16777216))
  rw [hw.2] at e1
  rw [hd.2] at e2
  have nonzero : pc (if 0 ≤ a.toInt then n + c else n + 4) ≠ 0 := by
    intro h
    refine ht (pc_injective lt (by decide) (h.trans ?_))
    rw [pc, zero_nat, Nat.cast_zero]
  have z0 : flag zero * x0 = 0 ∧ flag zero * x1 = 0 ∧ flag zero * x2 = 0 ∧ flag zero * x3 = 0 := by
    cases zero
    · simp [flag]
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_limbs (ha0 rfl ▸ ha)
      simp
  casesm* _ ∧ _
  refine ⟨
    { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := digit c.toNat,
      v6 := digit (c.toNat / 256), v7 := digit (c.toNat / 65536),
      v8 := digit (c.toNat / 16777216), v9 := flag zero, v10 := x0, v11 := x1, v12 := x2,
      v13 := x3, v14 := x0, v15 := x1, v16 := x2, v17 := x3, v18 := 0, v19 := y0, v20 := y1,
      v21 := y2, v22 := y3, v23 := 0, v24 := 0, v25 := digit n.toNat,
      v26 := digit (n.toNat / 256), v27 := digit (n.toNat / 65536),
      v28 := digit (n.toNat / 16777216), v29 := m, v30 := t0, v31 := t1, v32 := t2, v33 := t3,
      v34 := k, v35 := (pc (if 0 ≤ a.toInt then n + c else n + 4))⁻¹, v42 := q, v43 := f,
      v44 := i, v45 := g, v46 := j, v47 := f * g, v48 := s, v49 := (1 - s) * (1 - f * g),
      v379 := 5, v380 := pc n, v381 := pc (if 0 ≤ a.toInt then n + c else n + 4), v382 := r,
      v383 := 0, v384 := pc n }, ?_, rfl, ha, hb, hc, rfl, rfl⟩
  simp only [constraints, constraints_0, constraints_1]
  repeat' apply And.intro
  all_goals first | with_reducible assumption | exact digit_le _ | exact sub_self _ |
    (rw [e1, mul_inv_cancel₀ nonzero, sub_self]) | (rw [q2, mul_zero]) | (rw [e1, sub_self]) |
    (rw [e2, sub_self]) | decide
end

end ZirenDet.Bridge.Integer
