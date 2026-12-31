import Projects.Ziren.ZkmCoreMachine.AddSub.AddSub

/-! Every pair of 32-bit operands occurs in a satisfying row of each specialised relation.
The statement is local to one chip. It leaves the external bus and trace obligations open. -/

namespace ZirenDet.Bridge.AddSub
open ZirenDet.Chips.AddSub

private theorem splitByte (v : ℕ) : ∃ x : F, x.val ≤ 255 ∧ v = x.val + 256 * (v / 256) := by
  refine ⟨↑(v % 256), ?_⟩
  rw [ZMod.val_natCast_of_lt (show v % 256 < KB by unfold KB; omega)]
  omega

private theorem splitWord (x : Isa.W) :
    ∃ x0 x1 x2 x3 : F, x0.val ≤ 255 ∧ x1.val ≤ 255 ∧ x2.val ≤ 255 ∧ x3.val ≤ 255 ∧
      toWord [x0,x1,x2,x3] = x := by
  obtain ⟨x0,h0,e0⟩ := splitByte x.toNat
  obtain ⟨x1,h1,e1⟩ := splitByte (x.toNat / 256)
  obtain ⟨x2,h2,e2⟩ := splitByte (x.toNat / 256 / 256)
  obtain ⟨x3,h3,e3⟩ := splitByte (x.toNat / 256 / 256 / 256)
  refine ⟨x0,x1,x2,x3,h0,h1,h2,h3,?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [toWord, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  have := BitVec.toNat_lt_twoPow_of_le (x := x) (show 32 ≤ 32 by decide)
  omega

private theorem carryWitness {b c i : F} (hb : b.val ≤ 255) (hc : c.val ≤ 255)
    (hi : i.val ≤ 1) :
    ∃ a : F, a.val ≤ 255 ∧
      let k := (b + c - a + i) * (256 : F)⁻¹
      k * (k - 1) = 0 := by
  obtain ⟨a,ha,he⟩ := splitByte (b.val + c.val + i.val)
  refine ⟨a,ha,?_⟩
  dsimp only
  have hk : (b + c - a + i) * (256 : F)⁻¹ = ↑((b.val + c.val + i.val) / 256) := by
    apply (mul_inv_eq_iff_eq_mul₀ c256_ne).mpr
    have h := congrArg (fun n : ℕ => (n : F)) he
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at h
    linear_combination h
  rw [hk]
  have : (b.val + c.val + i.val) / 256 = 0 ∨ (b.val + c.val + i.val) / 256 = 1 := by omega
  rcases this with h | h <;> simp [h]

private theorem wordWitness {b0 b1 b2 b3 c0 c1 c2 c3 : F}
    (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255) (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255)
    (hc0 : c0.val ≤ 255) (hc1 : c1.val ≤ 255) (hc2 : c2.val ≤ 255) (hc3 : c3.val ≤ 255) :
    ∃ a0 a1 a2 a3 : F,
      a0.val ≤ 255 ∧ a1.val ≤ 255 ∧ a2.val ≤ 255 ∧ a3.val ≤ 255 ∧
      let k0 := (b0 + c0 - a0) * (256 : F)⁻¹
      let k1 := (b1 + c1 - a1 + k0) * (256 : F)⁻¹
      let k2 := (b2 + c2 - a2 + k1) * (256 : F)⁻¹
      let k3 := (b3 + c3 - a3 + k2) * (256 : F)⁻¹
      k0 * (k0 - 1) = 0 ∧ k1 * (k1 - 1) = 0 ∧ k2 * (k2 - 1) = 0 ∧ k3 * (k3 - 1) = 0 := by
  obtain ⟨a0,ha0,h0⟩ := carryWitness hb0 hc0 (i := 0) (by decide)
  simp only [add_zero] at h0
  obtain ⟨a1,ha1,h1⟩ := carryWitness hb1 hc1 (bit_val_le h0)
  obtain ⟨a2,ha2,h2⟩ := carryWitness hb2 hc2 (bit_val_le h1)
  obtain ⟨a3,ha3,h3⟩ := carryWitness hb3 hc3 (bit_val_le h2)
  exact ⟨a0,a1,a2,a3,ha0,ha1,ha2,ha3,h0,h1,h2,h3⟩

open AddSub_is_add in
/-- ADD admits a satisfying local row for all register operands. -/
theorem add_exists (b c : Isa.W) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = 0 ∧
      toWord (in_mem_read_0_val w) = b ∧ toWord (in_mem_read_1_val w) = c ∧
      toWord (out_mem_write_2_val w) = Isa.alu Isa.Opc.ADD b c := by
  obtain ⟨b0,b1,b2,b3,hb0,hb1,hb2,hb3,hb⟩ := splitWord b
  obtain ⟨c0,c1,c2,c3,hc0,hc1,hc2,hc3,hc⟩ := splitWord c
  obtain ⟨a0,a1,a2,a3,ha0,ha1,ha2,ha3,h0,h1,h2,h3⟩ :=
    wordWitness hb0 hb1 hb2 hb3 hc0 hc1 hc2 hc3
  let w : W := ⟨0,4,1,0, 0,0,0, 1,2,3,0, 0,0,0,0,
    a0,a1,a2,a3,0, b0,b1,b2,b3,0, c0,c1,c2,c3,0, 5,8,0⟩
  have hw : constraints w := by
    simp only [constraints, constraints_0, w, zero_mul, one_mul, true_and]
    repeat' apply And.intro
    all_goals first | assumption | decide
  refine ⟨w,hw,rfl,hb,hc,?_⟩
  rw [← hb, ← hc]
  exact add_computes_alu w hw rfl

open AddSub_is_sub in
/-- SUB admits a satisfying local row for all register operands. -/
theorem sub_exists (b c : Isa.W) :
    ∃ w : W, constraints w ∧ in_program_op_a_0 w = 0 ∧
      toWord (in_mem_read_0_val w) = b ∧ toWord (in_mem_read_1_val w) = c ∧
      toWord (out_mem_write_2_val w) = Isa.alu Isa.Opc.SUB b c := by
  obtain ⟨a0,a1,a2,a3,ha0,ha1,ha2,ha3,ha⟩ := splitWord (b - c)
  obtain ⟨c0,c1,c2,c3,hc0,hc1,hc2,hc3,hc⟩ := splitWord c
  obtain ⟨b0,b1,b2,b3,hb0,hb1,hb2,hb3,h0,h1,h2,h3⟩ :=
    wordWitness ha0 ha1 ha2 ha3 hc0 hc1 hc2 hc3
  let w : W := ⟨0,4,0,1, 0,0,0, 1,2,3,0, 0,0,0,0,
    a0,a1,a2,a3,0, b0,b1,b2,b3,0, c0,c1,c2,c3,0, 5,8,0⟩
  have hw : constraints w := by
    simp only [constraints, constraints_0, w, zero_mul, one_mul, true_and]
    repeat' apply And.intro
    all_goals first | assumption | decide
  refine ⟨w,hw,rfl,?_,hc,ha⟩
  have h := carries ha0 ha1 ha2 ha3 hc0 hc1 hc2 hc3 hb0 hb1 hb2 hb3 h0 h1 h2 h3 rfl rfl rfl rfl
  rw [ha, hc, BitVec.sub_add_cancel] at h
  exact h.symm

end ZirenDet.Bridge.AddSub
