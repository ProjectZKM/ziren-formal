import Projects.Ziren.ZkmCoreMachine.Alu.Extraction
import Projects.Ziren.ZkmCoreMachine.Alu.Tables

/-! Opcode encodings, table lookups and limb weights projected from the Rust source. -/

namespace ZirenDet.Bridge.Alu
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)
open Ziren.Lookup (InTable)

/-- A Bitwise row is padding or has one active selector, and its frame sends
the opcode of that instruction. -/
theorem bitwise_opcode (w : Chips.Bitwise.top.W) (h : Chips.Bitwise.top.constraints w) :
    (Chips.Bitwise.top.outputs w = [0, 0, 0, 0] ∧ bitwiseOpcode w = 0) ∨
    (Chips.Bitwise.top.outputs w = [1, 0, 0, 0] ∧ bitwiseOpcode w = (Isa.Opc.NOR : ℕ)) ∨
    (Chips.Bitwise.top.outputs w = [0, 1, 0, 0] ∧ bitwiseOpcode w = (Isa.Opc.XOR : ℕ)) ∨
    (Chips.Bitwise.top.outputs w = [0, 0, 1, 0] ∧ bitwiseOpcode w = (Isa.Opc.OR : ℕ)) ∨
    (Chips.Bitwise.top.outputs w = [0, 0, 0, 1] ∧ bitwiseOpcode w = (Isa.Opc.AND : ℕ)) := by
  obtain ⟨_, x, o, a, n, s, _⟩ := h
  have total := bit s
  rcases bit x with x | x <;> rcases bit o with o | o <;> rcases bit a with a | a <;>
    rcases bit n with n | n <;>
    simp only [Chips.Bitwise.top.outputs, bitwiseOpcode, x, o, a, n] at total ⊢ <;>
    first | exact absurd total (by decide) | decide

/-- An Lt row is padding or has one active selector, and its frame sends the
opcode of that instruction. -/
theorem lt_opcode (w : Chips.Lt.top.W) (h : Chips.Lt.top.constraints w) :
    (Chips.Lt.top.outputs w = [0, 0] ∧ ltOpcode w = 0) ∨
    (Chips.Lt.top.outputs w = [1, 0] ∧ ltOpcode w = (Isa.Opc.SLT : ℕ)) ∨
    (Chips.Lt.top.outputs w = [0, 1] ∧ ltOpcode w = (Isa.Opc.SLTU : ℕ)) := by
  simp only [Chips.Lt.top.constraints, Chips.Lt.top.constraints_0] at h
  casesm* _ ∧ _
  have s := bit (x := w.v2) ‹_›
  have u := bit (x := w.v3) ‹_›
  have total := bit (x := w.v2 + w.v3) ‹_›
  rcases s with s | s <;> rcases u with u | u <;>
    simp only [Chips.Lt.top.outputs, ltOpcode, s, u] at total ⊢ <;>
    first | exact absurd total (by decide) | decide

/-- A real shift row sends the SLL opcode. -/
theorem sll_opcode : sllOpcode 1 = (Isa.Opc.SLL : ℕ) := by decide

/-- `toWord` uses the limb weights of `Word::reduce`. -/
theorem limb_weights (a b c d : F) :
    toWord [a, b, c, d] =
      BitVec.ofNat 32 (List.zipWith (· * ·) weights [a.val, b.val, c.val, d.val]).sum := by
  simp only [toWord, weights, List.foldr_cons, List.foldr_nil, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.sum_cons, List.sum_nil]
  congr 1
  omega

/-- The three comparison sends are in the Byte table exactly when the
arithmetic conditions of the generated rows hold. -/
theorem lt_sends (m b n c s x y : F) :
    (∀ e ∈ ltSends m.val b.val n.val c.val s.val x.val y.val, InTable e) ↔
    (b.val ≤ 255 ∧ m.val ≤ 255 ∧ m.val < 128 ∧
      ∃ h : F, h * (h - 1) = 0 ∧ b - (h * 128 + m) = 0) ∧
    (c.val ≤ 255 ∧ n.val ≤ 255 ∧ n.val < 128 ∧
      ∃ h : F, h * (h - 1) = 0 ∧ c - (h * 128 + n) = 0) ∧
    x.val ≤ 255 ∧ y.val ≤ 255 ∧ s * (s - 1) = 0 ∧ (s - 1 = 0 ↔ x.val < y.val) := by
  rw [← mask_table m b, ← mask_table n c, ← ltu_table s x y]
  simp only [ltSends, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rfl

/-- The range sends of a shift row bound the eight result and carry limbs. -/
theorem sll_sends (r0 r1 r2 r3 c0 c1 c2 c3 : F) :
    (∀ e ∈ sllSends #v[r0.val, r1.val, r2.val, r3.val] #v[c0.val, c1.val, c2.val, c3.val],
      InTable e) ↔
    (r0.val ≤ 255 ∧ r1.val ≤ 255 ∧ r2.val ≤ 255 ∧ r3.val ≤ 255) ∧
      c0.val ≤ 255 ∧ c1.val ≤ 255 ∧ c2.val ≤ 255 ∧ c3.val ≤ 255 := by
  rw [← word_table, ← word_table]
  simp only [sllSends, List.mem_append, or_imp, forall_and]

theorem slt_lookups (w : Chips.Lt.Lt_is_slt.W) (h : Chips.Lt.Lt_is_slt.constraints w) :
    ∀ e ∈ ltSends w.v34.val w.v23.val w.v35.val w.v28.val w.v41.val w.v44.val w.v45.val,
      InTable e := by
  simp only [Chips.Lt.Lt_is_slt.constraints, Chips.Lt.Lt_is_slt.constraints_0] at h
  casesm* _ ∧ _
  exact (lt_sends _ _ _ _ _ _ _).mpr ⟨⟨‹_›, ‹_›, ‹_›, w.v343, ‹_›, ‹_›⟩,
    ⟨‹_›, ‹_›, ‹_›, w.v344, ‹_›, ‹_›⟩, ‹_›, ‹_›, ‹_›, ‹_›⟩

theorem sltu_lookups (w : Chips.Lt.Lt_is_sltu.W) (h : Chips.Lt.Lt_is_sltu.constraints w) :
    ∀ e ∈ ltSends w.v34.val w.v23.val w.v35.val w.v28.val w.v41.val w.v44.val w.v45.val,
      InTable e := by
  simp only [Chips.Lt.Lt_is_sltu.constraints, Chips.Lt.Lt_is_sltu.constraints_0] at h
  casesm* _ ∧ _
  exact (lt_sends _ _ _ _ _ _ _).mpr ⟨⟨‹_›, ‹_›, ‹_›, w.v348, ‹_›, ‹_›⟩,
    ⟨‹_›, ‹_›, ‹_›, w.v349, ‹_›, ‹_›⟩, ‹_›, ‹_›, ‹_›, ‹_›⟩

theorem sll_lookups (w : Chips.ShiftLeft.ShiftLeft.W)
    (h : Chips.ShiftLeft.ShiftLeft.constraints w) :
    ∀ e ∈ sllSends #v[w.v19.val, w.v20.val, w.v21.val, w.v22.val]
      #v[w.v23.val, w.v24.val, w.v25.val, w.v26.val], InTable e := by
  simp only [Chips.ShiftLeft.ShiftLeft.constraints, Chips.ShiftLeft.ShiftLeft.constraints_1] at h
  casesm* _ ∧ _
  exact (sll_sends _ _ _ _ _ _ _ _).mpr ⟨⟨‹_›, ‹_›, ‹_›, ‹_›⟩, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- The seven operations of the pinned ISA in terms of integers and single bits. -/
theorem semantics (b c : Isa.W) :
    Isa.alu Isa.Opc.SLT b c = (if b.toInt < c.toInt then 1 else 0) ∧
    Isa.alu Isa.Opc.SLTU b c = (if b.toNat < c.toNat then 1 else 0) ∧
    Isa.alu Isa.Opc.SLL b c = BitVec.ofNat 32 (b.toNat * 2 ^ (c.toNat % 32)) ∧
    ∀ i < 32,
      (Isa.alu Isa.Opc.AND b c).getLsbD i = (b.getLsbD i && c.getLsbD i) ∧
      (Isa.alu Isa.Opc.OR b c).getLsbD i = (b.getLsbD i || c.getLsbD i) ∧
      (Isa.alu Isa.Opc.XOR b c).getLsbD i = (b.getLsbD i ^^ c.getLsbD i) ∧
      (Isa.alu Isa.Opc.NOR b c).getLsbD i = !(b.getLsbD i || c.getLsbD i) := by
  have slt : Isa.alu Isa.Opc.SLT b c = if b.slt c then 1 else 0 := rfl
  have sltu : Isa.alu Isa.Opc.SLTU b c = if b.ult c then 1 else 0 := rfl
  have sll : Isa.alu Isa.Opc.SLL b c = b <<< (c.extractLsb' 0 5).toNat := rfl
  have and : Isa.alu Isa.Opc.AND b c = b &&& c := rfl
  have or : Isa.alu Isa.Opc.OR b c = b ||| c := rfl
  have xor : Isa.alu Isa.Opc.XOR b c = b ^^^ c := rfl
  have nor : Isa.alu Isa.Opc.NOR b c = ~~~(b ||| c) := rfl
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · simp only [slt, BitVec.slt_iff_toInt_lt]
  · simp only [sltu, BitVec.ult_iff_toNat_lt]
  · apply BitVec.eq_of_toNat_eq
    rw [sll, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero]
  · simp [and, or, xor, nor, hi]

end ZirenDet.Bridge.Alu
