import Projects.Ziren.ZkmCoreMachine.Alu.Word
import Projects.Ziren.ZkmCoreMachine.Lookup.Proofs

/-! The arithmetic form of each lookup in the generated rows is equivalent to
membership in the extracted Byte or Range table. -/

namespace ZirenDet.Bridge.Alu
open ZirenDet
open Ziren.Lookup (InTable Message)

/-- Table membership of the message `(LTU, s, 0, b, c)`. -/
theorem ltu_table (s b c : F) :
    InTable ⟨6, s.val, 0, b.val, c.val⟩ ↔
    b.val ≤ 255 ∧ c.val ≤ 255 ∧ s * (s - 1) = 0 ∧ (s - 1 = 0 ↔ b.val < c.val) := by
  constructor
  · rintro (⟨x, y, op, h⟩ | ⟨v, width, _, _, h⟩)
    · cases op <;> simp only [Ziren.Lookup.byte, Message.mk.injEq] at h <;> try omega
      obtain ⟨_, hs, _, hb, hc⟩ := h
      have := x.isLt
      have := y.isLt
      refine ⟨by omega, by omega, ?_⟩
      rw [hb, hc]
      simp only [BitVec.lt_def] at hs
      by_cases lt : x.toNat < y.toNat
      · have : s = 1 := ZMod.val_injective KB (by rw [hs, ite_eq_left lt]; decide)
        exact ⟨by simp [this], by simpa [this] using lt⟩
      · have : s = 0 := ZMod.val_injective KB (by rw [hs, ite_eq_right lt]; decide)
        exact ⟨by simp [this], by simpa [this, neg_eq_zero] using lt⟩
    · simp [Ziren.Lookup.rangeRow] at h
  · rintro ⟨hb, hc, hs, h⟩
    refine Or.inl ⟨.ofNat 8 b.val, .ofNat 8 c.val, .LTU, ?_⟩
    have xb : (BitVec.ofNat 8 b.val).toNat = b.val := by simp; omega
    have xc : (BitVec.ofNat 8 c.val).toNat = c.val := by simp; omega
    simp only [Ziren.Lookup.byte, BitVec.lt_def, xb, xc]
    rcases bit hs with rfl | rfl
    · have : ¬ b.val < c.val := by rw [← h]; decide
      simp [this]
    · have : b.val < c.val := by rw [← h]; decide
      simp only [this, ite_true]
      rfl

/-- Table membership of the sign-mask message `(AND, m, 0, b, 127)`. -/
theorem mask_table (m b : F) :
    InTable (Ziren.Lookup.bitwise m.val b.val 127 .is_and) ↔
    b.val ≤ 255 ∧ m.val ≤ 255 ∧ m.val < 128 ∧
      ∃ h : F, h * (h - 1) = 0 ∧ b - (h * 128 + m) = 0 := by
  have low : ∀ x : BitVec 8, (x &&& 127#8).toNat = x.toNat % 128 := by decide +kernel
  rw [Ziren.Lookup.bitwise_iff]
  constructor
  · rintro ⟨x, y, hb, hc, hm⟩
    obtain rfl : y = 127#8 := BitVec.eq_of_toNat_eq hc.symm
    simp only [Ziren.Lookup.result, low] at hm
    have := x.isLt
    refine ⟨by omega, by omega, by omega, ((b.val / 128 : ℕ) : F), ?_, ?_⟩
    · have : b.val / 128 = 0 ∨ b.val / 128 = 1 := by omega
      rcases this with h | h <;> simp [h]
    · have e : b.val = b.val / 128 * 128 + m.val := by omega
      have := congrArg (fun n : ℕ => (n : F)) e
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at this
      exact sub_eq_zero.mpr this
  · rintro ⟨hb, _, hm, h, hh, e⟩
    refine ⟨.ofNat 8 b.val, 127#8, by simp; omega, rfl, ?_⟩
    simp only [Ziren.Lookup.result, low, BitVec.toNat_ofNat]
    have v : b.val = h.val * 128 + m.val := by
      rw [sub_eq_zero.mp e]
      rcases bit hh with rfl | rfl
      · simp
      · have v : (128 : F).val = 128 := rfl
        have o : (1 : F).val = 1 := rfl
        rw [one_mul, ZMod.val_add_of_lt (by rw [v]; unfold KB; omega), v, o]
    omega

/-- Two U8 range messages cover the four limbs. -/
theorem word_table (a b c d : F) :
    (∀ m ∈ Ziren.Lookup.wordMessages #v[a.val, b.val, c.val, d.val], InTable m) ↔
    a.val ≤ 255 ∧ b.val ≤ 255 ∧ c.val ≤ 255 ∧ d.val ≤ 255 := by
  simp only [Ziren.Lookup.wordMessages, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Ziren.Lookup.u8_iff]
  simp only [Vector.get]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    exact ⟨Nat.le_of_lt_succ h0, Nat.le_of_lt_succ h1, Nat.le_of_lt_succ h2, Nat.le_of_lt_succ h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨Nat.lt_succ_of_le h0, Nat.lt_succ_of_le h1⟩, Nat.lt_succ_of_le h2, Nat.lt_succ_of_le h3⟩

/-- The timestamp and register-gap messages. -/
theorem clock_table (lo hi gap : F) :
    ((∀ m ∈ Ziren.Lookup.clockMessages lo.val hi.val, InTable m) ∧
      InTable (Ziren.Lookup.delayMessage gap.val)) ↔
    lo.val ≤ 65535 ∧ hi.val ≤ 1023 ∧ gap.val ≤ 65535 := by
  simp only [Ziren.Lookup.clockMessages, Ziren.Lookup.delayMessage, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Ziren.Lookup.u16_iff,
    Ziren.Lookup.range_iff, Ziren.Lookup.timestampBits]
  omega

end ZirenDet.Bridge.Alu
