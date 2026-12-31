import Projects.Ziren.ZkmCoreMachine.Integer.Shift

/-! Membership of field messages in the extracted Byte and Range tables. Each lookup shape of
the instruction chips is equivalent to the facts that Picus states for it. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.Alu
open Ziren.Lookup (InTable Message)

/-- Table membership of the five fields of a byte message. -/
def Member : List F → Prop
  | [tag, a, r, b, c] => InTable ⟨tag.val, a.val, r.val, b.val, c.val⟩
  | _ => False

theorem range_table (b c : F) : Member [4, 0, 0, b, c] ↔ b.val ≤ 255 ∧ c.val ≤ 255 :=
  (Ziren.Lookup.u8_iff _ _).trans (by omega)

theorem half_table (a : F) : Member [8, a, 0, 0, 0] ↔ a.val ≤ 65535 :=
  (Ziren.Lookup.u16_iff _).trans (by omega)

theorem width_table (a : F) : Member [10, a, 0, 10, 0] ↔ a.val ≤ 1023 :=
  (Ziren.Lookup.range_iff _ _).trans (by rw [show (10 : F).val = 10 from rfl]; omega)

/-- The MSB lookup returns bit seven of a byte. -/
theorem sign_table (m b : F) : Member [7, m, 0, b, 0] ↔ b.val ≤ 255 ∧
    ∃ r : F, m * (m - 1) = 0 ∧ r.val ≤ 127 ∧ b - (m * 128 + r) = 0 := by
  constructor
  · rintro (⟨x, y, op, h⟩ | ⟨v, width, _, _, h⟩)
    · have s := Ziren.Lookup.high_bit x y
      cases op <;> simp only [Ziren.Lookup.byte, Message.mk.injEq] at h s <;>
        try exact absurd h.1 (by decide)
      obtain ⟨_, hm, _, hb, _⟩ := h
      have lt := x.isLt
      rw [← hm] at s
      refine ⟨by omega, ((b.val % 128 : ℕ) : F), ?_, by rw [val_nat (by omega)]; omega, ?_⟩
      · have : m.val = 0 ∨ m.val = 1 := by omega
        rcases this with h | h
        · rw [(ZMod.val_eq_zero m).mp h, zero_mul]
        · rw [show m = 1 from ZMod.val_injective KB (h.trans rfl), sub_self, mul_zero]
      · have e : b.val = m.val * 128 + b.val % 128 := by omega
        have := congrArg (fun n : ℕ => (n : F)) e
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at this
        exact sub_eq_zero.mpr this
    · exact absurd (congrArg Message.tag h) (by simp [Ziren.Lookup.rangeRow]; decide)
  · rintro ⟨hb, r, hm, hr, e⟩
    refine Or.inl ⟨.ofNat 8 b.val, 0, .MSB, ?_⟩
    have s := Ziren.Lookup.high_bit (.ofNat 8 b.val) 0
    have xb : (BitVec.ofNat 8 b.val).toNat = b.val := by simp; omega
    have v : b.val = m.val * 128 + r.val := by
      have := bit_val_le hm
      have : (b.val : ℤ) = m.val * 128 + r.val := by
        refine exact ?_ (by omega) (by omega)
        push_cast [ZMod.natCast_zmod_val]
        linear_combination e
      omega
    rw [xb] at s
    simp only [Ziren.Lookup.byte, Message.mk.injEq, xb] at s ⊢
    refine ⟨by decide, ?_, by decide, trivial, by decide⟩
    rw [s]
    omega

/-- An LTU lookup with the constant result one is a strict comparison of two bytes. -/
theorem less_table (b c : F) : Member [6, 1, 0, b, c] ↔
    b.val ≤ 255 ∧ c.val ≤ 255 ∧ b.val < c.val := by
  refine (ltu_table 1 b c).trans ?_
  simp

theorem compare_table (s b c : F) : Member [6, s, 0, b, c] ↔
    b.val ≤ 255 ∧ c.val ≤ 255 ∧ s * (s - 1) = 0 ∧ (s - 1 = 0 ↔ b.val < c.val) := ltu_table s b c

theorem seven_table (m b : F) : Member [0, m, 0, b, 127] ↔ b.val ≤ 255 ∧ m.val ≤ 255 ∧
    m.val < 128 ∧ ∃ h : F, h * (h - 1) = 0 ∧ b - (h * 128 + m) = 0 := mask_table m b

/-! Forms used by the generated membership proofs. -/

/-- Equality of a generated field and a sent field once the multiplicity `h` is one. -/
macro "link!" s:term:max h:ident : term => `(by linear_combination ($s : F) * $h)

theorem next {m : F × List F} {l : List (F × List F)} (h : m.1 = 1 → Member m.2)
    (t : ∀ x ∈ l, x.1 = 1 → Member x.2) : ∀ x ∈ m :: l, x.1 = 1 → Member x.2 :=
  List.forall_mem_cons.mpr ⟨h, t⟩

theorem pull_le {x y : F} {n : ℕ} (e : x = y) (h : x.val ≤ n) : y.val ≤ n := e ▸ h

theorem pull_lt {x y : F} {n : ℕ} (e : x = y) (h : x.val < n) : y.val < n := e ▸ h

theorem below {b c : F} {n : ℕ} (e : c.val = n) (h : b.val < n) : b.val < c.val := e ▸ h

theorem pull_zero {x y : F} (e : x = y) (h : x = 0) : y = 0 := e ▸ h

theorem pull_iff {x y z s b c : F} (e : x - 1 = s - 1) (f : y = b) (g : z = c)
    (h : x - 1 = 0 ↔ y.val < z.val) : s - 1 = 0 ↔ b.val < c.val := by rwa [← e, ← f, ← g]

theorem pull_less {x y s t : F} (e : x = s) (f : y = t) (h : x.val < y.val) : s.val < t.val :=
  e ▸ f ▸ h

theorem u8_member {b c : F} (hb : b.val ≤ 255) (hc : c.val ≤ 255) : Member [4, 0, 0, b, c] :=
  (range_table b c).mpr ⟨hb, hc⟩

theorem u16_member {a : F} (h : a.val ≤ 65535) : Member [8, a, 0, 0, 0] := (half_table a).mpr h

theorem clock_member {a : F} (h : a.val ≤ 1023) : Member [10, a, 0, 10, 0] := (width_table a).mpr h

theorem sign_member {m b r : F} (hm : m * (m - 1) = 0) (hr : r.val ≤ 127)
    (e : b - (m * 128 + r) = 0) : Member [7, m, 0, b, 0] := by
  refine (sign_table m b).mpr ⟨?_, r, hm, hr, e⟩
  rcases bit hm with rfl | rfl
  · rw [show b = r by linear_combination e]
    omega
  · rw [show b = ((128 + r.val : ℕ) : F) by push_cast [ZMod.natCast_zmod_val]; linear_combination e,
      val_nat (by omega)]
    omega

theorem mask_member {m b h : F} (hb : b.val ≤ 255) (hm : m.val ≤ 255) (lt : m.val < 128)
    (hh : h * (h - 1) = 0) (e : b - (h * 128 + m) = 0) : Member [0, m, 0, b, 127] :=
  (seven_table m b).mpr ⟨hb, hm, lt, h, hh, e⟩

theorem less_member {b c : F} (hb : b.val ≤ 255) (hc : c.val ≤ 255) (lt : b.val < c.val) :
    Member [6, 1, 0, b, c] := (less_table b c).mpr ⟨hb, hc, lt⟩

theorem compare_member {s b c : F} (hb : b.val ≤ 255) (hc : c.val ≤ 255) (hs : s * (s - 1) = 0)
    (lt : s - 1 = 0 ↔ b.val < c.val) : Member [6, s, 0, b, c] :=
  (compare_table s b c).mpr ⟨hb, hc, hs, lt⟩

theorem shift_member {x0 x1 x2 x3 b c a r : F} (e0 : x0 = b) (e1 : x1 = c) (e2 : x2 = a)
    (e3 : x3 = r) (h : InTable ⟨5, x2.val, x3.val, x0.val, x1.val⟩) : Member [5, a, r, b, c] := by
  subst e0 e1 e2 e3
  exact h

theorem bitwise_member {k : Ziren.Lookup.Selector} {x0 x1 x2 b c a t : F} (e0 : x0 = b)
    (e1 : x1 = c) (e2 : x2 = a) (h : InTable (Ziren.Lookup.bitwise x2.val x0.val x1.val k))
    (tag : (Ziren.Lookup.bitwise x2.val x0.val x1.val k).tag = t.val := by rfl) :
    Member [t, a, 0, b, c] := by
  subst e0 e1 e2
  rw [Member, ← tag]
  cases k <;> exact h

end ZirenDet.Bridge.Integer
