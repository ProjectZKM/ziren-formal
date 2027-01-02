import Projects.Ziren.ZkmCoreMachine.Agreement.Checker.Reasons
import Projects.Ziren.ZkmCoreMachine.Lookup.Bytes
import Projects.Ziren.ZkmCoreMachine.Lookup.Interactions

/-! The extracted Byte and Range tables have the facts that the extractor relies on. -/
namespace Ziren.Agreement
open Ziren.Lookup (InTable ByteOp)

/-- Membership in the extracted tables. -/
def InByteTable (op a r b c : Nat) : Prop := InTable ⟨op, a, r, b, c⟩

theorem cases {op a r b c : Nat} (h : InByteTable op a r b c) :
    (∃ (x y : BitVec 8) (o : ByteOp), ⟨op, a, r, b, c⟩ = Ziren.Lookup.byte x y o) ∨
      op = 10 ∧ a < 2 ^ b := by
  rcases h with h | ⟨v, w, _, hv, h⟩
  · exact Or.inl h
  · simp only [Ziren.Lookup.rangeRow, Ziren.Lookup.Message.mk.injEq] at h
    obtain ⟨rfl, rfl, _, rfl, _⟩ := h
    exact Or.inr ⟨rfl, hv⟩

theorem byteTable : ByteTable InByteTable where
  first {op a r b c} h := by
    rcases cases h with ⟨x, y, o, e⟩ | ⟨rfl, bound⟩
    · have hx := x.isLt
      have hy := y.isLt
      cases o <;> simp only [Ziren.Lookup.byte, Ziren.Lookup.Message.mk.injEq] at e <;>
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      case AND => exact Nat.le_of_lt_succ (BitVec.isLt _)
      case OR => exact Nat.le_of_lt_succ (BitVec.isLt _)
      case XOR => exact Nat.le_of_lt_succ (BitVec.isLt _)
      case SLL => exact Nat.le_of_lt_succ (BitVec.isLt _)
      case U8Range => exact Nat.zero_le _
      case ShrCarry => exact Nat.le_of_lt_succ (BitVec.isLt _)
      case LTU => change (if x < y then 1 else 0) ≤ 1; split <;> decide
      case MSB => change (if _ then 1 else 0) ≤ 1; split <;> decide
      case U16Range =>
        change (x.toNat <<< 8) + y.toNat ≤ 65535
        rw [Nat.shiftLeft_eq]; omega
      case NOR => exact Nat.le_of_lt_succ (BitVec.isLt _)
    · exact Nat.le_sub_one_of_lt bound
  left {op a r b c} h ne := by
    rcases cases h with ⟨x, y, o, e⟩ | ⟨rfl, h⟩
    · have hx := x.isLt
      cases o <;> simp only [Ziren.Lookup.byte, Ziren.Lookup.Message.mk.injEq] at e <;>
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      case U16Range => exact Nat.le_refl 0
      all_goals exact Nat.le_of_lt_succ hx
    · exact absurd rfl ne
  right {op a r b c} h ne := by
    rcases cases h with ⟨x, y, o, e⟩ | ⟨rfl, h⟩
    · have hy := y.isLt
      cases o <;> simp only [Ziren.Lookup.byte, Ziren.Lookup.Message.mk.injEq] at e <;>
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      case U16Range => exact Nat.le_refl 0
      case MSB => exact Nat.zero_le _
      all_goals exact Nat.le_of_lt_succ hy
    · exact absurd rfl ne
  and {a r b c} h := by
    rcases cases h with ⟨x, y, o, e⟩ | ⟨h, _⟩
    · cases o <;> simp [Ziren.Lookup.byte] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rfl
    · exact absurd h (by decide)
  less {a r b c} h := by
    rcases cases h with ⟨x, y, o, e⟩ | ⟨h, _⟩
    · cases o <;> simp [Ziren.Lookup.byte] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rfl
    · exact absurd h (by decide)
  high {a r b c} h := by
    rcases cases h with ⟨x, y, o, e⟩ | ⟨h, _⟩
    · have hb := Ziren.Lookup.high_bit x y
      cases o <;> simp only [Ziren.Lookup.byte, Ziren.Lookup.Message.mk.injEq] at e hb
      case MSB => obtain ⟨_, rfl, rfl, rfl, rfl⟩ := e; exact hb
      all_goals exact absurd e.1 (by decide)
    · exact absurd h (by decide)
  zero := ⟨Or.inl ⟨0, 0, .AND, by decide⟩, Or.inl ⟨0, 0, .OR, by decide⟩,
    Or.inl ⟨0, 0, .XOR, by decide⟩, Or.inl ⟨0, 0, .NOR, by decide⟩, Or.inl ⟨0, 0, .ShrCarry, by decide⟩⟩

/-- The premise on the Byte lookups of a row from the balance of the Byte bus of its shard:
the bus holds the tuple of every active Byte lookup. -/
theorem byte_premise {c : Chip} {p m v : Nat → F} (bus : Ziren.Lookup.ByteBus)
    (sent : ∀ l ∈ c.lookups, l.sent = true → l.shared = false → l.kind = 4 →
      l.mult.value p m v ≠ 0 → ∃ o a r b e : F,
        l.values.map (fun x => x.value p m v) = [o, a, r, b, e] ∧
          (⟨o.val, a.val, r.val, b.val, e.val⟩ : Ziren.Lookup.Message) ∈ bus.sent) :
    ∀ l ∈ c.lookups, l.sent = true → l.shared = false → l.kind = 4 → l.mult.value p m v ≠ 0 →
      Member InByteTable (l.values.map fun x => x.value p m v) := by
  intro l h h1 h2 h3 h4
  obtain ⟨o, a, r, b, e, eq, mem⟩ := sent l h h1 h2 h3 h4
  rw [eq]
  exact Ziren.Lookup.supported bus mem

end Ziren.Agreement
