import Projects.Ziren.ZkmCoreMachine.Lookup.Extraction

/-! Canonical natural numbers represent field values after lifting. Interaction
multiplicities are ordinary counts in one shard. -/
namespace Ziren.Lookup

/-- Row zero of Range duplicates the valid pair (0,0). -/
def InTable (m : Message) : Prop :=
  (∃ (x y : BitVec 8) (op : ByteOp), m = byte x y op) ∨
  (∃ a bits, bits ≤ maxBits ∧ a < 2 ^ bits ∧ m = rangeRow a bits)

theorem range_padding : InTable (rangeRow 0 0) :=
  Or.inr ⟨0, 0, Nat.zero_le _, by decide, rfl⟩

theorem slot_bounds {a bits : Nat} (width : bits ≤ maxBits) (bound : a < 2 ^ bits) :
    0 < slot a bits ∧ slot a bits < rangeHeight := by
  have pos := Nat.two_pow_pos bits
  have limit := Nat.pow_le_pow_right (n := 2) (by decide) width
  simp only [slot, rangeHeight, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]
  omega

private theorem before {a b i j : Nat} (bound : a < 2 ^ i) (lt : i < j) :
    slot a i < slot b j := by
  have h : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) lt
  simp only [slot, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ] at *
  omega

theorem slot_unique {a b i j : Nat} (ha : a < 2 ^ i) (hb : b < 2 ^ j)
    (eq : slot a i = slot b j) : a = b ∧ i = j := by
  have h : i = j := by
    have x (lt : i < j) := before (b := b) ha lt
    have y (lt : j < i) := before (b := a) hb lt
    omega
  subst j
  simp [slot] at eq
  exact ⟨eq, rfl⟩

private theorem cover (width : Nat) {n : Nat} (pos : 0 < n) (limit : n < 2 ^ (width+1)) :
    ∃ a bits, bits ≤ width ∧ a < 2 ^ bits ∧ n = slot a bits := by
  induction width with
  | zero =>
    exact ⟨0, 0, Nat.le_refl _, by decide, show n = 1 by omega⟩
  | succ w ih =>
    by_cases lt : n < 2 ^ (w + 1)
    · obtain ⟨a, bits, bound, fits, eq⟩ := ih lt
      exact ⟨a, bits, Nat.le_succ_of_le bound, fits, eq⟩
    · refine ⟨n - 2 ^ (w+1), w+1, Nat.le_refl _, ?_, ?_⟩
      · rw [Nat.pow_succ] at limit
        omega
      · simp only [slot, Nat.shiftLeft_eq, Nat.one_mul]
        omega

theorem slot_coverage {n : Nat} (pos : 0 < n) (limit : n < rangeHeight) :
    ∃ a bits, bits ≤ maxBits ∧ a < 2 ^ bits ∧ n = slot a bits :=
  cover maxBits pos limit

theorem range_iff (a bits : Nat) :
    InTable ⟨10, a, 0, bits, 0⟩ ↔ bits ≤ 10 ∧ a < 2 ^ bits := by
  constructor
  · rintro (⟨x, y, k, h⟩ | ⟨v, width, w, bound, h⟩)
    · cases k <;> simp [byte] at h
    · cases h
      exact ⟨w, bound⟩
  · exact fun ⟨w, bound⟩ => Or.inr ⟨a, bits, w, bound, rfl⟩

theorem u8_iff (b c : Nat) : InTable ⟨4, 0, 0, b, c⟩ ↔ b < 256 ∧ c < 256 := by
  constructor
  · rintro (⟨x, y, k, h⟩ | ⟨v, width, _, _, h⟩)
    · cases k <;> simp [byte] at h
      rw [h.1, h.2]
      exact ⟨x.isLt, y.isLt⟩
    · simp [rangeRow] at h
  · rintro ⟨hb, hc⟩
    refine Or.inl ⟨BitVec.ofNat 8 b, BitVec.ofNat 8 c, .U8Range, ?_⟩
    simp [byte, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

theorem u16_iff (a : Nat) : InTable ⟨8, a, 0, 0, 0⟩ ↔ a < 65536 := by
  constructor
  · rintro (⟨x, y, k, h⟩ | ⟨v, width, _, _, h⟩)
    · cases k <;> simp [byte, Nat.shiftLeft_eq] at h
      have := x.isLt
      have := y.isLt
      omega
    · simp [rangeRow] at h
  · intro h
    refine Or.inl ⟨BitVec.ofNat 8 (a / 256), BitVec.ofNat 8 (a % 256), .U16Range, ?_⟩
    simp [byte, Nat.shiftLeft_eq]
    omega

/-- A one-hot selector chooses the intended byte operation. -/
def result (x y : BitVec 8) : Selector → BitVec 8
  | .is_xor => x ^^^ y
  | .is_or => x ||| y
  | .is_and => x &&& y
  | .is_nor => ~~~(x ||| y)

set_option maxHeartbeats 1600000 in
theorem bitwise_iff (a b c : Nat) (k : Selector) :
    InTable (bitwise a b c k) ↔
    ∃ x y : BitVec 8, b = x.toNat ∧ c = y.toNat ∧ a = (result x y k).toNat := by
  constructor
  · rintro (⟨x, y, op, h⟩ | ⟨v, width, _, _, h⟩)
    · refine ⟨x, y, ?_⟩
      cases op <;> cases k <;> simp [bitwise, byte, result] at h ⊢ <;> exact ⟨h.2.1, h.2.2, h.1⟩
    · cases k <;> simp [rangeRow, bitwise] at h
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    left
    cases k
    · exact ⟨x, y, .XOR, rfl⟩
    · exact ⟨x, y, .OR, rfl⟩
    · exact ⟨x, y, .AND, rfl⟩
    · exact ⟨x, y, .NOR, rfl⟩

end Ziren.Lookup
