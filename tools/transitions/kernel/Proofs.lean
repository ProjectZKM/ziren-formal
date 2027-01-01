import Queries

namespace Kernel

set_option maxHeartbeats 2000000

-- Factor the validity guard before looking at either encoding of a transition.
-- States are bounded only under that guard. The action is still any integer.
private theorem aligned {p q r t : Prop} (bounds : p ↔ q) (body : q → (r ↔ t)) :
    p ∧ r ↔ q ∧ t :=
  ⟨fun ⟨a, b⟩ => ⟨bounds.mp a, (body (bounds.mp a)).mp b⟩,
   fun ⟨a, b⟩ => ⟨bounds.mpr a, (body a).mpr b⟩⟩

private theorem tick_eq (x y : Int) : x + y = 1 ↔ x = 1 - y := by omega

-- The row compiler groups argument fields. Indexed records place the two
-- labels before their corresponding payloads.
private theorem arg_layout (label x y obs fields : Prop) :
    (label ∧ x ∧ y) ∧ (obs ∧ fields) ↔ label ∧ obs ∧ x ∧ y ∧ fields :=
  ⟨fun ⟨⟨l, a, b⟩, o, f⟩ => ⟨l, o, a, b, f⟩, fun ⟨l, o, a, b, f⟩ => ⟨⟨l, a, b⟩, o, f⟩⟩

/-- Three actions on four states. Choice 3 denotes a stutter. -/
theorem goat_unsat : goat_equivalence := by
  dsimp only [goat_equivalence]
  intro choice _ _ state
  iterate 25 intro _
  rintro (opening | relation)
  · apply opening
    simp only [and_assoc, and_comm, and_left_comm]
  apply relation
  apply aligned
  · constructor <;> intro h <;> omega
  intro valid
  by_cases idle : choice = 3
  · subst choice
    simp [eq_comm]
  by_cases legal : 0 ≤ choice ∧ choice < 3
  · have choices : choice = 0 ∨ choice = 1 ∨ choice = 2 := by omega
    have states : state = 0 ∨ state = 1 ∨ state = 2 ∨ state = 3 := by omega
    rcases states with rfl | rfl | rfl | rfl <;>
      rcases choices with rfl | rfl | rfl <;>
      simp [tick_eq, arg_layout]
  · have h0 : choice ≠ 0 := by omega
    have h1 : choice ≠ 1 := by omega
    have h2 : choice ≠ 2 := by omega
    have invalid : ¬ 0 ≤ choice ∨ ¬ choice < 3 := by omega
    rcases invalid with lo | hi
    · simp [idle, h0, h1, h2, lo]
    · simp [idle, h0, h1, h2, hi]

/-- Four actions on four states. Choice 4 denotes a stutter. -/
theorem metis_unsat : metis_equivalence := by
  dsimp only [metis_equivalence]
  intro choice _ _ state
  iterate 21 intro _
  rintro (opening | relation)
  · apply opening
    rfl
  apply relation
  apply aligned
  · constructor <;> intro h <;> omega
  intro valid
  by_cases idle : choice = 4
  · subst choice
    simp [eq_comm]
  by_cases legal : 0 ≤ choice ∧ choice < 4
  · have choices : choice = 0 ∨ choice = 1 ∨ choice = 2 ∨ choice = 3 := by omega
    have states : state = 0 ∨ state = 1 ∨ state = 2 ∨ state = 3 := by omega
    rcases states with rfl | rfl | rfl | rfl <;>
      rcases choices with rfl | rfl | rfl | rfl <;>
      simp [tick_eq]
  · have h0 : choice ≠ 0 := by omega
    have h1 : choice ≠ 1 := by omega
    have h2 : choice ≠ 2 := by omega
    have h3 : choice ≠ 3 := by omega
    have invalid : ¬ 0 ≤ choice ∨ ¬ choice < 4 := by omega
    rcases invalid with lo | hi
    · simp [idle, h0, h1, h2, h3, lo]
    · simp [idle, h0, h1, h2, h3, hi]

end Kernel
