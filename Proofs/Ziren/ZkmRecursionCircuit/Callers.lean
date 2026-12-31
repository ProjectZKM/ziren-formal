module

public import Extraction.Ziren.ZkmRecursionCircuit.Callers
public import Proofs.Ziren.ZkmRecursionCircuit.AssertComplete

open Spec.Ziren zkm_recursion_circuit.machine FeltAssertion
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F : Type} [Field F]

public theorem commit_eq (m : Caller) (p : Row F) : commit m p = published m p := by
  cases m <;> try rfl
  funext i
  simp [commit, published, rootStatement, i.isLt]

public theorem flag_eq (m : Caller) (p : Row F) :
    checkedFlag m p = p completionSlot ∧ commit m p completionSlot = checkedFlag m p := by
  cases m <;> constructor <;> rfl

public theorem guard_iff (g : RootCheck) (p : Row F) :
    rootGuard g p ↔ p completionSlot = 1 := by
  cases g <;> simp [rootGuard, shrinkGuard, completionSlot]

/-- The consumer sees the same completion field. Other fields may be hidden
by the statement projection. Completion always refers to the pre-commit row. -/
public theorem root_complete_iff (m : Caller) (g : RootCheck) (p seen : Row F)
    (link : seen completionSlot = commit m p completionSlot) :
    AllHold (assert_complete (boundary p) (checkedFlag m p)) ∧ rootGuard g seen ↔
      checkedFlag m p = 1 ∧ Complete (boundary p) := by
  rw [assert_complete_iff, guard_iff, link, (flag_eq m p).2]
  constructor
  · rintro ⟨h, h1⟩
    exact h.resolve_left (by simp [h1])
  · rintro ⟨h1, h⟩
    exact ⟨Or.inr ⟨h1, h⟩, h1⟩

end Proofs.Ziren.ZkmRecursionCircuit
