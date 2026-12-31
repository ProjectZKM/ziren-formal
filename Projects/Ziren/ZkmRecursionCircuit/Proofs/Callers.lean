module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Callers
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.AssertComplete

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

/-- The argument, the checked field and the committed field agree. The
statement mode publishes exactly the specified projection. -/
public theorem caller_commit (m : Caller) (p : Row F) :
    commit m p = published m p ∧ checkedFlag m p = p completionSlot ∧
      commit m p completionSlot = checkedFlag m p :=
  ⟨commit_eq m p, flag_eq m p⟩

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

open BuilderIR

omit [Field F] in
private theorem all_compare (bits : Nat → F → Prop) (xs : List (FeltAssertion F)) :
    (∀ c ∈ xs.map Gate.compare, Gate.holds bits c) ↔ AllHold xs := by
  induction xs with
  | nil => simp [AllHold]
  | cons x xs ih =>
    cases x <;> rw [List.map_cons, List.forall_mem_cons, ih] <;> rfl

/-- Replay all completion instructions at the call boundary. A linked consumer
forces the committed flag to one, even for the projected statement. -/
public theorem root_replay_iff (m : Caller) (g : RootCheck) (p seen : Row F)
    (bits : Nat → F → Prop)
    (link : seen completionSlot = commit m p completionSlot) :
    (∀ c ∈ (run (Expr.eval id ∘ completePorts (boundary p) (checkedFlag m p))
      completeCode).2, Gate.holds bits c) ∧ rootGuard g seen ↔
      commit m p = published m p ∧ commit m p completionSlot = 1 ∧ Complete (boundary p) := by
  rw [complete_run, all_compare, root_complete_iff m g p seen link, (flag_eq m p).2]
  exact ⟨fun h => ⟨commit_eq m p, h⟩, And.right⟩

end Proofs.Ziren.ZkmRecursionCircuit
