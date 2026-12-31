import Lib.StateMachine

/-! Success and rollback for a partial state update. -/
namespace Lib.Transaction
open StateMachine

variable {S E : Type}

/-- A failed request has no visible effects at the chosen serialization point. -/
def Atomic (commit : S → E → Option S) (before : S) (request : E) (after : S) : Prop :=
  (commit before request).getD before = after

theorem serial (commit : S → E → Option S) {P : S → Prop}
    (success : ∀ s e t, P s → commit s e = some t → P t)
    {s t : S} {requests : List E} (initial : P s)
    (run : Run (Atomic commit) s requests t) : P t := by
  apply run.invariant initial
  intro a e b valid move
  unfold Atomic at move
  cases h : commit a e with
  | none =>
    simp only [h, Option.getD_none] at move
    exact move ▸ valid
  | some u =>
    simp only [h, Option.getD_some] at move
    exact move ▸ success a e u valid h

end Lib.Transaction
