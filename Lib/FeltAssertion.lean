module

@[expose] public section

/-! Semantics of the two field comparisons emitted by the recursion builder. -/
inductive FeltAssertion (F : Type) where
  | eq (lhs rhs : F)
  | ne (lhs rhs : F)

namespace FeltAssertion

def AllHold {F : Type} : List (FeltAssertion F) → Prop
  | [] => True
  | .eq x y :: rest => x = y ∧ AllHold rest
  | .ne x y :: rest => x ≠ y ∧ AllHold rest

end FeltAssertion
