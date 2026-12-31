module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.BoundaryValues

@[expose] public section

namespace Spec.Ziren

abbrev Row (F : Type) := Fin 248 → F

def completionSlot : Fin 248 := 237

inductive Caller where
  | normalize | reduce | root | reduceToRoot | statement

inductive RootCheck where
  | shrink | compressedVerifier | shrinkVerifier | compactVerifier | zkVerifier

/-- The root statement retains the committed bytes, application key, recursion
key root, both flags, exit code and digest, in their original positions. -/
def rootStatement {F : Type} [Zero F] (p : Row F) : Row F := fun i =>
  if i.val < 32 ∨ (190 ≤ i.val ∧ i.val < 206) ∨ 237 ≤ i.val then p i else 0

def published {F : Type} [Zero F] (m : Caller) (p : Row F) : Row F :=
  match m with
  | .statement => rootStatement p
  | _ => p

end Spec.Ziren
