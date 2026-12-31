module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Shrink

@[expose] public section

namespace Spec.Ziren

abbrev CompressPair (F : Type) := Digest F → Digest F → Digest F

/-- Index bits are stored from low to high. Siblings start at the leaf. -/
structure KeyPath (F : Type) where
  index : List Bool
  siblings : List (Digest F)
  aligned : index.length = siblings.length

variable {F : Type} (C : CompressPair F)

/-- Reconstruct a parent by placing the node on the indicated side. -/
def parent (step : Bool × Digest F) (node : Digest F) : Digest F :=
  if step.1 then C step.2 node else C node step.2

def keyRootOf (path : KeyPath F) (leaf : Digest F) : Digest F :=
  (path.index.zip path.siblings.reverse).foldr (parent C) leaf

/-- A path must open the supplied value. The enabled mode also requires
the expected verification key digest to be that value. -/
def KeyBatch (enabled : Bool) (root : Digest F) :
    List (KeyPath F) → List (Digest F) → List (Digest F) → Prop
  | [], [], [] => True
  | p :: ps, v :: vs, k :: ks =>
    keyRootOf C p v = root ∧ (enabled = true → k = v) ∧ KeyBatch enabled root ps vs ks
  | _, _, _ => False

end Spec.Ziren
