module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.PublicValues

@[expose] public section

namespace Spec.Ziren

abbrev Digest (F : Type) := Fin 8 → F
abbrev HashWords (F : Type) := List F → Digest F

inductive DigestMode where
  | reduce | root | reduceToRoot | statement

variable {F : Type}

def slice (p : Row F) (offset n : Nat) (h : offset + n ≤ 248 := by decide) : List F :=
  List.ofFn fun i : Fin n => p ⟨offset + i.val, by omega⟩

def reduceWords (p : Row F) : List F := slice p 0 240

/-- Application key, committed bytes, exit code and recursion key root, in hash order. -/
def rootWords (p : Row F) : List F :=
  slice p 190 8 ++ slice p 0 32 ++ slice p 239 1 ++ slice p 198 8

def stored (p : Row F) : Digest F := fun i => p ⟨240 + i.val, by omega⟩

def keyRoot (p : Row F) : Digest F := fun i => p ⟨198 + i.val, by omega⟩

def withDigest (p : Row F) (d : Digest F) : Row F := fun i =>
  if h : i.val < 240 then p i else d ⟨i.val - 240, by omega⟩

def childWords (m : DigestMode) (p : Row F) : List F :=
  match m with
  | .root => rootWords p
  | _ => reduceWords p

def outputWords (m : DigestMode) (p : Row F) : List F :=
  match m with
  | .reduce => reduceWords p
  | _ => rootWords p

def shrinkOutput [Zero F] (H : HashWords F) (m : DigestMode) (p : Row F) : Row F :=
  match m with
  | .reduce | .root => p
  | .reduceToRoot => withDigest p (H (rootWords p))
  | .statement => rootStatement (withDigest p (H (rootWords p)))

/-- Specification at the public-value boundary after shard verification. -/
def Shrink [Zero F] [One F] (H : HashWords F) (m : DigestMode)
    (key : Option (Digest F)) (p q : Row F) : Prop :=
  p completionSlot = 1 ∧ (∀ k, key = some k → k = keyRoot p) ∧
  stored p = H (childWords m p) ∧ q = shrinkOutput H m p

end Spec.Ziren
