module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Table
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Spec.Ziren.Jagged

structure Columns (E : Type) where
  cells : List E
  pad : Nat

structure Sum (E : Type) where
  claim : E
  value : E
  point : List E
  rounds : List (Round E)

structure Reduction (E : Type) where
  cols : List E
  outer : Sum E
  inner : Sum E
  expected : E

variable {E : Type} [Field E]

def entries (rs : List (Columns E)) : List E :=
  rs.flatMap fun r => r.cells ++ List.replicate r.pad 0

def padCube (vs : List E) : List E :=
  vs ++ List.replicate (2 ^ Nat.clog 2 vs.length - vs.length) 0

/-- The prefix and branching-program computation supplies the inner final
evaluation. The stacked opening authenticates the outer point and expected value. -/
structure Checks (E : Type) where
  prefixEval : List E → List E → List E → List E → E
  stacked : List E → E → Prop

def Equations (links : Checks E) (row : List E) (rs : List (Columns E)) (p : Reduction E) : Prop :=
  let vs := entries rs
  p.cols.length = Nat.clog 2 vs.length ∧
  p.outer.claim = Logup.multilinear (padCube vs) p.cols ∧
  PartialSumcheck false p.outer.claim p.outer.value p.outer.point p.outer.rounds ∧
  PartialSumcheck true p.inner.claim p.inner.value p.inner.point p.inner.rounds ∧
  p.inner.value = links.prefixEval row p.cols p.outer.point p.inner.point ∧
  p.outer.value = p.expected * p.inner.claim ∧
  links.stacked p.outer.point p.expected

end Spec.Ziren.Jagged
