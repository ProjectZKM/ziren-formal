module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Area
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Branch
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Reduction

@[expose] public section

namespace Spec.Ziren.Jagged
open Spec.Ziren.Logup

abbrev Window := List Base × List Base

def windows (bs : List (List Base)) : List Window := bs.zip bs.tail

def Dimensions (n : Nat) (bs : List (List Base)) : Prop :=
  0 < n ∧ ∀ b ∈ bs, b.length = n

def Digits (bs : List (List Base)) : Prop :=
  ∀ w ∈ windows bs, ∀ x ∈ w.1 ++ w.2, x = 0 ∨ x = 1

variable {E : Type} [Field E] (cast : Base →+* E)

def vectors (bs : List (List Base)) : List (List E) :=
  (windows bs).map fun w => (w.1 ++ w.2).map cast

def prefixPolynomial (bs : List (List Base)) (cols point : List E) : E :=
  multilinear ((vectors cast bs).map (fun xs => equality xs point)) cols

def inputPoint (row trace point : List E) : Inputs E :=
  ⟨row.reverse, trace, (point.take (point.length / 2)).reverse,
    (point.drop (point.length / 2)).reverse⟩

def innerValue (ω : E) (bs : List (List Base)) (row cols trace point : List E) : E :=
  prefixPolynomial cast bs cols point * evaluation ω (inputPoint row trace point)

def Inner (chip : Bool) (ω : E) (bs : List (List Base)) (stacked : List E → E → Prop)
    (row : List E) (rs : List (Columns E)) (p : Reduction E) : Prop :=
  bs.length = (entries rs).length + 1 ∧ 4 < row.length ∧ (row.reverse.headD 0)^16 ≠ 1 ∧
  (chip = true → Digits bs) ∧
  Equations ⟨innerValue cast ω bs, stacked⟩ row rs p

end Spec.Ziren.Jagged
