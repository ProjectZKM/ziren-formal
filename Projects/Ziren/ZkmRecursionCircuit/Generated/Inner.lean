-- Generated from the pinned jagged evaluator by Projects/Ziren/ZkmRecursionCircuit/extractor/complete.py.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Inner
public import Projects.Ziren.ZkmRecursionCircuit.Model.Reduction
public import Projects.Ziren.ZkmRecursionCircuit.Generated.Branch
public import Projects.Ziren.ZkmRecursionCircuit.Model.Prefix

@[expose] public section

namespace zkm_recursion_circuit.jagged
open Spec.Ziren.Jagged zkm_recursion_circuit.logup zkm_recursion_circuit.skip

variable {E : Type} [Field E] (cast : Base →+* E)

def chipValue (xs point : List E) := chipProduct 1 (xs.zip point)

def chipColumns (bs : List (List Base)) (point : List E) : Prop :=
  ∀ w ∈ bs.zip bs.tail,
    chipCheck cast (w.1 ++ w.2) point (chipValue ((w.1 ++ w.2).map cast) point) (decodeEnd w.1)

def sumChunks (groups : List E → List (List E)) (terms : List E) :=
  ((groups terms).map List.sum).sum

def weightedPrefixes (groups : List E → List (List E)) (chip : Bool) (bs : List (List Base)) (cols point : List E) :=
  let data := (bs.zip bs.tail).map fun w => (w.1 ++ w.2).map cast
  let terms := (weights cols).zip data
  if chip then sumChunks groups (terms.map (fun (w, xs) => w * chipValue xs point))
  else sumChunks groups (terms.map (fun (w, xs) => w * ratios xs point)) * scale point

def innerEval (groups : List E → List (List E)) (chip : Bool) (ω : E) (bs : List (List Base)) (row cols trace point : List E) :=
  let half := point.length / 2
  let args : Inputs E := ⟨row.reverse, trace, (point.take half).reverse, (point.drop half).reverse⟩
  weightedPrefixes cast groups chip bs cols point * branchEval ω args

def verifyInner (groups : List E → List (List E)) (chip : Bool) (ω : E) (bs : List (List Base)) (stacked : List E → E → Prop)
    (row : List E) (rs : List (Columns E)) (p : Reduction E) : Prop :=
  bs.length = (entries rs).length + 1 ∧ 4 < row.length ∧ square4 (row.reverse.headD 0) ≠ 1 ∧
  (chip = true → chipColumns cast bs p.inner.point) ∧
  verifyReduction ⟨innerEval cast groups chip ω bs, stacked⟩ row rs p

end zkm_recursion_circuit.jagged
