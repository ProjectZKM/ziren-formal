module

public import CompPoly.Fields.KoalaBear.Basic

@[expose] public section

namespace Spec.Ziren.Jagged
abbrev Base := KoalaBear.Field

structure Layout where
  groups : List (Base × Nat)
  padding : List Base
  stripes : Nat
  offsets : List Base

def Layout.heights (r : Layout) :=
  (r.groups.flatMap fun (x, count) => List.replicate count x) ++ r.padding

def Layout.area (n : Nat) (r : Layout) := r.stripes * 2 ^ n

def offsets (a : Base) : List Base → List Base
  | [] => []
  | x :: xs => a :: (offsets a xs).map (x + ·)

def Aligned (n : Nat) (a : Base) : List Layout → Base → Prop
  | [], last => last = a
  | r :: rs, last =>
    r.offsets = offsets a r.heights ∧
    r.heights.sum = (r.area n : Base) ∧
    Aligned n (a + r.heights.sum) rs last

end Spec.Ziren.Jagged
