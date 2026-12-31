module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Table

@[expose] public section

namespace Spec.Ziren.Whir
open Logup

inductive Basis where
  | lagrange | monomial

structure Term (E : Type) where
  kind : Basis
  point : List E
  coeff : E
  vars : Nat

structure Message (E : Type) where
  a : E
  b : E
  c : E
  challenge : E

def asRound {E : Type} (m : Message E) : Round E := ⟨[m.a, m.b, m.c], m.challenge⟩

variable {E : Type} [Field E]

def monomial (p : List E) (bs : List Bool) :=
  ((p.reverse.zip bs).map fun (x,b) => if b then x else 1).prod

def expansion (vs p : List E) :=
  ((vs.zip (vertices p.length)).map fun (v, bs) => v * monomial p bs).sum

def contribution (n final : Nat) (fr poly : List E) (t : Term E) : E :=
  let k := t.vars - final
  let head := t.point.take k
  let tail := t.point.drop k
  let challenges := (fr.drop (n - t.vars)).take k
  match t.kind with
  | .lagrange => t.coeff * equality head challenges * multilinear poly tail
  | .monomial =>
    let fold := ((head.zip challenges).map (fun (x,y) => 1 + y * (x - 1))).prod
    t.coeff * fold * expansion poly tail

def Closing (n final : Nat) (fr poly : List E) (terms : List (Term E)) (claim : E) :=
  (terms.map (contribution n final fr poly)).sum = claim

end Spec.Ziren.Whir
