module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Skip

@[expose] public section

namespace Spec.Ziren.Jagged

abbrev Memory := Fin 4
abbrev Symbol4 := Fin 16

/-- Add the row bit, incoming carry and current prefix bit. Compare
the reconstructed index with the next prefix, scanning from low to high. -/
def transition (m : Memory) (i : Symbol4) : Option Memory :=
  let total := (m.val % 2) + (i.val % 2) + ((i.val / 4) % 2)
  let index := (i.val / 2) % 2
  let next := (i.val / 8) % 2
  let less := if index = next then m.val / 2 else next
  if total % 2 = index then some ⟨total / 2 + 2 * less, by dsimp [less, index, total, next]; split <;> omega⟩ else none

structure Inputs (E : Type) where
  row : List E
  trace : List E
  current : List E
  next : List E

variable {E : Type} [Field E]
abbrev Scores (E : Type) := Memory → E

def coordinates (p : Inputs E) (i : Nat) (x : E) :=
  [x, p.trace[i]?.getD 0, p.current[i]?.getD 0, p.next[i]?.getD 0]

def vertex (b : Symbol4) : List Bool :=
  [b.val.testBit 3, b.val.testBit 2, b.val.testBit 1, b.val.testBit 0]

def weighted (p : Inputs E) (i : Nat) (x : E) (s : Scores E) : Scores E := fun m =>
  ∑ b : Symbol4, Logup.basis (coordinates p i x) (vertex b) *
    (match transition m b with | none => 0 | some j => s j)

def terminal : Scores E := fun m => if m = 2 then 1 else 0

def upper (p : Inputs E) : Scores E :=
  (List.range' 4 (max p.row.length p.trace.length + 1 - 4)).foldr
    (fun i s => weighted p i (p.row[i]?.getD 0) s) terminal

def path (p : Inputs E) (j : Nat) : E :=
  ((List.range 4).foldr (fun i s =>
    weighted p i (if j.testBit i then 1 else 0) s) (upper p)) 0

def evaluation (ω : E) (p : Inputs E) : E :=
  ((List.range 16).map fun j => Skip.polynomial ω (p.row.headD 0) j * path p j).sum

end Spec.Ziren.Jagged
