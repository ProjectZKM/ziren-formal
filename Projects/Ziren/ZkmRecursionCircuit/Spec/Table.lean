module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Logup

@[expose] public section

namespace Spec.Ziren.Logup

/-- Binary vertex order, with the most significant bit at the head. -/
def vertices : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (vertices n).map (false :: ·) ++ (vertices n).map (true :: ·)

variable {E : Type} [Field E]

def basis (p : List E) (bits : List Bool) : E :=
  ((p.reverse.zip bits).map fun (x, b) => if b then x else 1 - x).prod

def multilinear (vs p : List E) : E :=
  ((vs.zip (vertices p.length)).map fun (v, bs) => v * basis p bs).sum

structure Table (E : Type) where
  nums : List E
  dens : List E
  flags : List Bool
  globalChallenge : Bool
  digest : E
  point : List E

def Table.start (t : Table E) : State E :=
  ⟨multilinear t.nums t.point, multilinear t.dens t.point, t.point⟩

abbrev Entry (E : Type) := (E × E) × Nat

def Table.entries (t : Table E) : List (Entry E) := (t.nums.zip t.dens).zipIdx

def Table.amount (t : Table E) (isGlobal : Bool) : E :=
  ((t.entries.filter fun e => t.flags[e.2 % (2 ^ (t.point.length - 1))]?.getD false == isGlobal).map
    fun e => e.1.1 / e.1.2).sum

def Balanced (k : Nat) (t : Table E) (g : E) : Prop :=
  t.point.length = k + 1 ∧
  t.nums.length = 2 ^ (k + 1) ∧ t.dens.length = 2 ^ (k + 1) ∧
  t.flags.length ≤ 2 ^ k ∧ (true ∈ t.flags → t.globalChallenge = true) ∧
  (∀ d ∈ t.dens, d ≠ 0) ∧ t.amount false + t.digest = 0 ∧ t.amount true = g

end Spec.Ziren.Logup
