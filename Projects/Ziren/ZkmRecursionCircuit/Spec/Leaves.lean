module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Table

@[expose] public section

namespace Spec.Ziren.Logup

/-- One interaction evaluated on the opening and on the all-zero padding row. -/
structure Lookup (E : Type) where
  send : Bool
  isGlobal : Bool
  degree : List E
  num : E
  den : E
  padNum : E
  padDen : E

variable {E : Type} [Field E]

/-- Multilinear extension of the lexicographic comparison on MSB-first words. -/
def atLeast : List E → List E → E
  | h :: hs, x :: xs => (1 - h) * x + (1 - h - x + 2 * h * x) * atLeast hs xs
  | _, _ => 1

def bits (E : Type) [Field E] (xs : List Bool) : List E :=
  xs.map (fun b => if b then 1 else 0)

/-- Compare two words of equal length. -/
def geWord : List Bool → List Bool → Bool
  | h :: hs, x :: xs => if h = x then geWord hs xs else x
  | _, _ => true

def sign (s : Bool) : E := if s then 1 else -1

def Lookup.pair (r : Lookup E) (row : List E) : E × E :=
  let a := atLeast r.degree (0 :: row.reverse)
  (sign r.send * (r.num - a * r.padNum), r.den - a * r.padDen + a)

def Leaves (k height : Nat) (s : State E) (row : List E) (es : List (Lookup E)) : Prop :=
  let p := s.point.take k
  let pairs := (es.map (·.pair row)) ++ List.replicate (2 ^ k - es.length) (0, 1)
  s.point = p ++ row ∧ p.length = k ∧ row.length = height ∧
  (∀ e ∈ es, e.degree.length = height + 1) ∧
  s.num = multilinear (pairs.map Prod.fst) p ∧ s.den = multilinear (pairs.map Prod.snd) p

/-- Ordinary LogUp for a no-op public-values folder, with supplied transcript
challenges and supplied interaction evaluations in chip order. -/
def Ordinary (k height : Nat) (t : Table E) (g : E) (rs : List (Layer E))
    (row : List E) (es : List (Lookup E)) : Prop :=
  t.flags = es.map Lookup.isGlobal ∧ t.globalChallenge = false ∧ t.digest = 0 ∧ height = rs.length + 1 ∧
  Balanced k t g ∧ ∃ out, Reduction k t.start rs out ∧ Leaves k height out row es

end Spec.Ziren.Logup
