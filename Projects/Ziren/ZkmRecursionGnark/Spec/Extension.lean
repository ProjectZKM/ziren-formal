module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Chip
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! The emulation of the extension field: a hand model of the extension gadgets of
`crates/recursion/gnark-ffi/go/zkm/koalabear/koalabear.go`.

An extension element is a vector of five variables of the base field, low coefficient first. -/
namespace zkm_recursion_gnark.chip

variable {r : Nat}

/-- `ExtensionVariable`. -/
abbrev Quintic (r : Nat) := Fin 5 → Variable r

namespace Quintic

/-- The coefficients in the base field. -/
def felts (x : Quintic r) : Fin 5 → ZMod modulus := fun i => (x i).felt

def Stored (x : Quintic r) : Prop := ∀ i, (x i).Stored

end Quintic

def zero : Variable r := ⟨0, 0⟩

/-- `bitsE`: the widest bound among the coefficients, in bits. -/
def bitsE (x : Quintic r) : Nat := Finset.univ.sup fun i => Nat.size (x i).ub

/-- `ReduceE`. -/
def ReduceE (x y : Quintic r) : Prop := ∀ i, ReduceSlow (x i) (y i)

/-- `MulF` without the final reduction. -/
def MulLazy (a b out : Variable r) : Prop := ∃ a' b', Fit a b a' b' ∧ out = mulRaw a' b'

/-- `subLazy`: the sum with the multiple of the modulus above the bound minus the value. -/
def subLazy (a b : Variable r) : Variable r := addRaw a (negRaw b)

/-- `FitE`, with `extProductSlack = 6` and `nativeBits = 250`. -/
inductive FitE : Quintic r → Quintic r → Quintic r → Quintic r → Prop
  | done {a b : Quintic r} : bitsE a + bitsE b + 6 ≤ 250 → FitE a b a b
  | left {a b a₁ a' b' : Quintic r} : 250 < bitsE a + bitsE b + 6 → bitsE b ≤ bitsE a →
      ReduceE a a₁ → FitE a₁ b a' b' → FitE a b a' b'
  | right {a b b₁ a' b' : Quintic r} : 250 < bitsE a + bitsE b + 6 → bitsE a < bitsE b →
      ReduceE b b₁ → FitE a b₁ a' b' → FitE a b a' b'

/-- `FitSquareF` and `FitSquareE`. -/
def FitSquare (a a' : Variable r) : Prop :=
  if 250 < 2 * Nat.size a.ub then ReduceSlow a a' else a' = a

def FitSquareE (a a' : Quintic r) : Prop :=
  if 250 < 2 * bitsE a + 6 then ReduceE a a' else a' = a

/-- `FitEF`. -/
inductive FitEF : Quintic r → Variable r → Quintic r → Variable r → Prop
  | done {a : Quintic r} {b : Variable r} : bitsE a + Nat.size b.ub ≤ 250 → FitEF a b a b
  | left {a a₁ a' : Quintic r} {b b' : Variable r} : 250 < bitsE a + Nat.size b.ub →
      Nat.size b.ub ≤ bitsE a → ReduceE a a₁ → FitEF a₁ b a' b' → FitEF a b a' b'
  | right {a a' : Quintic r} {b b₁ b' : Variable r} : 250 < bitsE a + Nat.size b.ub →
      bitsE a < Nat.size b.ub → ReduceSlow b b₁ → FitEF a b₁ a' b' → FitEF a b a' b'

/-- A coefficient of the unfolded product: the lazy sum of the products that the double loop of
`MulE` adds to it, in the order of the loop. -/
def coefficient (ms : List (Variable r)) : Variable r := ms.foldl addRaw zero

/-- The fold of the nine coefficients modulo `X ^ 5 + X ^ 2 - 1`, before the reductions. -/
def folded (m : Fin 5 → Fin 5 → Variable r) : Quintic r :=
  let p0 := coefficient [m 0 0]
  let p1 := coefficient [m 0 1, m 1 0]
  let p2 := coefficient [m 0 2, m 1 1, m 2 0]
  let p3 := coefficient [m 0 3, m 1 2, m 2 1, m 3 0]
  let p4 := coefficient [m 0 4, m 1 3, m 2 2, m 3 1, m 4 0]
  let p5 := coefficient [m 1 4, m 2 3, m 3 2, m 4 1]
  let p6 := coefficient [m 2 4, m 3 3, m 4 2]
  let p7 := coefficient [m 3 4, m 4 3]
  let p8 := coefficient [m 4 4]
  ![subLazy (addRaw p0 p5) p8, addRaw p1 p6, addRaw (addRaw (subLazy p2 p5) p7) p8,
    addRaw (subLazy p3 p6) p8, subLazy p4 p7]

/-- `MulE`. -/
def MulE (a b out : Quintic r) : Prop :=
  ∃ a' b' m, FitE a b a' b' ∧ (∀ i j, MulLazy (a' i) (b' j) (m i j)) ∧
    ∀ i, ReduceFast (folded m i) (out i)

def AddE (a b out : Quintic r) : Prop := ∀ i, AddF (a i) (b i) (out i)
def SubE (a b out : Quintic r) : Prop := ∀ i, SubF (a i) (b i) (out i)
def NegE (a out : Quintic r) : Prop := ∀ i, NegF (a i) (out i)

/-- `AddEF` changes the first coefficient. -/
def AddEF (a : Quintic r) (b : Variable r) (out : Quintic r) : Prop :=
  ∃ s, AddF (a 0) b s ∧ out = Function.update a 0 s

def SubEF (a : Quintic r) (b : Variable r) (out : Quintic r) : Prop :=
  ∃ s, SubF (a 0) b s ∧ out = Function.update a 0 s

def MulEF (a : Quintic r) (b : Variable r) (out : Quintic r) : Prop :=
  ∃ a' b', FitEF a b a' b' ∧ ∀ i, MulF (a' i) b' (out i)

def AssertEqE (a b : Quintic r) : Prop := ∀ i, AssertEqF (a i) (b i)

/-- `NewEConst` of one. -/
def oneE : Quintic r := ![one, zero, zero, zero, zero]

/-- `InvE`: five hinted values of 31 bits whose product with the input is asserted to be one. -/
def InvE (a inv : Quintic r) : Prop :=
  (∀ i, (inv i).value.val < 2 ^ 31 ∧ (inv i).ub = 2 ^ 31) ∧
    ∃ prod, MulE a inv prod ∧ AssertEqE prod oneE

def DivE (a b out : Quintic r) : Prop := ∃ inv, InvE b inv ∧ MulE a inv out
def DivEF (a : Quintic r) (b : Variable r) (out : Quintic r) : Prop :=
  ∃ inv, InvF b inv ∧ MulEF a inv out

/-- `AssertNotEqualE`. -/
def AssertNeE (a b : Quintic r) : Prop := ∃ d i, SubE a b d ∧ InvE d i

/-- `MulFConst` with the default reduction, for a constant `b`. -/
def MulFConst (a : Variable r) (b : Nat) (out : Variable r) : Prop :=
  ∃ a', (if 250 < Nat.size a.ub + Nat.size b then ReduceSlow a a' else a' = a) ∧
    ReduceFast ⟨a'.value * (b : ZMod r), a'.ub * b⟩ out

/-- The product of two coefficient vectors modulo `X ^ 5 + X ^ 2 - 1`. -/
def quinticMul {R : Type} [CommRing R] (a b : Fin 5 → R) : Fin 5 → R :=
  let c5 := a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1
  let c6 := a 2 * b 4 + a 3 * b 3 + a 4 * b 2
  let c7 := a 3 * b 4 + a 4 * b 3
  let c8 := a 4 * b 4
  ![a 0 * b 0 + c5 - c8, a 0 * b 1 + a 1 * b 0 + c6,
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0 - c5 + c7 + c8,
    a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 - c6 + c8,
    a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0 - c7]

end zkm_recursion_gnark.chip
