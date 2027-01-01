module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! The emulation of the base field inside the native field: a hand model of
`crates/recursion/gnark-ffi/go/zkm/koalabear/koalabear.go`.

A `Variable` is a native value with an upper bound that the Go code computes
while it builds the circuit. The value is an integer that stands for its
residue modulo the base field. Sums and products are formed over the integers
and reduced late. The relations below list the constraints of each gadget, with
hinted values existentially quantified. A range check of `n` bits is modelled
as `val < 2 ^ n`, for `n` below the size of the native field. -/
namespace zkm_recursion_gnark.chip

/-- `modulus` of the Go file (line 19): the order of the base field. -/
def modulus : Nat := 2130706433

/-- `Variable` (lines 48 to 51). -/
structure Variable (r : Nat) where
  value : ZMod r
  ub : Nat

variable {r : Nat}

/-- The base field element that a variable stands for. -/
def Variable.felt (x : Variable r) : ZMod modulus := (x.value.val : ZMod modulus)

/-- The integer value is within the recorded bound. -/
def Variable.Bounded (x : Variable r) : Prop := x.value.val ≤ x.ub

/-- What every variable kept in the maps of the circuit satisfies: `reduceFast`
leaves a bound of fewer than `lazyBits = 244` bits. -/
def Variable.Stored (x : Variable r) : Prop := x.Bounded ∧ x.ub < 2 ^ 243

/-- `assertLessThanModulus` (lines 495 to 528): a limb of 7 bits over a limb of
24 bits, and the low limb is zero when the high limb is 127. -/
def LtModulus (rem : ZMod r) : Prop :=
  ∃ hi lo : ZMod r, hi * 2 ^ 24 + lo = rem ∧ hi.val < 2 ^ 7 ∧ lo.val < 2 ^ 24 ∧
    (if hi - 127 = 0 then (1 : ZMod r) else 0) * lo = 0

/-- `reduceWithMaxBits` (lines 467 to 485) for a value of at most `n` bits. -/
def ReduceBits (x : ZMod r) (n : Nat) (rem : ZMod r) : Prop :=
  if n ≤ 30 then rem = x
  else ∃ q : ZMod r, q.val < 2 ^ (n - 30) ∧ LtModulus rem ∧ x = q * (modulus : ZMod r) + rem

/-- A reduction: the remainder with the bound `modulus - 1`. -/
def Reduced (x y : Variable r) : Prop :=
  ReduceBits x.value (Nat.size x.ub) y.value ∧ y.ub = modulus - 1

/-- `ReduceSlow` (lines 457 to 465). -/
def ReduceSlow (x y : Variable r) : Prop := if x.ub < modulus then y = x else Reduced x y

/-- `reduceFast` (lines 447 to 455), with `lazyBits = 244`. -/
def ReduceFast (x y : Variable r) : Prop := if 244 ≤ Nat.size x.ub then Reduced x y else y = x

/-- The sum before any reduction (`AddF`, lines 126 to 129). -/
def addRaw (a b : Variable r) : Variable r := ⟨a.value + b.value, a.ub + b.ub⟩

/-- The least multiple of the modulus above a bound (`negF`, lines 189 to 191). -/
def lifted (ub : Nat) : Nat := (ub / modulus + 1) * modulus

/-- The negation before any reduction (`negF`, lines 193 to 196). -/
def negRaw (a : Variable r) : Variable r := ⟨(lifted a.ub : ZMod r) - a.value, lifted a.ub⟩

/-- The product before any reduction (`MulF`, lines 164 to 167). -/
def mulRaw (a b : Variable r) : Variable r := ⟨a.value * b.value, a.ub * b.ub⟩

/-- `AddF` with the default reduction. -/
def AddF (a b out : Variable r) : Prop := ReduceFast (addRaw a b) out

def NegF (a out : Variable r) : Prop := ReduceFast (negRaw a) out

/-- `SubF` (lines 136 to 139). -/
def SubF (a b out : Variable r) : Prop := ∃ n, NegF b n ∧ AddF a n out

/-- `FitF` (lines 143 to 152): the wider operand is reduced until the bounds
have at most `nativeBits = 250` bits together. -/
inductive Fit : Variable r → Variable r → Variable r → Variable r → Prop
  | done {a b : Variable r} : Nat.size a.ub + Nat.size b.ub ≤ 250 → Fit a b a b
  | left {a b a₁ a' b' : Variable r} : 250 < Nat.size a.ub + Nat.size b.ub →
      Nat.size b.ub ≤ Nat.size a.ub → ReduceSlow a a₁ → Fit a₁ b a' b' → Fit a b a' b'
  | right {a b b₁ a' b' : Variable r} : 250 < Nat.size a.ub + Nat.size b.ub →
      Nat.size a.ub < Nat.size b.ub → ReduceSlow b b₁ → Fit a b₁ a' b' → Fit a b a' b'

/-- `MulF` with the default reduction (lines 162 to 172). -/
def MulF (a b out : Variable r) : Prop := ∃ a' b', Fit a b a' b' ∧ ReduceFast (mulRaw a' b') out

/-- `AssertIsEqualF` (lines 225 to 229). -/
def AssertEqF (a b : Variable r) : Prop :=
  ∃ a₂ b₂, ReduceSlow a a₂ ∧ ReduceSlow b b₂ ∧ a₂.value = b₂.value

/-- `AssertNotEqualF` (lines 231 to 235). -/
def AssertNeF (a b : Variable r) : Prop :=
  ∃ a₂ b₂, ReduceSlow a a₂ ∧ ReduceSlow b b₂ ∧ a₂.value ≠ b₂.value

/-- `NewFConst("1")`. -/
def one : Variable r := ⟨1, 1⟩

/-- `invF` (lines 199 to 218): a hinted value of 31 bits whose product with the
input is asserted to equal one. -/
def InvF (a inv : Variable r) : Prop :=
  inv.value.val < 2 ^ 31 ∧ inv.ub = 2 ^ 31 ∧ ∃ prod, MulF a inv prod ∧ AssertEqF prod one

/-- `DivF` (lines 220 to 223). -/
def DivF (a b out : Variable r) : Prop := ∃ inv, InvF b inv ∧ MulF a inv out

/-- The weighted sum of `Var2FieldOrderLimbs` (lines 544 to 552), from the weight `w`. -/
def weighted : List (ZMod r) → ZMod r → ZMod r
  | [], _ => 0
  | l :: ls, w => l * w + weighted ls (w * (modulus : ZMod r))

/-- `Var2FieldOrderLimbs` (lines 533 to 566) for the limbs `limbs` of `x`. The
high part is at most `highMax`, and the low part at most `lowMax` when the high
part is `highMax`. -/
def FieldOrderLimbs (x : ZMod r) (limbs : List (ZMod r)) : Prop :=
  let order := modulus ^ limbs.length
  let highMax := (r - 1) / order
  let lowMax := (r - 1) % order
  let low := weighted limbs 1
  (∀ l ∈ limbs, LtModulus l) ∧ ∃ high : ZMod r,
    high.val < 2 ^ Nat.size highMax ∧ ((highMax : ZMod r) - high).val < 2 ^ Nat.size highMax ∧
    (if (highMax : ZMod r) - high = 0 then (lowMax : ZMod r) - low else 0).val
      < 2 ^ Nat.size order ∧
    x = low + high * (order : ZMod r)

end zkm_recursion_gnark.chip
