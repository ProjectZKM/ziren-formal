module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-! The gadgets of gnark that the outer circuit uses, as the constraints they add.

A hand model of `github.com/jtguibas/gnark` at `v0.0.0-20240923234830-41125bc1909c`, the version
that `go.mod` of the outer circuit selects. Hinted values are existentially quantified or are
arguments. The constraints are equations in the native field `ZMod r`, for which the R1CS and the
PLONK builder agree. -/
namespace zkm_recursion_gnark.gnark

variable {r : Nat}

/-- `AssertIsBoolean` of `frontend/cs/r1cs/api_assertions.go`: `v * (1 - v) = 0`. -/
def Boolean (v : ZMod r) : Prop := v * (1 - v) = 0

/-- The weighted sum of digits, least significant first, in base `b`. -/
def recompose (b : Nat) : List (ZMod r) → ZMod r
  | [] => 0
  | d :: ds => d + (b : ZMod r) * recompose b ds

/-- The integer of a list of digits. -/
def digits (b : Nat) : List (ZMod r) → Nat
  | [] => 0
  | d :: ds => d.val + b * digits b ds

/-- `MustBeLessOrEqCst` for the constant `c`, on bits from the most significant one. The running
product `p` says that all earlier bits agree with those of the constant. A bit above a zero of
the constant satisfies `(1 - p - a) * a = 0`. gnark leaves the product unchanged below the
trailing ones of the constant, where no later constraint reads it. -/
def LessOrEqual (c : Nat) : ZMod r → List (ZMod r) → Prop
  | _, [] => True
  | p, a :: rest =>
    if c.testBit rest.length then LessOrEqual c (p * a) rest
    else (1 - p - a) * a = 0 ∧ LessOrEqual c p rest

/-- `ToBinary` of `std/math/bits/conversion_binary.go` for `n` digits. Digits above the size of
the native field are the constant zero. The comparison with `r - 1` is added if `n` is at least
that size. -/
def ToBinary (x : ZMod r) (n : Nat) (ds : List (ZMod r)) : Prop :=
  ∃ low, ds = low ++ List.replicate (n - Nat.size r) 0 ∧ low.length = min n (Nat.size r) ∧
    (∀ d ∈ low, Boolean d) ∧ recompose 2 low = x ∧
    (Nat.size r ≤ n → LessOrEqual (r - 1) 1 low.reverse)

/-- Number of limbs of `decompSize`. -/
def limbCount (n w : Nat) : Nat := (n + w - 1) / w

/-- `Check` of the commitment range checker of `std/rangecheck/rangecheck_commit.go` for `n` bits
and the base width `w`. The lookup argument says that a value is in the table of the numbers below
`2 ^ w`; its error is that of the argument and is not part of this model. If the limbs have more
than `n` bits together, the most significant one is looked up again after a shift. -/
def Lookup (x : ZMod r) (n w : Nat) : Prop :=
  ∃ ls : List (ZMod r), ls.length = limbCount n w ∧ (∀ l ∈ ls, l.val < 2 ^ w) ∧
    recompose (2 ^ w) ls = x ∧
    (0 < limbCount n w * w - n →
      ∃ top, ls.getLast? = some top ∧
        (top * ((2 ^ (limbCount n w * w - n) : Nat) : ZMod r)).val < 2 ^ w)

/-- `IsZero` of `frontend/cs/r1cs/api.go`: with a hinted `x`, `m = 1 - a * x` and `a * m = 0`. -/
def IsZero (a m : ZMod r) : Prop := ∃ x, -a * x = m - 1 ∧ a * m = 0

/-- `Select`: the condition is asserted to be Boolean. -/
def Select (b x y z : ZMod r) : Prop := Boolean b ∧ z = b * (x - y) + y

/-- `AssertIsDifferent`: the difference has an inverse. -/
def Different (a b : ZMod r) : Prop := ∃ i, i * (a - b) = 1

end zkm_recursion_gnark.gnark
