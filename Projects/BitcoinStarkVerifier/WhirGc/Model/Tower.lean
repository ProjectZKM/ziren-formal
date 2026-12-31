import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Projects.BitcoinStarkVerifier.WhirGc.Model.Gadgets

/-! The Wiedemann tower GF(2) ⊂ GF(4) ⊂ … ⊂ GF(2^128). Level zero is GF(2).
The next level adjoins a root `X` of `X² + αX + 1`, where `α` is the root adjoined
before, or one at the base. An element stores its coefficient of one in the low
half of its bits and its coefficient of `X` in the high half. -/
open Finset

namespace BitcoinTape.Tower

/-- A finite field of characteristic two with the element used by the next
extension. The two traces keep the next polynomial irreducible. -/
structure Level where
  K : Type
  [field : Field K]
  [finite : Finite K]
  [char : CharP K 2]
  α : K
  bits : Nat
  card : Nat.card K = 2^bits
  trace : ∑ i ∈ range bits, α^(2^i) = 1
  trace_inv : ∑ i ∈ range bits, (α⁻¹)^(2^i) = 1

attribute [instance] Level.field Level.finite Level.char

namespace Level
variable (L : Level)

private theorem add_sq (x y : L.K) (i : Nat) : (x + y)^(2^i) = x^(2^i) + y^(2^i) :=
  add_pow_char_pow x y 2 i

private theorem fermat (x : L.K) : x^(2^L.bits) = x := by
  let := Fintype.ofFinite L.K
  rw [← L.card, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

private theorem trace_sq (x : L.K) :
    ∑ i ∈ range L.bits, (x^2)^(2^i) = ∑ i ∈ range L.bits, x^(2^i) := by
  have h := sum_range_succ (fun i => x^(2^i)) L.bits
  rw [sum_range_succ', L.fermat] at h
  simp only [pow_zero, pow_one] at h
  rw [← add_right_cancel h]
  exact sum_congr rfl fun i _ => by rw [← pow_mul, pow_succ']

theorem α_ne : L.α ≠ 0 := by
  intro h
  have := L.trace
  simp [h] at this

/-- The next polynomial has no root. -/
theorem irreducible (r : L.K) : r^2 ≠ 1 + L.α * r := by
  intro h
  have ha := L.α_ne
  have e : (r * L.α⁻¹)^2 = (L.α⁻¹)^2 + r * L.α⁻¹ := by
    rw [mul_pow, h]
    field_simp
  have s := L.trace_sq (r * L.α⁻¹)
  rw [e] at s
  simp only [L.add_sq, sum_add_distrib] at s
  have := L.trace_sq L.α⁻¹
  rw [L.trace_inv] at this
  rw [this] at s
  exact one_ne_zero (add_eq_right.mp s)

/-- The quadratic extension, with `ω` in the role of `X`. -/
abbrev Next := QuadraticAlgebra L.K 1 L.α

instance : Fact (∀ r : L.K, r^2 ≠ 1 + L.α * r) := ⟨L.irreducible⟩

private theorem two (x : L.K) : x + x = 0 := CharTwo.add_self_eq_zero x

private theorem next_two (z : L.Next) : z + z = 0 := by
  ext <;> simp [L.two]

instance : CharP L.Next 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by rw [← one_add_one_eq_two, L.next_two])

private theorem next_sq (x y : L.Next) (i : Nat) : (x + y)^(2^i) = x^(2^i) + y^(2^i) :=
  add_pow_char_pow x y 2 i

private abbrev lift (x : L.K) : L.Next := algebraMap L.K L.Next x

private abbrev X : L.Next := QuadraticAlgebra.omega

private theorem X_sq : L.X^2 = 1 + L.lift L.α * L.X := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  simp [Algebra.smul_def]

private theorem X_inv : L.X⁻¹ = L.X + L.lift L.α := by
  refine inv_eq_of_mul_eq_one_right ?_
  have h := L.X_sq
  rw [mul_add, ← pow_two, h, mul_comm L.X, add_assoc, L.next_two, add_zero]

/-- The Frobenius of the old field moves `X` to the other root `X + α`. -/
private theorem X_conj : L.X^(2^L.bits) = L.X + L.lift L.α := by
  let β := L.lift L.α⁻¹
  have unit : L.lift L.α * β = 1 := by
    rw [← map_mul, mul_inv_cancel₀ L.α_ne, map_one]
  have base : (β * L.X)^2 = β^2 + β * L.X := by
    rw [mul_pow, L.X_sq]
    linear_combination (β * L.X) * unit
  have step (n : Nat) : (β * L.X)^(2^n) = β * L.X + ∑ i ∈ range n, (β^2)^(2^i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_mul, base, L.next_sq, ih, sum_range_succ]
      ring
  have total : ∑ i ∈ range L.bits, (β^2)^(2^i) = 1 := by
    have h := congrArg L.lift ((L.trace_sq L.α⁻¹).trans L.trace_inv)
    change algebraMap L.K L.Next _ = algebraMap L.K L.Next 1 at h
    rw [map_sum, map_one] at h
    rw [← h]
    exact sum_congr rfl fun i _ => by rw [map_pow, map_pow]
  have h := step L.bits
  rw [total, mul_pow, ← map_pow, L.fermat] at h
  have := congrArg (L.lift L.α * ·) h
  simp only [mul_add, mul_one, ← mul_assoc] at this
  change L.lift L.α * β * _ = L.lift L.α * β * _ + _ at this
  rwa [unit, one_mul, one_mul] at this

private theorem trace_double (z : L.Next) :
    ∑ i ∈ range (2 * L.bits), z^(2^i) =
      ∑ i ∈ range L.bits, (z + z^(2^L.bits))^(2^i) := by
  rw [two_mul, sum_range_add]
  simp only [L.next_sq, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_add]

private theorem trace_lift : ∑ i ∈ range L.bits, (L.lift L.α)^(2^i) = 1 := by
  simpa [map_sum, map_pow] using congrArg L.lift L.trace

/-- The extension carries the invariants for the next step. -/
def next : Level where
  K := L.Next
  finite := Finite.of_equiv _ (QuadraticAlgebra.equivProd (1 : L.K) L.α).symm
  α := QuadraticAlgebra.omega
  bits := 2 * L.bits
  card := by
    rw [Nat.card_congr (QuadraticAlgebra.equivProd _ _), Nat.card_prod, L.card, two_mul, pow_add]
  trace := by
    rw [L.trace_double, L.X_conj, ← add_assoc, L.next_two, zero_add, L.trace_lift]
  trace_inv := by
    change ∑ i ∈ range (2 * L.bits), (L.X⁻¹)^(2^i) = 1
    rw [L.X_inv, L.trace_double, L.next_sq, L.X_conj, ← map_pow, L.fermat]
    have : L.X + L.lift L.α + (L.X + L.lift L.α + L.lift L.α) = L.lift L.α := by
      rw [add_assoc L.X (L.lift L.α) (L.lift L.α), L.next_two, add_zero, add_right_comm, L.next_two,
        zero_add]
    rw [this, L.trace_lift]

end Level

/-- GF(2) with `α = 1`. -/
def base : Level where
  K := ZMod 2
  α := 1
  bits := 1
  card := by simp
  trace := by simp
  trace_inv := by simp

/-- Level `k` has `2^(2^k)` elements. -/
def level : Nat → Level
  | 0 => base
  | k+1 => (level k).next

/-- The element stored in a list of `2^k` bits. -/
def element : (k : Nat) → List Bool → (level k).K
  | 0, bs => if bs.headD false then (1 : ZMod 2) else (0 : ZMod 2)
  | k+1, bs => (⟨element k (bs.take (2^k)), element k (bs.drop (2^k))⟩ : (level k).Next)

/-- The field with 2^128 elements that carries the values of the tape. -/
abbrev GF128 := (level 7).K

end BitcoinTape.Tower
