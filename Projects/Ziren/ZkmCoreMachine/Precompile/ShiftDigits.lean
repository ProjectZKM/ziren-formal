import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Arithmetic of a shift by `8 q + r` bits on base-256 digits.

A shift row multiplies every digit by a power of two and splits the product into a low digit and
a carry. The carries move to the next digit, and the digits move by `q` places. -/

namespace ZirenDet.Bridge.Precompile.Shift
open Finset

/-- The value of the first `n` digits. -/
def digits (b : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ range n, b k * 256 ^ k

theorem digits_succ (b : ℕ → ℕ) (n : ℕ) : digits b (n + 1) = digits b n + b n * 256 ^ n :=
  sum_range_succ _ _

theorem digits_add (b : ℕ → ℕ) (m n : ℕ) :
    digits b (m + n) = digits b m + 256 ^ m * digits (fun k => b (m + k)) n := by
  unfold digits
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [pow_add]
  ring

theorem digits_congr {b b' : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, b k = b' k) :
    digits b n = digits b' n :=
  sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]

theorem digits_lt {b : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, b k ≤ 255) → digits b n < 256 ^ n
  | 0, _ => by simp [digits]
  | n + 1, h => by
    have low := digits_lt (n := n) fun k hk => h k (by omega)
    have top := Nat.mul_le_mul_right (256 ^ n) (h n (by omega))
    rw [digits_succ, pow_succ]
    omega

theorem digits_zero {b : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, b k = 0) : digits b n = 0 :=
  sum_eq_zero fun k hk => by rw [h k (mem_range.mp hk), zero_mul]

/-- A number with one digit. -/
theorem digits_head {b : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, b (k + 1) = 0) :
    digits b (n + 1) = b 0 := by
  have rest : ∀ k < n, b (1 + k) = 0 := fun k hk => by rw [Nat.add_comm]; exact h k hk
  rw [Nat.add_comm n 1, digits_add, digits_zero rest]
  simp [digits]

theorem digits_ge {b : ℕ → ℕ} {n k : ℕ} (hk : k < n) : b k * 256 ^ k ≤ digits b n :=
  single_le_sum (f := fun k => b k * 256 ^ k) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)

/-- Equal digits 255 are one less than a power of 256. -/
theorem digits_fill (f : ℕ) : ∀ n : ℕ, digits (fun _ => 255 * f) n + f = f * 256 ^ n
  | 0 => by simp [digits]
  | n + 1 => by
    have := digits_fill f n
    rw [digits_succ, pow_succ]
    linear_combination this

/-- A low digit of a product with `2^r` leaves room for a carry below `2^r`. -/
theorem byte_room {x lo hi c r : ℕ} (hr : r ≤ 8) (e : x * 2 ^ r = lo + 256 * hi) (hl : lo ≤ 255)
    (hc : c < 2 ^ r) : lo + c ≤ 255 := by
  interval_cases r <;> norm_num at e hc <;> omega

/-! ### Left -/

/-- The carry into digit `k`. -/
def carry (hi : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hi k

theorem left_prefix {x lo hi : ℕ → ℕ} {t : ℕ} : ∀ {n : ℕ},
    (∀ k < n, x k * t = lo k + 256 * hi k) →
    digits (fun k => lo k + carry hi k) n + carry hi n * 256 ^ n = digits x n * t
  | 0, _ => by simp [digits, carry]
  | n + 1, h => by
    have ih := left_prefix (n := n) fun k hk => h k (by omega)
    have e := h n (by omega)
    rw [digits_succ, digits_succ, pow_succ]
    change digits _ n + (lo n + carry hi n) * 256 ^ n + hi n * (256 ^ n * 256) =
      (digits x n + x n * 256 ^ n) * t
    linear_combination ih - 256 ^ n * e

/-- Digits moved up by `q` places after the multiplication with `t`. -/
theorem left_digits {x lo hi z : ℕ → ℕ} {t q m : ℕ}
    (h : ∀ k < q + m, x k * t = lo k + 256 * hi k)
    (hz : ∀ k < q + m, z k = if q ≤ k then lo (k - q) + carry hi (k - q) else 0) :
    ∃ c, digits z (q + m) + c * 256 ^ (q + m) = digits x (q + m) * (t * 256 ^ q) := by
  have low : digits z q = 0 := digits_zero fun k hk => by
    rw [hz k (by omega), ite_eq_right_iff]
    intro
    omega
  have high : digits (fun k => z (q + k)) m = digits (fun k => lo k + carry hi k) m :=
    digits_congr fun k hk => by
      rw [hz (q + k) (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have key := left_prefix (n := m) fun k hk => h k (by omega)
  refine ⟨carry hi m + digits (fun k => x (m + k)) q * t, ?_⟩
  rw [digits_add z, low, high, Nat.add_comm q m, digits_add x, pow_add]
  linear_combination 256 ^ q * key

/-! ### Right -/

theorem right_prefix {x lo hi : ℕ → ℕ} {t : ℕ} : ∀ {n : ℕ},
    (∀ k < n, x k * t = lo k + 256 * hi k) →
    256 * digits (fun k => hi k + lo (k + 1)) n + lo 0 = digits x n * t + lo n * 256 ^ n
  | 0, _ => by simp [digits]
  | n + 1, h => by
    have ih := right_prefix (n := n) fun k hk => h k (by omega)
    have e := h n (by omega)
    rw [digits_succ, digits_succ, pow_succ]
    linear_combination ih - 256 ^ n * e

/-- Digits moved down by `q` places after the multiplication with `t = 2^(8 - r)`. The digits
from 32 on repeat the fill byte `255 f`. The result is the quotient of the signed value
`x - 2^256 f`, up to the multiple `2^256 f`. -/
theorem right_digits {x lo hi z : ℕ → ℕ} {a t q f : ℕ} (ha : a * t = 256)
    (h : ∀ k < q + 32, x k * t = lo k + 256 * hi k)
    (fill : ∀ k, x (32 + k) = 255 * f) (top : lo (q + 32) + f * t = f * 256)
    (hz : ∀ k < 32, z k = hi (q + k) + lo (q + k + 1))
    (byte : ∀ k < q, hi k + lo (k + 1) ≤ 255) (b0 : lo 0 ≤ 255) :
    (digits z 32 : ℤ) =
      ((digits x 32 : ℤ) - f * 2 ^ 256) / ((a * 256 ^ q : ℕ) : ℤ) + f * 2 ^ 256 := by
  have key := right_prefix h
  have moved : digits (fun k => hi (q + k) + lo (q + k + 1)) 32 = digits z 32 :=
    digits_congr fun k hk => (hz k hk).symm
  have low := digits_lt byte
  have ones := digits_fill f q
  have ext : digits (fun k => x (32 + k)) q = digits (fun _ => 255 * f) q :=
    digits_congr fun k _ => fill k
  rw [digits_add _ q 32, moved, Nat.add_comm q 32, digits_add x, ext] at key
  rw [Nat.add_comm q 32] at top
  have unit : (2 : ℤ) ^ 256 = 256 ^ 32 := by norm_num
  have pos : 0 < a := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ha
  generalize digits (fun k => hi k + lo (k + 1)) q = u at key low
  generalize digits (fun _ => 255 * f) q = d at key ones
  generalize digits z 32 = v at key ⊢
  generalize digits x 32 = y at key ⊢
  generalize lo (32 + q) = l at key top
  generalize lo 0 = l0 at key b0
  rw [unit, pow_add] at *
  generalize (256 : ℕ) ^ q = s at key low ones ⊢
  have key' : (256 : ℤ) * (u + s * v) + l0 = (y + 256 ^ 32 * d) * t + l * (256 ^ 32 * s) := by
    exact_mod_cast key
  have ha' : (a : ℤ) * t = 256 := by exact_mod_cast ha
  have top' : (l : ℤ) + f * t = f * 256 := by exact_mod_cast top
  have ones' : (d : ℤ) + f = f * s := by exact_mod_cast ones
  have low' : (u : ℤ) + 1 ≤ s := by exact_mod_cast low
  have b0' : (l0 : ℤ) ≤ 255 := by exact_mod_cast b0
  have pos' : (0 : ℤ) < a := by exact_mod_cast pos
  have u0 : (0 : ℤ) ≤ u := Int.natCast_nonneg _
  have l00 : (0 : ℤ) ≤ l0 := Int.natCast_nonneg _
  -- The rest of the division.
  have rest : 256 * ((y : ℤ) - f * 256 ^ 32 - (v - f * 256 ^ 32) * (a * s)) =
      256 * (a * u) + a * l0 := by
    linear_combination (-(a : ℤ)) * key' + (-(y : ℤ) - 256 ^ 32 * d + f * (256 ^ 32 * s)) * ha' -
      a * 256 ^ 32 * s * top' - 256 * 256 ^ 32 * ones'
  have p1 : (0 : ℤ) ≤ a * u := mul_nonneg pos'.le u0
  have p2 : (0 : ℤ) ≤ a * l0 := mul_nonneg pos'.le l00
  have p3 : (a : ℤ) * l0 ≤ a * 255 := mul_le_mul_of_nonneg_left b0' pos'.le
  have p4 : (a : ℤ) * (u + 1) ≤ a * s := mul_le_mul_of_nonneg_left low' pos'.le
  rw [mul_add, mul_one] at p4
  have quotient : ((y : ℤ) - f * 256 ^ 32) / (a * s) = v - f * 256 ^ 32 := by
    rw [show (y : ℤ) - f * 256 ^ 32 = ((y : ℤ) - f * 256 ^ 32 - (v - f * 256 ^ 32) * (a * s)) +
      (v - f * 256 ^ 32) * (a * s) by ring, Int.add_mul_ediv_right _ _ (by linarith),
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
  rw [Nat.cast_mul, quotient]
  ring

/-- A shift by at least 256 bits leaves the fill. -/
theorem right_all {y f n : ℕ} (hy : y < 2 ^ 256) (hf : f ≤ 1) (hn : 256 ≤ n) :
    ((y : ℤ) - f * 2 ^ 256) / 2 ^ n = -f := by
  have big : (2 : ℤ) ^ 256 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hy' : (y : ℤ) < 2 ^ 256 := by exact_mod_cast hy
  have y0 : (0 : ℤ) ≤ y := Int.natCast_nonneg _
  have pos : (0 : ℤ) < 2 ^ n := by positivity
  interval_cases f
  · rw [Nat.cast_zero, zero_mul, sub_zero, neg_zero]
    exact Int.ediv_eq_zero_of_lt y0 (by linarith)
  · rw [Nat.cast_one, one_mul, show (y : ℤ) - 2 ^ 256 = (y - 2 ^ 256 + 2 ^ n) + (-1) * 2 ^ n by ring,
      Int.add_mul_ediv_right _ _ pos.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith),
      zero_add]

end ZirenDet.Bridge.Precompile.Shift
