import Projects.Hyperliquid.Funding.Model

/-! Conservative bounds for a stake-weighted median with unobserved validators.
Prices are micro-USDT per BTC. Stake is an integer in a shared unit. -/
namespace Hyperliquid.ValidatorHistory

abbrev Quotes := List (Nat × Nat)

def mass (p : Nat → Bool) : Quotes → Nat
  | [] => 0
  | (x, w) :: xs => (if p x then w else 0) + mass p xs

def total := mass (fun _ => true)

/-- Allows either tie convention and any intermediate integer price. -/
def WeightedMedian (xs : Quotes) (x : Nat) : Prop :=
  2 * mass (· < x) xs ≤ total xs ∧ 2 * mass (x < ·) xs ≤ total xs

/-- Strict majorities among observed reports, compared to the *full* stake. -/
def certificate (known : Quotes) (stake lo hi : Nat) : Bool :=
  2 * mass (lo ≤ ·) known > stake && 2 * mass (· ≤ hi) known > stake

private theorem mass_le {p q : Nat → Bool} (h : ∀ x, p x → q x)
    (known missing : Quotes) : mass p known ≤ mass q (known ++ missing) := by
  induction known with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rcases a with ⟨x, w⟩
    simp only [List.cons_append, mass]
    apply Nat.add_le_add _ ih
    by_cases hp : p x
    · simp [hp, h _ hp]
    · simp [hp]

/-- The remaining stake may report arbitrary prices. Neither its distribution
nor the number of omitted validators is fixed by the certificate. -/
theorem median_bounds {known missing : Quotes} {stake lo hi x : Nat}
    (hc : certificate known stake lo hi)
    (ht : total (known ++ missing) = stake)
    (hm : WeightedMedian (known ++ missing) x) : lo ≤ x ∧ x ≤ hi := by
  simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at hc
  unfold WeightedMedian at hm
  constructor
  · apply Nat.le_of_not_lt
    intro h
    have := mass_le (p := (lo ≤ ·)) (q := (x < ·))
      (by intro y; simp; omega) known missing
    omega
  · apply Nat.le_of_not_lt
    intro h
    have := mass_le (p := (· ≤ hi)) (q := (· < x))
      (by intro y; simp; omega) known missing
    omega

/-- A singleton certificate forces that median, conditional on the input stake
and on these reports actually being used. -/
theorem forced {known missing : Quotes} {stake px x : Nat}
    (hc : certificate known stake px px)
    (ht : total (known ++ missing) = stake)
    (hm : WeightedMedian (known ++ missing) x) : x = px :=
  Nat.le_antisymm (median_bounds hc ht hm).2 (median_bounds hc ht hm).1

private theorem mass_append (p : Nat → Bool) (xs ys : Quotes) :
    mass p (xs ++ ys) = mass p xs + mass p ys := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    rcases a with ⟨x, w⟩
    simp [mass, ih, Nat.add_assoc]

private theorem mass_total (p : Nat → Bool) (xs : Quotes) : mass p xs ≤ total xs := by
  simpa [total] using mass_le (p := p) (q := fun _ => true) (by simp) xs []

/-- If half or more of the stake is unobserved, the median inequalities alone
admit any price. Assign the entire omitted stake to the candidate price. -/
theorem possible {known : Quotes} {stake : Nat} (h : 2 * total known ≤ stake) (x : Nat) :
    total (known ++ [(x, stake - total known)]) = stake ∧
    WeightedMedian (known ++ [(x, stake - total known)]) x := by
  have ht : total (known ++ [(x, stake - total known)]) = stake := by
    simp [total, mass_append, mass] at *
    omega
  refine ⟨ht, ?_⟩
  unfold WeightedMedian
  rw [ht, mass_append, mass_append]
  have := mass_total (fun y => decide (y < x)) known
  have := mass_total (fun y => decide (x < y)) known
  simp [mass]
  omega

/-- Price and membership may change. Only lower bounds on the two
supporting masses and an upper bound on actual total weight are needed.
Each unit of lost support uses two units of the strict-majority margin. -/
theorem stable_bounds {observed actual : Quotes} {stake growth loss lo hi x : Nat}
    (hc : certificate observed (stake + growth + 2 * loss) lo hi)
    (cap : total actual ≤ stake + growth)
    (lower : mass (lo ≤ ·) observed ≤ mass (lo ≤ ·) actual + loss)
    (upper : mass (· ≤ hi) observed ≤ mass (· ≤ hi) actual + loss)
    (hm : WeightedMedian actual x) : lo ≤ x ∧ x ≤ hi := by
  have enough : certificate actual (total actual) lo hi := by
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
    omega
  exact median_bounds (missing := []) enough (by simp) (by simpa using hm)

open Hyperliquid.Funding

/-- Funding credits are monotone in the price for a short at a nonnegative rate. -/
theorem credit_mono {s r : Int} {p q : Nat} (hs : s ≤ 0) (hr : 0 ≤ r) (hp : p ≤ q) :
    payment .towardZero s p r ≤ payment .towardZero s q r := by
  have ge (x : Nat) : 0 ≤ numerator s x r :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hr
  have mono : numerator s p r ≤ numerator s q r :=
    Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left (by omega) (by omega)) hr
  simp only [payment, rounded, Int.not_lt.mpr (ge p), Int.not_lt.mpr (ge q), false_and, ite_false]
  have : denominator = 100000000000000000000000 := by decide
  rw [this]
  omega

theorem constant_credit {s r c : Int} {lo hi : Nat} (hs : s ≤ 0) (hr : 0 ≤ r)
    (left : payment .towardZero s lo r = c) (right : payment .towardZero s hi r = c)
    (x : Nat) (hx : lo ≤ x ∧ x ≤ hi) : payment .towardZero s x r = c := by
  exact Int.le_antisymm (right ▸ credit_mono hs hr hx.2) (left ▸ credit_mono hs hr hx.1)

end Hyperliquid.ValidatorHistory
