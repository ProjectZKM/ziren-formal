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

end Hyperliquid.ValidatorHistory
