import Projects.Hyperliquid.Margin.Model

/-! Exact opening requirements and their relation to the piecewise-affine
maintenance schedule. Inequalities concern rational amounts before rounding. -/
namespace Hyperliquid.Margin

/-- No rational division by a user-supplied zero can authorize an opening. -/
theorem initial_iff {q p l : Nat} {amount : Rat} :
    initial q p l = some amount ↔
      0 < l ∧ l ≤ maxLeverage (notional q p) ∧
      amount * ((sizeScale * l : Nat) : Rat) = (notional q p : Rat) := by
  unfold initial
  dsimp only
  split
  · rename_i ok
    have nz : ((sizeScale * l : Nat) : Rat) ≠ 0 := by
      rw [Ne, Rat.natCast_eq_zero_iff]
      exact Nat.ne_of_gt (Nat.mul_pos (by decide) ok.1)
    constructor
    · rintro h
      cases Option.some.inj h
      exact ⟨ok.1, ok.2, Rat.div_mul_cancel nz⟩
    · rintro ⟨_, _, eq⟩
      rw [← eq, Rat.mul_div_cancel nz]
  · rename_i bad
    simp only [reduceCtorEq, false_iff]
    exact fun h => bad ⟨h.1, h.2.1⟩

theorem rejected (q p l : Nat) :
    initial q p l = none ↔ l = 0 ∨ maxLeverage (notional q p) < l := by
  unfold initial
  dsimp only
  split <;> simp <;> omega

/-- The common denominator is positive, so the executable rational can
    equivalently be compared by cross multiplication. -/
theorem maintenance_exact (n : Nat) :
    maintenanceAt n * (maintenanceDenominator : Rat) = (maintenanceNumerator n : Rat) :=
  Rat.div_mul_cancel (by decide)

theorem lower_tier {n : Nat} (h : n ≤ threshold) :
    maintenanceAt n = (n : Rat) / 8_000_000 := by
  unfold maintenanceAt maintenanceNumerator
  rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
  rfl

/-- Extend the upper formula to the common endpoint to check the deduction.
    The deduction is 1,875,000 quote units, expressed in millionths. -/
theorem upper_tier {n : Nat} (h : threshold ≤ n) :
    maintenanceAt n = (n : Rat) / 4_000_000 - 1_875_000_000_000 := by
  have eq : maintenanceNumerator n + 15_000_000_000_000_000_000 = n * 2 := by
    unfold maintenanceNumerator threshold sizeScale priceScale at *
    omega
  have scaled := congrArg (fun k : Nat => (k : Rat)) eq
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at scaled
  change (maintenanceNumerator n : Rat) / 8_000_000 = _
  grind

/-- Published tier-rate formula, including the lower-tier-inclusive breakpoint. -/
theorem tier_formula (n : Nat) :
    maintenanceAt n = (n : Rat) / ((2 * maxLeverage n * sizeScale : Nat) : Rat)
      - (if n ≤ threshold then 0 else 1_875_000_000_000) := by
  unfold maxLeverage
  by_cases h : n ≤ threshold
  · rw [ite_eq_left h, ite_eq_left h, lower_tier h]
    change (n : Rat) / 8_000_000 = (n : Rat) / 8_000_000 - 0
    grind
  · rw [ite_eq_right h, ite_eq_right h, upper_tier (by omega : threshold ≤ n)]
    rfl

theorem continuous_at_threshold (extra : Nat) :
    maintenanceAt (threshold + extra) =
      maintenanceAt threshold + (extra : Rat) / 4_000_000 := by
  rw [upper_tier (Nat.le_add_right _ _), upper_tier (Nat.le_refl _), Rat.natCast_add]
  grind

theorem maintenance_increasing {a b : Nat} (h : a < b) :
    maintenanceAt a < maintenanceAt b := by
  change (maintenanceNumerator a : Rat) / (maintenanceDenominator : Rat) < maintenanceAt b
  rw [Rat.div_lt_iff (by decide), maintenance_exact, Rat.natCast_lt_natCast]
  unfold maintenanceNumerator
  omega

/-- Cross multiplication avoids reliance on any display precision. -/
theorem fraction_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / b ≤ (c : Rat) / d ↔ a * d ≤ c * b := by
  have pos : 0 < ((b * d : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.mul_pos hb hd)
  have scale : ∀ x y : Rat, x ≤ y ↔ x * ((b * d : Nat) : Rat) ≤ y * ((b * d : Nat) : Rat) :=
    fun _ _ => ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt pos),
      fun h => Rat.le_of_mul_le_mul_right h pos⟩
  rw [scale, Rat.natCast_mul, ← Rat.mul_assoc, Rat.div_mul_cancel (by simp; omega),
      Rat.mul_comm (b : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel (by simp; omega)]
  simp only [← Rat.natCast_mul, Rat.natCast_le_natCast]

/-- Raising the user's leverage weakly lowers the opening requirement. -/
theorem initial_antitone {q p l k : Nat} {a b : Rat}
    (left : initial q p l = some a) (right : initial q p k = some b) (le : l ≤ k) :
    b ≤ a := by
  unfold initial at left right
  dsimp only at left right
  split at left <;> try contradiction
  split at right <;> try contradiction
  rename_i hl hk
  cases Option.some.inj left
  cases Option.some.inj right
  apply (fraction_le (Nat.mul_pos (by decide) hk.1) (Nat.mul_pos (by decide) hl.1)).2
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)

/-- Maintenance is at most half the initial requirement at any admissible leverage. -/
theorem maintenance_bound {q p l : Nat} {amount : Rat}
    (ok : initial q p l = some amount) :
    maintenance q p + maintenance q p ≤ amount := by
  unfold initial at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i valid
  cases Option.some.inj ok
  let n := notional q p
  have h : (2 * maintenanceNumerator n) * l ≤ n * maintenanceFactor := by
    have hi := Nat.mul_le_mul_left (2 * maintenanceNumerator n) valid.2
    apply Nat.le_trans hi
    change (2 * maintenanceNumerator n) * maxLeverage n ≤ n * maintenanceFactor
    unfold maxLeverage maintenanceNumerator maintenanceFactor
    split <;> omega
  have sum : maintenance q p + maintenance q p =
      ((2 * maintenanceNumerator n : Nat) : Rat) / (maintenanceDenominator : Rat) := by
    change maintenanceAt n + maintenanceAt n = _
    rw [Rat.natCast_mul, maintenanceAt, Rat.natCast_ofNat]
    grind
  rw [sum]
  apply (fraction_le (by decide) (Nat.mul_pos (by decide) valid.1)).2
  rw [Nat.mul_comm sizeScale, ← Nat.mul_assoc, maintenanceDenominator,
      ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

end Hyperliquid.Margin
