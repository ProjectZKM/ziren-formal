import Projects.Hyperliquid.Liquidation.Model

namespace Hyperliquid.Liquidation

theorem equity_at_entry (p : Position) : equity p p.entryE6 = p.collateralE6 := by
  unfold equity pnl
  grind

theorem equity_delta (p : Position) (a b : Nat) :
    equity p b - equity p a = quantity p * ((b : Rat) - (a : Rat)) := by
  unfold equity pnl
  grind

theorem trigger_iff (m : Nat → Nat → Rat) (p : Position) (mark : Nat) :
    atMark m p mark = true ↔ p.sizeE5 ≠ 0 ∧
      p.collateralE6 + (p.sizeE5 : Rat) * ((mark : Rat) - p.entryE6) / 100_000 <
        m p.sizeE5.natAbs mark := by
  simp only [atMark, liquidatable, equity, pnl, quantity]
  grind

theorem safe_iff (p : Position) (mark : Nat) (mm : Rat) :
    liquidatable p mark mm = false ↔ p.sizeE5 = 0 ∨ mm ≤ equity p mark := by
  simp only [liquidatable, decide_eq_false_iff_not, ← Rat.not_lt]
  grind

theorem at_equality (p : Position) (mark : Nat) :
    liquidatable p mark (equity p mark) = false :=
  (safe_iff ..).mpr (.inr Rat.le_refl)

theorem no_position (m : Nat → Nat → Rat) (p : Position) (mark : Nat) (flat : p.sizeE5 = 0) :
    atMark m p mark = false :=
  (safe_iff ..).mpr (.inl flat)

theorem top_up_safe (p : Position) (mark : Nat) (mm extra : Rat) (amount : 0 ≤ extra)
    (safe : liquidatable p mark mm = false) :
    liquidatable {p with collateralE6 := p.collateralE6 + extra} mark mm = false := by
  rw [safe_iff] at safe ⊢
  simp only [equity, pnl, quantity] at safe ⊢
  grind

/-- A sufficient condition for safety to persist across marks even when
the active margin tier changes. -/
theorem safe_reprice (m : Nat → Nat → Rat) (p : Position) (a b : Nat)
    (safe : atMark m p a = false)
    (change : m p.sizeE5.natAbs b - m p.sizeE5.natAbs a ≤
      quantity p * ((b : Rat) - (a : Rat))) : atMark m p b = false := by
  rw [atMark, safe_iff] at safe ⊢
  rw [← equity_delta] at change
  grind

/-- At this mark the active tier has rate r and a cumulative deduction d.
For a long quantity q, the tier's threshold is (q * entry - collateral - d) / (q * (1 - r)). -/
theorem long_threshold (m : Nat → Nat → Rat) (p : Position) (mark : Nat) (r d : Rat)
    (long : 0 < p.sizeE5) (rate : r < 1)
    (tier : m p.sizeE5.natAbs mark = quantity p * mark * r - d) :
    atMark m p mark = true ↔
      (mark : Rat) < (quantity p * p.entryE6 - p.collateralE6 - d) / (quantity p * (1 - r)) := by
  have pos : 0 < quantity p := by
    unfold quantity
    have := Rat.intCast_pos.mpr long
    grind
  have denom := Rat.mul_pos pos (show 0 < 1 - r by grind)
  simp only [atMark, liquidatable, decide_eq_true_eq, tier, equity, pnl,
    Rat.lt_div_iff denom]
  grind

/-- For a short the inequality reverses and the denominator contains 1 + r. -/
theorem short_threshold (m : Nat → Nat → Rat) (p : Position) (mark : Nat) (r d : Rat)
    (short : p.sizeE5 < 0) (rate : 0 ≤ r)
    (tier : m p.sizeE5.natAbs mark = -quantity p * mark * r - d) :
    atMark m p mark = true ↔
      (-quantity p * p.entryE6 + p.collateralE6 + d) / (-quantity p * (1 + r)) < (mark : Rat) := by
  have pos : 0 < -quantity p := by
    unfold quantity
    have h := Rat.intCast_pos.mpr (show 0 < -p.sizeE5 by omega)
    rw [Rat.intCast_neg] at h
    grind
  have denom := Rat.mul_pos pos (show 0 < 1 + r by grind)
  simp only [atMark, liquidatable, decide_eq_true_eq, tier, equity, pnl,
    Rat.div_lt_iff denom]
  grind

theorem backstop_iff (p : Position) (mark : Nat) (mm : Rat) (failed : Bool) (valid : 0 ≤ mm) :
    backstopEligible p mark mm failed = true ↔
      failed = true ∧ p.sizeE5 ≠ 0 ∧ equity p mark < 2 * mm / 3 := by
  simp only [backstopEligible, Bool.and_eq_true, liquidatable, decide_eq_true_eq]
  grind

end Hyperliquid.Liquidation
