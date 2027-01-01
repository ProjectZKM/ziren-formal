import Projects.Hyperliquid.Funding.Proofs

/-! BTC perpetual funding under the published formula and explicit choices
    of fixed-point scale, logical time boundaries and rounding. -/
open Hyperliquid.Funding
namespace Formal

/-- The hourly cap is symmetric. The interior interest band pays the
    eight-hour interest of 0.01% divided by eight. -/
theorem hyperliquid_funding_rate (mode : Rounding) (p : Int) :
    (-cap ≤ hourlyRate mode p ∧ hourlyRate mode p ≤ cap) ∧
    (8 * cap ≤ rate8 p → hourlyRate mode p = cap) ∧
    (rate8 p ≤ -(8 * cap) → hourlyRate mode p = -cap) ∧
    (interest8 - dampener ≤ p → p ≤ interest8 + dampener →
      rate8 p = interest8 ∧ hourlyRate mode p = 12500000000000) :=
  ⟨rate_bounds mode p, (saturated mode p).1, (saturated mode p).2, interest_band mode p⟩

/-- The amount is a signed account delta. The paired debit and credit sum
    to zero under dual rounding. The oracle is a nonnegative price. -/
theorem hyperliquid_funding_direction (mode : Rounding) (size : Int) (oracle : Nat) (r : Int) :
    (0 ≤ size * r → payment mode size oracle r ≤ 0) ∧
    (size * r ≤ 0 → 0 ≤ payment mode size oracle r) ∧
    payment mode size oracle r + payment (mirror mode) (-size) oracle r = 0 :=
  ⟨(direction mode size oracle r).1, (direction mode size oracle r).2, balanced mode size oracle r⟩

/-- The four policies differ by at most one accounting unit at the same
    signed size, oracle and observed hourly rate. -/
theorem hyperliquid_funding_rounding (mode : Rounding) (size : Int) (oracle : Nat) (r : Int) :
    payment .floor size oracle r ≤ payment mode size oracle r ∧
    payment mode size oracle r ≤ payment .ceil size oracle r ∧
    payment .ceil size oracle r - payment .floor size oracle r ≤ 1 ∧
    -denominator < denominator * payment mode size oracle r - numerator size oracle r ∧
    denominator * payment mode size oracle r - numerator size oracle r < denominator := by
  obtain ⟨lo, hi⟩ := policy_range mode (numerator size oracle r) denominator (by decide)
  exact ⟨lo, hi, narrow _ _, payment_error mode size oracle r⟩

/-- A successful charge consumes the snapshot of exactly one crossed
    logical hour and is independent of the mark price. -/
theorem hyperliquid_funding_charge (mode : Rounding) (s t : Account) (now : Nat)
    (x : Snapshot) (newMark : Nat) :
    (advance mode s now (some x) = some t ↔
      s.lastMs ≤ now ∧ nextBoundary s.lastMs ≤ now ∧ now < nextBoundary s.lastMs + hourMs ∧
      x.boundary = nextBoundary s.lastMs ∧ 0 < x.oracle ∧ -cap ≤ x.rate ∧ x.rate ≤ cap ∧
      t.lastMs = now ∧ t.balance = s.balance + payment mode x.position x.oracle x.rate) ∧
    advance mode s now (some {x with mark := newMark}) = advance mode s now (some x) := by
  refine ⟨?_, mark_irrelevant _ _ _ _ _⟩
  rw [charge_iff, (boundaries _ _).2, and_assoc]

/-- A successful charge cannot be repeated using the same boundary,
    including a retry that presents different prices or a different size. -/
theorem hyperliquid_funding_once (mode : Rounding) (s t : Account) (now : Nat) (x : Snapshot)
    (ok : advance mode s now (some x) = some t) (later : Nat) (y : Snapshot)
    (same : y.boundary = x.boundary) :
    advance mode t later (some y) = none :=
  no_recharge mode s t now x ok later y same

end Formal
