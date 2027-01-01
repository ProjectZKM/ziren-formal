import Projects.Hyperliquid.Liquidation.Proofs

namespace Formal
open Hyperliquid.Liquidation

/-- The isolated margin needed at this mark is maintenance less unrealized PnL. -/
theorem hyperliquid_isolated_liquidation (m : Nat → Nat → Rat) (p : Position) (mark : Nat) :
    atMark m p mark = true ↔ p.sizeE5 ≠ 0 ∧
      p.collateralE6 < m p.sizeE5.natAbs mark -
        (p.sizeE5 : Rat) * ((mark : Rat) - p.entryE6) / 100_000 := by
  rw [trigger_iff]
  grind

/-- Backstop eligibility requires a prior unsuccessful book attempt. -/
theorem hyperliquid_backstop (m : Nat → Nat → Rat) (p : Position) (mark : Nat)
    (failed : Bool) (valid : 0 ≤ m p.sizeE5.natAbs mark) :
    backstopEligible p mark (m p.sizeE5.natAbs mark) failed = true ↔
      failed = true ∧ p.sizeE5 ≠ 0 ∧
        equity p mark < 2 * m p.sizeE5.natAbs mark / 3 :=
  backstop_iff p mark _ failed valid

end Formal
