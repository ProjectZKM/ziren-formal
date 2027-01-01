import Std

/-! Exact arithmetic for the isolated BTC perpetual at an externally supplied mark.
The collateral balance includes settled cash flows and excludes unrealized PnL. -/
namespace Hyperliquid.Liquidation

structure Position where
  sizeE5 : Int
  entryE6 : Nat
  collateralE6 : Rat
  deriving Repr, DecidableEq

/-- Signed BTC. A negative value denotes a short position. -/
def quantity (p : Position) : Rat := (p.sizeE5 : Rat) / 100_000

/-- PnL and equity are in millionths of a quote unit. Cast before subtracting. -/
def pnl (p : Position) (markE6 : Nat) : Rat :=
  quantity p * ((markE6 : Rat) - (p.entryE6 : Rat))

def equity (p : Position) (markE6 : Nat) : Rat := p.collateralE6 + pnl p markE6

/-- An open position breaches maintenance strictly below the requirement. -/
def liquidatable (p : Position) (markE6 : Nat) (maintenanceE6 : Rat) : Bool :=
  decide (p.sizeE5 ≠ 0 ∧ equity p markE6 < maintenanceE6)

/-- Supply the absolute BTC lot count and the same mark to the external margin rule. -/
def atMark (maintenance : Nat → Nat → Rat) (p : Position) (markE6 : Nat) : Bool :=
  liquidatable p markE6 (maintenance p.sizeE5.natAbs markE6)

/-- Numeric threshold for backstop eligibility. The caller supplies the result
of a prior order-book liquidation attempt and the remaining position. -/
def backstopEligible (p : Position) (markE6 : Nat) (maintenanceE6 : Rat)
    (bookUnsuccessful : Bool) : Bool :=
  bookUnsuccessful && liquidatable p markE6 maintenanceE6 &&
    decide (3 * equity p markE6 < 2 * maintenanceE6)

end Hyperliquid.Liquidation
