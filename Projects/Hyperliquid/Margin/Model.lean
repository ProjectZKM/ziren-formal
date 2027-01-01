import Std

/-! BTC perpetual margin for the standard two-tier mainnet table.
The input quantity is absolute and measured in 10⁻⁵ BTC. Prices and outputs
use 10⁻⁶ quote units. Internal notional values retain both scales. -/
namespace Hyperliquid.Margin

def sizeScale : Nat := 100_000
def priceScale : Nat := 1_000_000

def notional (sizeE5 markE6 : Nat) : Nat := sizeE5 * markE6

/-- Inclusive end of the 40x tier, expressed in 10⁻¹¹ quote units. -/
def threshold : Nat := 150_000_000 * sizeScale * priceScale

def maxLeverage (n : Nat) : Nat := if n ≤ threshold then 40 else 20

/-- The admission check applies when opening at the requested integer leverage. -/
def initial (sizeE5 markE6 leverage : Nat) : Option Rat :=
  let n := notional sizeE5 markE6
  if 0 < leverage ∧ leverage ≤ maxLeverage n then
    some ((n : Rat) / ((sizeScale * leverage : Nat) : Rat))
  else none

/-- Common rate denominator for 1/80 below the breakpoint and 1/40 above it. -/
def maintenanceFactor : Nat := 80
def maintenanceDenominator : Nat := maintenanceFactor * sizeScale

/-- The upper rate applies only to the excess. Natural subtraction computes max(n − T, 0). -/
def maintenanceNumerator (n : Nat) : Nat := n + (n - threshold)

def maintenanceAt (n : Nat) : Rat :=
  (maintenanceNumerator n : Rat) / (maintenanceDenominator : Rat)

/-- Exact maintenance in millionths, with no dependence on the selected leverage. -/
def maintenance (sizeE5 markE6 : Nat) : Rat := maintenanceAt (notional sizeE5 markE6)

end Hyperliquid.Margin
