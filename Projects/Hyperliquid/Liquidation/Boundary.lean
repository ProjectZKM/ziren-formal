import Projects.Hyperliquid.Liquidation.Model

/-! Kernel checks on explicit inputs. One unit of mark resolution here is
one micro-dollar. This is a numerical test grid, independent of order ticks. -/
namespace Hyperliquid.Liquidation.Boundary

private def entry : Nat := 80_000_000_000
private def long : Position := ⟨100_000, entry, 1_000_000_000⟩
private def short : Position := ⟨-100_000, entry, 1_000_000_000⟩

/-- 1/80 on the low-notional test cases. -/
private def firstRate (sizeE5 markE6 : Nat) : Rat :=
  (sizeE5 : Rat) * markE6 / 8_000_000

theorem long_marks :
    atMark firstRate long (entry - 1) = true ∧
    atMark firstRate long entry = false ∧
    atMark firstRate long (entry + 1) = false := by decide +kernel

theorem short_marks :
    atMark firstRate short (entry - 1) = false ∧
    atMark firstRate short entry = false ∧
    atMark firstRate short (entry + 1) = true := by decide +kernel

/-- Using the entry for maintenance instead of the mark reverses both decisions. -/
theorem updated_requirement :
    atMark firstRate {long with collateralE6 := 920_500_000} 80_080_000_000 = true ∧
    atMark firstRate {long with collateralE6 := 1_079_500_000} 79_920_000_000 = false :=
  by decide +kernel

theorem signed_pnl :
    pnl long (entry - 1) = -1 ∧ pnl short (entry - 1) = 1 ∧
    pnl long (entry + 1) = 1 ∧ pnl short (entry + 1) = -1 := by decide +kernel

theorem one_lot :
    let p : Position := ⟨1, entry, 10_000⟩
    pnl p (entry - 1) = -1 / 100_000 ∧
    atMark firstRate p (entry - 1) = true ∧
    atMark firstRate p entry = false := by decide +kernel

theorem fractional_margin :
    let p : Position := ⟨1, entry + 1, 10_000⟩
    atMark firstRate p (entry + 1) = true ∧
    atMark firstRate {p with collateralE6 := 10_000 + 1 / 8_000_000} (entry + 1) = false :=
  by decide +kernel

theorem empty_and_insolvent :
    atMark firstRate ⟨0, entry, -1⟩ entry = false ∧
    equity long 70_000_000_000 = -9_000_000_000 ∧
    atMark firstRate long 70_000_000_000 = true := by decide +kernel

/-- At USD 200M, maintenance is USD 200M / 40 - USD 1.875M. -/
theorem upper_tier :
    let p : Position := ⟨200_000_000, 100_000_000_000, 3_125_000_000_000⟩
    liquidatable p p.entryE6 3_125_000_000_000 = false ∧
    liquidatable {p with collateralE6 := 3_124_999_999_999} p.entryE6 3_125_000_000_000 = true :=
  by decide +kernel

theorem backstop_edge :
    let p := {long with collateralE6 := 2_000_000_000 / 3}
    let under := {p with collateralE6 := p.collateralE6 - 1}
    liquidatable p entry 1_000_000_000 = true ∧
    backstopEligible p entry 1_000_000_000 true = false ∧
    backstopEligible under entry 1_000_000_000 false = false ∧
    backstopEligible under entry 1_000_000_000 true = true := by decide +kernel

end Hyperliquid.Liquidation.Boundary
