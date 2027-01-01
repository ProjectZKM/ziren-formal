import Projects.Hyperliquid.Margin.Proofs

/-! Exact BTC perpetual margin requirements under the documented mainnet
table. Account equity, position admission by the venue and funding are external. -/
open Hyperliquid.Margin

namespace Formal

/-- The user chooses an integer leverage for opening. The requirement uses
    this choice, subject to the tier cap at the marked notional. -/
theorem hyperliquid_margin_opening (q p l : Nat) (amount : Rat) :
    initial q p l = some amount ↔
      0 < l ∧ l ≤ maxLeverage (q * p) ∧
      amount * ((100_000 * l : Nat) : Rat) = ((q * p : Nat) : Rat) :=
  initial_iff

/-- The two maintenance rates meet at exactly 150 million. -/
theorem hyperliquid_margin_tiers (n extra : Nat) :
    maxLeverage n = (if n ≤ 15_000_000_000_000_000_000 then 40 else 20) ∧
    maintenanceAt n = (n : Rat) / ((2 * maxLeverage n * sizeScale : Nat) : Rat)
      - (if n ≤ threshold then 0 else 1_875_000_000_000) ∧
    maintenanceAt (threshold + extra) =
      maintenanceAt threshold + (extra : Rat) / 4_000_000 :=
  ⟨rfl, tier_formula n, continuous_at_threshold extra⟩

/-- Higher admissible leverage weakly reduces the initial margin.
    Both initial requirements cover at least twice the same maintenance amount. -/
theorem hyperliquid_margin_leverage {q p l k : Nat} {a b : Rat}
    (left : initial q p l = some a) (right : initial q p k = some b) (le : l ≤ k) :
    b ≤ a ∧ maintenance q p + maintenance q p ≤ b ∧ maintenance q p + maintenance q p ≤ a :=
  ⟨initial_antitone left right le, maintenance_bound right, maintenance_bound left⟩

end Formal
