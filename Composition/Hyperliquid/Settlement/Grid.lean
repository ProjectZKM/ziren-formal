/-! Conditional BTC entry-price model. Quantities are lots of 0.00001 BTC.
All amounts are integer micro-USDC. One tenth of a dollar per BTC is
therefore one micro-USDC per lot. -/
namespace Hyperliquid.Grid

structure Basis where
  lots : Nat
  cost : Nat
  deriving DecidableEq

def price (b : Basis) : Nat := b.cost / b.lots

/-- Flooring the average gives a basis deficit below one tick per lot. -/
theorem price_bounds (b : Basis) (positive : 0 < b.lots) :
    b.lots * price b ≤ b.cost ∧ b.cost < b.lots * (price b + 1) := by
  unfold price
  rw [Nat.mul_add, Nat.mul_one]
  have := Nat.div_add_mod b.cost b.lots
  have := Nat.mod_lt b.cost positive
  omega

def share (b : Basis) (n : Nat) := b.cost * n / b.lots

def after (b : Basis) (n : Nat) : Basis := ⟨b.lots - n, b.cost - share b n⟩

theorem allocated (b : Basis) (n : Nat) (bound : n ≤ b.lots) :
    (after b n).cost + share b n = b.cost ∧ (after b n).lots + n = b.lots := by
  have le : share b n ≤ b.cost := by
    unfold share
    by_cases h : b.lots = 0
    · simp [h]
    have p : b.cost * n / b.lots ≤ b.cost * b.lots / b.lots :=
      Nat.div_le_div_right (Nat.mul_le_mul_left b.cost bound)
    simpa [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h)] using p
  exact ⟨Nat.sub_add_cancel le, Nat.sub_add_cancel bound⟩

theorem final_close (b : Basis) (positive : 0 < b.lots) : after b b.lots = ⟨0, 0⟩ := by
  simp [after, share, Nat.mul_div_cancel _ positive]

/-- Execute a sequence of closes from the independently accumulated opening
basis. No realized PnL field is read. -/
def close (long : Bool) (b : Basis) : List (Nat × Nat) → Option (List Int)
  | [] => if b = ⟨0, 0⟩ then some [] else none
  | (n, value) :: tail => do
    if n = 0 ∨ n > b.lots then none
    else
      let pnl := (value : Int) - ↑(n * price b)
      return (if long then pnl else -pnl) :: (← close long (after b n) tail)

end Hyperliquid.Grid
