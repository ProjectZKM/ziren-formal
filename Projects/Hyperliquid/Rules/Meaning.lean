import Projects.Hyperliquid.Rules.Emit

/-! Independent business predicates for the decoded margin and liquidation queries. -/
namespace Hyperliquid.Rules.Meaning

def agrees [DecidableEq α] (domain : Bool) (actual expected : α) : Bool :=
  !domain || decide (actual = expected)

abbrev Tier := Int × Bool × Int
abbrev Actions := Bool × Bool

theorem tier_disagreement (d : Bool) (a b : Tier) :
    (d && (decide (a.1 ≠ b.1) || (a.2.1 != b.2.1) || decide (a.2.2 ≠ b.2.2))) =
    !agrees d a b := by
  rcases a with ⟨x, y, z⟩
  rcases b with ⟨x', y', z'⟩
  simp [agrees]
  grind

theorem action_disagreement (d : Bool) (a b : Actions) :
    (d && ((a.1 != b.1) || (a.2 != b.2))) = !agrees d a b := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨x', y'⟩
  simp [agrees]
  grind

def tierDomain (n l : Int) := decide (n ≥ 0) && decide (l ≥ 0)

/-- One lot at a price of n represents notional n exactly. -/
def tierModel (n l : Int) : Tier :=
  (Margin.maxLeverage n.toNat, (Margin.initial 1 n.toNat l.toNat).isSome,
    Margin.maintenanceNumerator n.toNat)

def tierSpec (n l : Int) : Tier :=
  (if decide (n > cut) then 20 else 40,
   decide (1 ≤ l) && decide (l ≤ 40) && (decide (l ≤ 20) || decide (n ≤ cut)),
   if decide (n ≤ cut) then n else 2 * n - cut)

theorem tier_projection (n l : Int) (ok : tierDomain n l = true) :
    margin cut n l = tierModel n l := by
  simp [tierDomain] at ok
  simpa [tierModel, Margin.notional, Int.toNat_of_nonneg ok.1, Int.toNat_of_nonneg ok.2]
    using margin_model 1 n.toNat l.toNat

def tierBusiness (n l : Int) : Bool :=
  agrees (tierDomain n l) (tierModel n l) (tierSpec n l)

theorem tier_true (n l : Int) : tierBusiness n l = true := by
  by_cases h : tierDomain n l = true
  · rw [tierBusiness, ← tier_projection n l h]
    simp [agrees, h, tierSpec, margin, marginRule, Term.eval]
    grind
  · simp [tierBusiness, agrees, h]

def actionDomain (r f : Int) := decide (r ≥ 0) && (decide (f = 0) || decide (f = 1))

/-- At equal entry and mark the given collateral is exactly the supplied
equity. This realizes the linear projection for any signed amount. -/
def actionModel (s e r f : Int) : Actions :=
  let p : Liquidation.Position := ⟨s, 0, e⟩
  (Liquidation.liquidatable p 0 r, Liquidation.backstopEligible p 0 r (decide (f = 1)))

def actionSpec (s e r f : Int) : Actions :=
  let gap := r - e
  (decide (s ≠ 0) && decide (gap > 0),
   decide (s ≠ 0) && decide (f = 1) && decide (3 * gap > r))

theorem action_projection (s e r f : Int) (ok : actionDomain r f = true) :
    liquidation s e r f = actionModel s e r f := by
  simp [actionDomain] at ok
  have flag : (if decide (f = 1) then (1 : Int) else 0) = f := by grind
  have h := liquidation_model ⟨s, 0, e⟩ 0 r 1 (by decide) e r
    (by simp [Liquidation.equity, Liquidation.pnl]; grind) (by simp) (decide (f = 1))
  rw [flag] at h
  exact h

def actionBusiness (s e r f : Int) : Bool :=
  agrees (actionDomain r f) (actionModel s e r f) (actionSpec s e r f)

theorem action_true (s e r f : Int) : actionBusiness s e r f = true := by
  by_cases h : actionDomain r f = true
  · rw [actionBusiness, ← action_projection s e r f h]
    have nonneg : r ≥ 0 := by simpa [actionDomain] using (Bool.and_eq_true _ _).mp h |>.1
    simp [agrees, h, actionSpec, liquidation, liquidationRule, Term.eval]
    grind
  · simp [actionBusiness, agrees, h]

end Hyperliquid.Rules.Meaning
