import Projects.Hyperliquid.Margin.Model
import Projects.Hyperliquid.Liquidation.Model

/-! Exact linear projections of BTC leverage, maintenance and liquidation rules. -/
namespace Hyperliquid.Rules

inductive Var where
  | n | leverage | lots | equity | required | failed

inductive Term : Type → Type where
  | arg (key : Var) : Term Int
  | num (n : Int) : Term Int
  | add (x y : Term Int) : Term Int
  | sub (x y : Term Int) : Term Int
  | scale (k : Nat) (x : Term Int) : Term Int
  | branch (p : Term Bool) (x y : Term Int) : Term Int
  | lt (x y : Term Int) : Term Bool
  | le (x y : Term Int) : Term Bool
  | eq (x y : Term Int) : Term Bool
  | ne (x y : Term Int) : Term Bool
  | both (p q : Term Bool) : Term Bool

def Term.eval (s : Var → Int) : Term α → α
  | .arg k => s k
  | .num n => n
  | .add x y => x.eval s + y.eval s
  | .sub x y => x.eval s - y.eval s
  | .scale k x => k * x.eval s
  | .branch p x y => if p.eval s then x.eval s else y.eval s
  | .lt x y => decide (x.eval s < y.eval s)
  | .le x y => decide (x.eval s ≤ y.eval s)
  | .eq x y => decide (x.eval s = y.eval s)
  | .ne x y => decide (x.eval s ≠ y.eval s)
  | .both p q => p.eval s && q.eval s

inductive MarginMode | normal | boundary | deduction
inductive LiquidationMode | normal | boundary | backstop

/-- Output is the leverage cap, admission decision and maintenance numerator. -/
def marginRule (cut : Int) (mode : MarginMode) : Term Int × Term Bool × Term Int :=
  let n := Term.arg .n
  let l := Term.arg .leverage
  let t := Term.num cut
  let lower := match mode with | .boundary => Term.lt n t | _ => Term.le n t
  let excess := match mode with | .deduction => n | _ => Term.sub n t
  let cap := Term.branch lower (.num 40) (.num 20)
  (cap, .both (.lt (.num 0) l) (.le l cap), .add n (.branch (.lt t n) excess (.num 0)))

/-- The second decision includes a prior unsuccessful order-book attempt. -/
def liquidationRule (mode : LiquidationMode) : Term Bool × Term Bool :=
  let e := Term.arg .equity
  let r := Term.arg .required
  let breach := match mode with | .boundary => Term.le | _ => Term.lt
  let trigger := match mode with | .backstop => Term.le | _ => Term.lt
  let hit := Term.both (.ne (.arg .lots) (.num 0)) (breach e r)
  (hit, .both (.both (.eq (.arg .failed) (.num 1)) hit) (trigger (.scale 3 e) (.scale 2 r)))

def margin (cut n leverage : Int) (mode := MarginMode.normal) : Int × Bool × Int :=
  let s : Var → Int := fun | .n => n | .leverage => leverage | _ => 0
  let (cap, ok, charge) := marginRule cut mode
  (cap.eval s, ok.eval s, charge.eval s)

def liquidation (lots equity required failed : Int)
    (mode := LiquidationMode.normal) : Bool × Bool :=
  let s : Var → Int := fun
    | .lots => lots | .equity => equity | .required => required | .failed => failed | _ => 0
  let (hit, stop) := liquidationRule mode
  (hit.eval s, stop.eval s)

def cut : Int := Margin.threshold

/-- Shifting both coordinates by the tier threshold leaves the decisions
unchanged and shifts the maintenance numerator by exactly that amount.
This permits TLC to evaluate one-unit offsets around the full E11 limit. -/
theorem centered (n l : Int) :
    margin 0 (n - cut) l =
      ((margin cut n l).1, (margin cut n l).2.1, (margin cut n l).2.2 - cut) := by
  simp [margin, marginRule, Term.eval]
  grind

theorem margin_model (q p l : Nat) :
    let n := Margin.notional q p
    margin cut n l = ((Margin.maxLeverage n : Int), (Margin.initial q p l).isSome,
      (Margin.maintenanceNumerator n : Int)) := by
  simp [margin, marginRule, Term.eval, cut, Margin.maxLeverage, Margin.initial,
    Margin.maintenanceNumerator]
  grind

/-- The admission result selects whether the exact rational initial amount
is present. Maintenance uses the original positive denominator. -/
theorem margin_amounts (q p l : Nat) :
    let n := Margin.notional q p
    let out := margin cut n l
    (if out.2.1 then some ((n : Rat) / ((Margin.sizeScale * l : Nat) : Rat)) else none)
        = Margin.initial q p l ∧
    ((out.2.2 : Rat) / Margin.maintenanceDenominator) = Margin.maintenance q p := by
  dsimp only
  rw [margin_model]
  simp [Margin.initial, Margin.maintenance, Margin.maintenanceAt]
  rfl

/-- The two signed integer amounts represent equity and maintenance in a
common positive scale. There is no intermediate rounding. -/
theorem liquidation_model (p : Liquidation.Position) (mark : Nat) (mm scale : Rat)
    (pos : 0 < scale) (e r : Int)
    (eqty : (e : Rat) = Liquidation.equity p mark * scale)
    (req : (r : Rat) = mm * scale) (failed : Bool) :
    liquidation p.sizeE5 e r (if failed then 1 else 0) =
      (Liquidation.liquidatable p mark mm, Liquidation.backstopEligible p mark mm failed) := by
  have breach : e < r ↔ Liquidation.equity p mark < mm := by
    rw [← Rat.intCast_lt_intCast, eqty, req, Rat.mul_lt_mul_right pos]
  have trigger : 3 * e < 2 * r ↔ 3 * Liquidation.equity p mark < 2 * mm := by
    rw [← Rat.intCast_lt_intCast, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_ofNat,
      Rat.intCast_ofNat, eqty, req, ← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_lt_mul_right pos]
  cases failed <;> simp [liquidation, liquidationRule, Term.eval, Liquidation.liquidatable,
    Liquidation.backstopEligible, breach, trigger] <;> grind

def scaled (x y : Rat) : Int := x.num * y.den

theorem scaled_exact (x y : Rat) :
    ((scaled x y : Int) : Rat) = x * (x.den * (y.den : Rat)) := by
  have eq := x.num_divInt_den
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at eq
  rw [scaled, Rat.intCast_mul, Rat.intCast_natCast, ← Rat.mul_assoc,
      show x * (x.den : Rat) = x.num by
        calc
          _ = (x.num / (x.den : Rat)) * x.den := congrArg (· * (x.den : Rat)) eq.symm
          _ = _ := Rat.div_mul_cancel (by simp [x.den_nz])]

/-- Close the projection at the same mark for arbitrary rational collateral,
including one-lot positions and fractional maintenance. -/
theorem at_mark (p : Liquidation.Position) (mark leverage : Nat) (failed : Bool) :
    let q := p.sizeE5.natAbs
    let e := Liquidation.equity p mark
    let m := ((margin cut (Margin.notional q mark) leverage).2.2 : Rat) / Margin.maintenanceDenominator
    liquidation p.sizeE5 (scaled e m) (scaled m e) (if failed then 1 else 0) =
      (Liquidation.atMark Margin.maintenance p mark,
       Liquidation.backstopEligible p mark (Margin.maintenance q mark) failed) := by
  dsimp only
  rw [(margin_amounts p.sizeE5.natAbs mark leverage).2]
  let e := Liquidation.equity p mark
  let m := Margin.maintenance p.sizeE5.natAbs mark
  exact liquidation_model p mark m _ (Rat.mul_pos (Rat.natCast_pos.mpr e.den_pos)
      (Rat.natCast_pos.mpr m.den_pos)) _ _ (scaled_exact e m)
      (by rw [scaled_exact, Rat.mul_comm (m.den : Rat)]) failed

end Hyperliquid.Rules
