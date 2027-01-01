import Composition.Hyperliquid.Settlement.Grid

/-! One isolated BTC position, starting flat. Sizes are unsigned lots,
prices are tenth dollars per BTC. Their product is a micro-USDC amount.
The direction is fixed. The fill projection checks order and inventory. -/
namespace Hyperliquid.Gross
open Grid

abbrev Fill := Nat × Nat

def add (b : Basis) (f : Fill) : Basis :=
  ⟨b.lots + f.1, b.cost + f.1 * f.2⟩

def opening (fs : List Fill) := fs.foldl add (⟨0, 0⟩ : Basis)

theorem append_fill (fs : List Fill) (f : Fill) :
    opening (fs ++ [f]) = add (opening fs) f := by
  simp [opening, List.foldl_append]

def signed (long : Bool) (x : Int) := if long then x else -x

/-- Divide the first result by original.lots to obtain exact rational PnL.
No truncation of the monetary result takes place. The other three results
use a whole-dollar price, a carried tenth-dollar price and allocated cost. -/
def gross (long : Bool) (original b : Basis) (f : Fill) : Int × Int × Int × Int :=
  let n := f.1
  let v : Int := ↑(n * f.2)
  (signed long (v * original.lots - ↑(n * original.cost)),
   signed long (v - ↑(n * (original.cost / (original.lots * 10) * 10))),
   signed long (v - ↑(n * price b)),
   signed long (v - ↑(share b n)))

def closeAll (long : Bool) (original b : Basis) :
    List Fill → Option (List (Int × Int × Int × Int))
  | [] => if b = ⟨0, 0⟩ then some [] else none
  | f :: fs => do
    if f.1 = 0 ∨ f.1 > b.lots then none
    else return gross long original b f :: (← closeAll long original (after b f.1) fs)

def replay (long : Bool) (opens closes : List Fill) :=
  let b := opening opens
  if b.lots = 0 ∨ b.cost = 0 ∨ opens.any (fun f => f.1 == 0 || f.2 == 0) ∨
      closes.any (fun f => f.2 == 0) then none
  else closeAll long b b closes

/-- Exact agreement uses multiplication by a positive denominator. -/
theorem exact_long (b : Basis) (n px : Nat) (reported : Int) :
    (gross true b b (n, px)).1 = reported * b.lots ↔
    (↑(n * px) : Int) * b.lots = reported * b.lots + ↑(n * b.cost) := by
  simp only [gross, signed, ite_true]
  omega

theorem opposite (b s : Basis) (f : Fill) :
    (gross false b s f).1 = -(gross true b s f).1 ∧
    (gross false b s f).2.1 = -(gross true b s f).2.1 ∧
    (gross false b s f).2.2.1 = -(gross true b s f).2.2.1 ∧
    (gross false b s f).2.2.2 = -(gross true b s f).2.2.2 := by
  simp [gross, signed]

/-- For any successful sequence, allocated basis accounts for exactly the
original remaining cost. The realized amount is gross of funding and fees. -/
theorem carried_cost {long : Bool} {original b : Basis} {fs : List Fill} {out}
    (ok : closeAll long original b fs = some out) :
    (out.map (fun x => x.2.2.2)).sum =
    signed long ((fs.map (fun f => (f.1 : Int) * (f.2 : Int))).sum - b.cost) := by
  induction fs generalizing b out with
  | nil =>
    simp only [closeAll] at ok
    split at ok
    · rename_i h
      subst b
      simp at ok
      subst out
      simp [signed]
    · contradiction
  | cons f fs ih =>
    simp only [closeAll] at ok
    split at ok
    · contradiction
    · rename_i h
      have alloc := (allocated b f.1 (by omega)).1
      cases hc : closeAll long original (after b f.1) fs with
      | none => simp [hc] at ok
      | some xs =>
        simp [hc] at ok
        subst out
        simp only [List.map_cons, List.sum_cons, ih hc, gross]
        cases long <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] <;> omega

end Hyperliquid.Gross
