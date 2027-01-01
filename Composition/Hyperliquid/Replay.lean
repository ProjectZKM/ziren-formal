import Lib.Conformance
import Lib.Simulation
import Projects.Hyperliquid.Margin.Model
import Projects.Hyperliquid.Funding.Model
import Projects.Hyperliquid.Liquidation.Model

/-! One BTC fill or hourly sample per frame. Size uses lots (10⁻⁵ BTC),
price uses micro-USDT, signed basis and PnL retain the full 10⁻¹¹ product.
Funding credits do not feed into the fill basis. -/
namespace Hyperliquid.Replay
open Lib.Execution Lib.Conformance

structure Book where
  lots : Int := 0
  basis : Int := 0
  realized : Int := 0
  deriving DecidableEq, Repr

inductive Input
  | fill (tid : Nat) (delta : Int) (px : Nat)
  | hourly (time : Nat) (rate : Int) (quotes : List Nat)
  deriving DecidableEq, Repr

inductive Output
  | fill (before pnl : Int)
  | hourly (lots rate credit : Int)
  | unsupported
  deriving DecidableEq, Repr

/-- Exact opens, increases and full closes only. Reject partial closes and flips. -/
def next (s : Book) (d : Int) (px : Nat) : Option Book :=
  if d = 0 ∨ px = 0 then none
  else if s.lots + d = 0 then some ⟨0, 0, s.lots * px - s.basis⟩
  else if 0 ≤ s.lots * d then some ⟨s.lots + d, s.basis + d * px, 0⟩
  else none

def model : Model Book Input := ⟨fun s i => match i with
  | .fill _ d px => next s d px
  | .hourly .. => some s⟩

/-- Reports from validators are candidate prices. Only compare a conditional
payment when all sampled prices give the same rounded transfer. -/
def agreed (s : Book) (r : Int) (qs : List Nat) : Option Int := do
  let q ← qs.head?
  let c := Funding.payment .towardZero s.lots q r
  if qs.all (fun p => p > 0 && Funding.payment .towardZero s.lots p r == c)
    then some c else none

def view : View Book Input Input Output where
  calls i := [i]
  read i out := if !out.ok then .unsupported else
    match i with
    | .fill _ d _ => .fill (out.state.lots - d) out.state.realized
    | .hourly _ r qs => match agreed out.state r qs with
      | none => .unsupported
      | some c => .hourly out.state.lots r c

def covered (s : Book) : Input → Bool
  | .fill _ d px => (next s d px).isSome
  | .hourly _ r qs => (agreed s r qs).isSome

def check := checkFull model view covered {}

theorem supported (s : Book) (i : Input) (h : covered s i = true) :
    model.Supported (fun x c => covered x c = true) s (view.calls i) :=
  ⟨h, fun _ _ => trivial⟩

theorem lot_change {s t : Book} {d : Int} {px : Nat} (h : next s d px = some t) :
    t.lots = s.lots + d := by
  unfold next at h
  split at h
  · contradiction
  split at h
  · rename_i flat
    cases h
    exact flat.symm
  split at h
  · cases h
    rfl
  contradiction

structure Snapshot where
  lots : Int
  entryE6 : Nat
  rawE6 : Int
  valueE6 : Rat
  pnlE6 : Rat
  usedE6 : Rat
  triggerE9 : Int
  deriving DecidableEq, Repr

/-- A newly opened, low-tier isolated short. Assume allocation at entry,
initial margin truncated to micro units, the recorded fee charged once,
no intervening transfers and a constant selected leverage. The short's
threshold solves rawUsd = |q| * trigger * (1 + 1/80). -/
def predict (s : Book) (leverage feeE6 markE6 : Nat) : Option Snapshot := do
  if s.lots ≥ 0 ∨ s.basis ≥ 0 ∨ s.basis % s.lots ≠ 0 ∨ markE6 = 0 then none else
  let qty := s.lots.natAbs
  let entry := (s.basis / s.lots).toNat
  let margin ← Margin.initial qty entry leverage
  let cash := margin.floor - (feeE6 : Int)
  let raw := cash - s.basis / 100000
  let p : Liquidation.Position := ⟨s.lots, entry, cash⟩
  let trigger := (raw : Rat) * 100000 * 80 / (qty * 81 : Nat)
  if s.basis % 100000 ≠ 0 ∨ cash < 0 ∨ trigger * qty > Margin.threshold then none else
  return ⟨s.lots, entry, raw, (Margin.notional qty markE6 : Rat) / 100000,
    Liquidation.pnl p markE6, Liquidation.equity p markE6, (trigger * 1000).floor⟩

def atRisk (x : Snapshot) (markE6 : Nat) : Bool :=
  Liquidation.atMark Margin.maintenance ⟨x.lots, x.entryE6, x.usedE6 - x.pnlE6⟩ markE6

end Hyperliquid.Replay
