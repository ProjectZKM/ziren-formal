/-! Evidence for the deployed native Bitcoin bridge. No Gateway calls are assumed. -/
namespace Goat.Native

def sat : Nat := 10^10

def principal (gross rate cap : Nat) : Nat :=
  let uncapped := gross * rate / 10000
  let tax := if cap == 0 then uncapped else min cap uncapped
  (gross - tax) / sat * sat

structure Receipt where
  gross : Nat
  rate : Nat
  cap : Nat
  net : Nat
  tax : Nat
  feeSats : Nat
  paid : Nat
  outputSats : Nat
  custodyIn : Nat
  custodyOut : Nat
  treasury : Nat

/-- This sample assigns the entire miner fee to one withdrawal.
The Bitcoin output is observed independently of the EVM settlement. -/
def matchesReceipt (r : Receipt) : Bool :=
  r.net == principal r.gross r.rate r.cap &&
  r.gross == r.net + r.tax &&
  r.paid == r.outputSats * sat &&
  r.net == r.paid + r.feeSats * sat &&
  r.custodyIn == r.gross && r.custodyOut == r.gross && r.treasury == r.tax

theorem reconcile (r : Receipt) (h : matchesReceipt r = true) :
    r.custodyIn = r.custodyOut ∧
    r.gross = (r.outputSats + r.feeSats) * sat + r.treasury := by
  simp only [matchesReceipt, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, split⟩, output⟩, fee⟩, held⟩, released⟩, tax⟩ := h
  exact ⟨held.trans released.symm, by rw [Nat.add_mul, tax, ← output, ← fee, ← split]⟩

end Goat.Native
