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
  simp only [matchesReceipt, Bool.and_eq_true, Nat.beq_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, split⟩, output⟩, fee⟩, held⟩, released⟩, tax⟩ := h
  exact ⟨held.trans released.symm, by rw [Nat.add_mul, tax, ← output, ← fee, ← split]⟩

/-- Additive accounting for a list of individually matched receipts.
The caller assigns fees once and supplies distinct withdrawal identities. -/
theorem total (rs : List Receipt) (ok : ∀ r ∈ rs, matchesReceipt r = true) :
    (rs.map Receipt.custodyIn).sum = (rs.map Receipt.custodyOut).sum ∧
    (rs.map Receipt.gross).sum =
      (rs.map fun r => (r.outputSats + r.feeSats) * sat + r.treasury).sum := by
  induction rs with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨custody, gross⟩ := reconcile r (ok r List.mem_cons_self)
    obtain ⟨a, b⟩ := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons, custody, gross, a, b, and_self]

end Goat.Native
