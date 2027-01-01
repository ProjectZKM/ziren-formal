import Composition.Metis.Mainnet.Legacy

/-! Reconciliation of token units in the historical standard bridge.
Block endpoints, receipt provenance and deployment checks are supplied by
the capture adapter. All amounts are integers in the corresponding asset. -/
namespace Metis.Mainnet.History
open Metis.Mainnet.Legacy

structure Credit where
  sender : Nat
  movement : Log
  custodyBefore : Nat
  custodyAfter : Nat
  bookBefore : Nat
  bookAfter : Nat

def Credit.units (c : Credit) := c.movement.data.value

/-- One incoming LINK transfer to escrow, with no new deposit booked. -/
def Credit.matchesBlock (c : Credit) : Bool :=
  c.sender != 0 && c.sender != l1 && c.units > 0 &&
  c.movement == transfer link c.sender l1 c.units &&
  c.custodyAfter == c.custodyBefore + c.units && c.bookAfter == c.bookBefore

/-- Compare differences by addition so an undercollateralized snapshot cannot
become a zero excess through truncated subtraction. -/
def explains (x y : Credit) (d : Lock) : Bool :=
  x.matchesBlock && y.matchesBlock &&
  x.custodyBefore == x.bookBefore &&
  x.custodyAfter + y.bookBefore == y.custodyBefore + x.bookAfter &&
  y.custodyAfter + d.recordedBefore == d.tx.totalBefore + y.bookAfter

/-- The two observed changes account for the entire difference at both
ends of the sampled lock. Intermediate history is not constrained. -/
theorem excess (x y : Credit) (d : Lock) (m : Relay)
    (ok : explains x y d = true) (paired : linkBalances d m = true) :
    d.tx.totalBefore = d.recordedBefore + (x.units + y.units) ∧
    d.tx.totalAfter = d.recordedAfter + (x.units + y.units) := by
  have same := (same_delta d m paired).2
  simp only [explains, Credit.matchesBlock, Bool.and_eq_true, beq_iff_eq] at ok
  repeat' constructor <;> omega

/-- The earlier inbound transfer to the payer belongs in the opening funds.
The observed recipient credit and both reported principal deltas agree. -/
theorem forward (d : Lock) (m : Relay) (ok : linkBalances d m = true) :
    d.tx.balanceBefore + d.earlier.data.value + m.tx.balanceBefore =
      d.tx.balanceAfter + m.tx.balanceAfter ∧
    d.tx.totalAfter + m.tx.totalBefore = d.tx.totalBefore + m.tx.totalAfter ∧
    d.recordedAfter + m.tx.totalBefore = d.recordedBefore + m.tx.totalAfter := by
  have delta := same_delta d m ok
  simp only [linkBalances, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, payer⟩, _⟩, _⟩, before⟩, after⟩, _⟩, recipient⟩ := ok
  refine ⟨?_, delta.1, ?_⟩
  · rw [payer, recipient, Nat.add_assoc, Nat.add_comm (amount d)]
  · rw [before, after, Nat.add_comm]

structure Search where
  chain : Nat
  token : Nat
  recipient : Nat
  startBalance : Nat
  endBalance : Nat
  inbound : List Log

/-- A negative observation is limited to the supplied ranges. It is neither
a terminal finding nor proof that the beneficiary cannot be paid later. -/
def unmatched (w : Tx) (eth metis : Search) : Bool :=
  withdrawal w && burned w > 0 &&
  eth.chain == 1 && eth.token == tether && eth.recipient == w.input.word 36 &&
  metis.chain == 1088 && metis.token == usdt && metis.recipient == w.sender &&
  eth.inbound == [] && metis.inbound == [] &&
  eth.startBalance == eth.endBalance && metis.startBalance == w.balanceAfter &&
  metis.endBalance == metis.startBalance

/-- The sender's observed debit and the net reduction of supply agree with
the unresolved amount. No Ethereum receipt or refund is inferred. -/
theorem reverse_open (w : Tx) (eth metis : Search) (ok : unmatched w eth metis = true) :
    w.totalBefore = w.totalAfter + burned w ∧
    w.balanceBefore + eth.startBalance = metis.endBalance + eth.endBalance + burned w ∧
    eth.inbound = [] ∧ metis.inbound = [] := by
  simp only [unmatched, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨burn, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, noPay⟩, noRefund⟩, same⟩, start⟩, last⟩ := ok
  obtain ⟨debit, supply⟩ := burn_delta w burn
  exact ⟨supply, by omega, noPay, noRefund⟩

end Metis.Mainnet.History
