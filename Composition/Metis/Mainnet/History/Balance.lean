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
  simp only [explains, Credit.matchesBlock, Bool.and_eq_true, Nat.beq_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨_, xc⟩, xb⟩, ⟨⟨_, yc⟩, yb⟩⟩, opening⟩, between⟩, closing⟩ := ok
  rw [xc, xb, opening, Nat.add_comm y.custodyBefore, Nat.add_assoc] at between
  have start := Nat.add_left_cancel between
  rw [yc, yb, ← start, Nat.add_right_comm x.units, Nat.add_right_comm _ y.bookBefore] at closing
  have total := Nat.add_right_cancel closing
  refine ⟨by rw [← total, Nat.add_comm], ?_⟩
  rw [← total, Nat.add_right_comm] at same
  rw [Nat.add_right_cancel same, Nat.add_comm]

/-- The earlier inbound transfer to the payer belongs in the opening funds.
The observed recipient credit and both reported principal deltas agree. -/
theorem forward (d : Lock) (m : Relay) (ok : linkBalances d m = true) :
    d.tx.balanceBefore + d.earlier.data.value + m.tx.balanceBefore =
      d.tx.balanceAfter + m.tx.balanceAfter ∧
    d.tx.totalAfter + m.tx.totalBefore = d.tx.totalBefore + m.tx.totalAfter ∧
    d.recordedAfter + m.tx.totalBefore = d.recordedBefore + m.tx.totalAfter := by
  have delta := same_delta d m ok
  simp only [linkBalances, Bool.and_eq_true, Nat.beq_eq_true_eq] at ok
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
  simp only [unmatched, Bool.and_eq_true, Nat.beq_eq_true_eq, beq_iff_eq (α := List Log)] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨burn, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, noPay⟩, noRefund⟩, same⟩, start⟩, last⟩ := ok
  obtain ⟨debit, supply⟩ := burn_delta w burn
  exact ⟨supply, by rw [debit, same, last, start, Nat.add_right_comm], noPay, noRefund⟩

structure Release where
  tx : Tx
  bookBefore : Nat
  bookAfter : Nat

/-- Reconstruct the complete relay header and dynamic message. The second
dynamic argument is an opaque proof outside this accounting check. -/
def releaseMessage (w : Tx) (p : Release) : Bool :=
  let nonce := p.tx.input.word (4 + 4 * 32)
  let recipient := w.input.word 36
  let units := burned w
  let message := dynamic (call 0xeac93b56 [1088, l1, l2, 192, nonce, 512]) (withdrawalPayload w)
  let observed := p.tx.input.value / 256 ^ (p.tx.input.size - message.size)
  withdrawalAtNonce w nonce && units > 0 &&
  p.tx.chain == 1 && p.tx.target == originBridge && p.tx.status == 1 &&
  p.tx.token == tether && p.tx.owner == recipient &&
  p.tx.input.size > message.size && observed == message.value &&
  p.tx.logs == [
    transfer tether l1 recipient units,
    ⟨l1, [0xc333b5c3e71358b85edbb94334230ac00644c26af29851f9034a7105eb84b077], words [1088]⟩,
    ⟨l1, [0x3ceee06c1e37648fcbb6ed52e17b3e1f275a1f8c7b22a84b2b84732431e046b3,
      tether, usdt, w.sender], words [recipient, units, 96, 0]⟩,
    ⟨originBridge, [0x4641df4a962071e12719d8c8c8e5ac7fc4d97b927346a3d7a335b1f7517e133c,
      0x89f50a22b23f0a4e712372a6155cddd4f5aec89d3193248ea8563d6a82e535e7], ⟨0, 0⟩⟩]

def paid (w : Tx) (p : Release) : Bool :=
  releaseMessage w p &&
  p.tx.balanceAfter == p.tx.balanceBefore + burned w &&
  p.tx.totalBefore == p.tx.totalAfter + burned w &&
  p.bookBefore == p.bookAfter + burned w &&
  p.bookBefore == w.totalBefore && p.bookAfter == w.totalAfter

/-- The beneficiary credit equals the sender debit, supply reduction,
escrow reduction and decrease in recorded deposits. -/
theorem reverse_paid (w : Tx) (p : Release) (ok : paid w p = true) :
    w.balanceBefore + p.tx.balanceBefore = w.balanceAfter + p.tx.balanceAfter ∧
    w.totalBefore + p.tx.balanceBefore = w.totalAfter + p.tx.balanceAfter ∧
    p.tx.totalBefore + p.tx.balanceBefore = p.tx.totalAfter + p.tx.balanceAfter ∧
    p.bookBefore + p.tx.balanceBefore = p.bookAfter + p.tx.balanceAfter := by
  simp only [paid, Bool.and_eq_true, Nat.beq_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨message, credit⟩, escrow⟩, recorded⟩, _⟩, _⟩ := ok
  simp only [releaseMessage, Bool.and_eq_true] at message
  have burn := message.1.1.1.1.1.1.1.1.1
  simp only [withdrawalAtNonce, Bool.and_eq_true, Nat.beq_eq_true_eq] at burn
  obtain ⟨⟨_, debit⟩, supply⟩ := burn
  have move (a b : Nat) : a + burned w + b = a + (b + burned w) := by
    rw [Nat.add_right_comm, Nat.add_assoc]
  exact ⟨by rw [debit, credit, move], by rw [supply, credit, move],
    by rw [escrow, credit, move], by rw [recorded, credit, move]⟩

end Metis.Mainnet.History
