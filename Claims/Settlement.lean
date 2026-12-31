import Claims.BitVM
import Composition.BitVM.Proofs

/-! Conditional composition of BitVM's confirmed transaction history with
the successful Take2 settlement path in the Gateway. -/
open BitVM.Graph BitVM.Timelocks Composition.BitVM

namespace Formal

variable {w v : Nat} {α : Type} {id : Tx w v → α} {history : List (Tx w v)}
variable {digest : List UInt8 → α} {call : Invocation α} {out : Writes}

/-- The same graph selects the peg-in, all four parent outpoints and the
identifier passed to SPV. This claim does not assume Bitcoin inclusion. -/
theorem settlement_boundary (posted : Posted id call) (ok : Success digest call out) :
    call.processing ∧ call.withdrawPeg = id .pegin ∧ id .pegin ≠ call.zero ∧
    digest call.raw.consensus = id .take2 ∧ call.verified (id .take2) ∧
    out = ⟨true, true⟩ ∧
    spent id .take2 =
      [(call.posted .peginTxid, 0), (call.posted .proverAssertTxid, v),
       (call.posted .watchtowerChallengeInitTxid, w * 2 + 1), (call.posted .kickoffTxid, 3)] := by
  obtain ⟨_, processing, nonzero, matching, same, checked, _, writes⟩ :=
    (success_iff digest call out).mp ok
  have peg : call.posted .peginTxid = id .pegin := posted .peginTxid
  have tx : digest call.raw.consensus = id .take2 := same.trans (posted .take2Txid)
  exact ⟨processing, matching.symm.trans peg, peg ▸ nonzero, tx, tx ▸ checked,
    writes, outpoints posted⟩

private theorem included_take2 (chain : Chain id call history)
    (posted : Posted id call) (ok : Success digest call out) : .take2 ∈ history := by
  obtain ⟨_, _, _, _, checked, _⟩ := settlement_boundary posted ok
  exact chain.represented _ (chain.finality _ (chain.depth _ (chain.spv _ checked)))

/-- With SPV soundness, confirmation, finality, graph identity and single
spending, settlement excludes each direct rival in the confirmed history. -/
theorem settlement_excludes (chain : Chain id call history) (valid : SingleSpend id history)
    (posted : Posted id call) (ok : Success digest call out) :
    .take2 ∈ history ∧ ∀ rival, Take2Rival rival → rival ∉ history := by
  have taken := included_take2 chain posted ok
  exact ⟨taken, fun b => (bitvm_competitors valid b).2.2.2 taken⟩

/-- A confirmed, timely connector-D response precludes a successful Take2
settlement under the same chain assumptions and the extracted timing policy. -/
theorem settlement_timing (chain : Chain id call history) (posted : Posted id call)
    (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
    (valid : SingleSpend id history) (height : Tx w v → Nat)
    (csv : .take2 ∈ history →
      take2Height n c (height .operator_assert) (height .watchtower_challenge_init) ≤ height .take2)
    (spend : Tx w v) (confirmed : spend ∈ history)
    (usesD : (.operator_assert, v) ∈ inputs spend)
    (verified : Nat)
    (response :
      (verified ≤ height .operator_assert + 1 + action n ∧
        height spend ≤ verified + disprove_timelock_blocks n c + action n) ∨
      (∃ committed, committed < height .watchtower_challenge_init + operator_commit_timelock_blocks n c ∧
        verified ≤ committed + reaction n + inclusion n ∧
        height spend ≤ verified + disprove_timelock_blocks n c + inclusion n + safety n)) :
    ¬ Success digest call out :=
  fun receipt => bitvm_take2 n c ok valid height csv spend confirmed usesD verified response
    (included_take2 chain posted receipt)

end Formal
