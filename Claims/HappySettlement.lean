import Claims.Settlement
import Claims.Take1
import Composition.BitVM.Happy.Proofs

/-! Conditional composition of Take1 with the Gateway's happy path. The chain
and correspondence premises are those of the Take2 settlement claims. -/
open BitVM.Graph BitVM.Timelocks BitVM.Take1 Composition.BitVM

namespace Formal

variable {w v : Nat} {α : Type} {id : Tx w v → α} {history : List (Tx w v)}
variable {digest : List UInt8 → α} {call : Invocation α} {out : Writes}

/-- The same graph selects the peg-in, all five parent outpoints and the
identifier passed to SPV. This claim does not assume Bitcoin inclusion. -/
theorem happy_boundary (posted : Posted id call) (ok : Happy.Success digest call out) :
    call.processing ∧ call.withdrawPeg = id .pegin ∧ id .pegin ≠ call.zero ∧
    digest call.raw.consensus = id .take1 ∧ call.verified (id .take1) ∧
    out = ⟨true, true⟩ ∧
    spent id .take1 =
      [(call.posted .peginTxid, 0), (call.posted .kickoffTxid, 0), (call.posted .kickoffTxid, 1),
       (call.posted .kickoffTxid, 2), (call.posted .kickoffTxid, 3)] := by
  obtain ⟨_, processing, nonzero, matching, same, checked, _, writes⟩ :=
    (Happy.success_iff digest call out).mp ok
  have peg : call.posted .peginTxid = id .pegin := posted .peginTxid
  have tx : digest call.raw.consensus = id .take1 := same.trans (posted .take1Txid)
  exact ⟨processing, matching.symm.trans peg, peg ▸ nonzero, tx, tx ▸ checked,
    writes, Happy.outpoints posted⟩

private theorem included_take1 (chain : Chain id call history)
    (posted : Posted id call) (ok : Happy.Success digest call out) : .take1 ∈ history := by
  obtain ⟨_, _, _, _, checked, _⟩ := happy_boundary posted ok
  exact chain.represented _ (chain.finality _ (chain.depth _ (chain.spv _ checked)))

/-- With SPV soundness, confirmation, finality, graph identity and single
spending, happy settlement excludes each direct rival of Take1. -/
theorem happy_excludes (chain : Chain id call history) (valid : SingleSpend id history)
    (posted : Posted id call) (ok : Happy.Success digest call out) :
    .take1 ∈ history ∧ ∀ rival, Take1Rival rival → rival ∉ history := by
  have taken := included_take1 chain posted ok
  exact ⟨taken, fun b => (bitvm_competitors valid b).2.2.1 taken⟩

/-- A confirmed competing spend inside the connector A delay precludes a
successful happy settlement under the same chain assumptions. -/
theorem happy_timing (chain : Chain id call history) (posted : Posted id call)
    (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
    (valid : SingleSpend id history) (height : Tx w v → Nat)
    (csv : .take1 ∈ history → Bip68 c height)
    (spend : Tx w v) (confirmed : spend ∈ history)
    (competes : ∃ p ∈ inputs (.take1 : Tx w v), p ∈ inputs spend)
    (response :
      height spend < height .kickoff + take1_timelock_blocks n c ∨
      height spend < height .kickoff + action n ∨
      (action n + 2 ≤ take1_timelock_blocks n c ∧
        ∃ observed, observed ≤ height .kickoff + 1 ∧ height spend ≤ observed + action n)) :
    ¬ Happy.Success digest call out :=
  fun receipt => bitvm_take1 n c ok valid height csv spend confirmed competes response
    (included_take1 chain posted receipt)

/-- One graph cannot settle on both paths. The two calls may supply different
transactions and proofs and may run in different contract states. -/
theorem settlement_exclusive {unhappy : Invocation α} {out' : Writes}
    (chain : Chain id call history) (chain' : Chain id unhappy history)
    (valid : SingleSpend id history) (posted : Posted id call) (posted' : Posted id unhappy) :
    ¬ (Happy.Success digest call out ∧ Success digest unhappy out') :=
  fun ⟨happy, settled⟩ =>
    (happy_excludes chain valid posted happy).2 .take2 trivial
      (settlement_excludes chain' valid posted' settled).1

section Witness

/-- One posted graph with distinct peg-in, Take1 and other identifiers. -/
private def sample (t : Tx 1 1) : Nat :=
  match t with | .pegin => 1 | .take1 => 2 | .take2 => 3 | .kickoff => 4 | _ => 5

private def receipt (checked : Nat → Prop) : Invocation Nat where
  posted key := sample (role key)
  withdrawPeg := 1
  zero := 0
  raw := ⟨Vector.replicate 4 0, [], []⟩
  authorized := True
  processing := True
  verified := checked
  rewardPaid := True

private def chainOf (checked : Nat → Prop) (history : List (Tx 1 1))
    (h : ∀ t, checked (sample t) → t ∈ history) :
    Chain sample (receipt checked) history where
  included := checked
  confirmed := checked
  finalized := checked
  spv _ h := h
  depth _ h := h
  finality _ h := h
  represented := h

/-- The premises of `happy_excludes` hold for a call with a confirmed Take1. -/
example : ∃ history : List (Tx 1 1), Nonempty (Chain sample (receipt (· = 2)) history) ∧
    SingleSpend sample history ∧ Posted sample (receipt (· = 2)) ∧
    Happy.Success (fun _ => 2) (receipt (· = 2)) ⟨true, true⟩ := by
  refine ⟨[.pegin, .cur_prekickoff, .kickoff, .take1], ⟨chainOf _ _ ?_⟩, ?_, fun _ => rfl, ?_⟩
  · intro t h; cases t <;> simp_all [sample]
  · simp [SingleSpend, spent, inputs, sample]
  · rw [Happy.success_iff]; simp [receipt, sample, role]

/-- The premises of `happy_timing` hold for a history with a timely Challenge. -/
example : ∃ (history : List (Tx 1 1)) (height : Tx 1 1 → Nat),
    Nonempty (Chain sample (receipt fun _ => False) history) ∧ SingleSpend sample history ∧
    Posted sample (receipt fun _ => False) ∧ Bip68 (default_timelock_config .Bitcoin) height ∧
    .challenge ∈ history ∧ height .challenge < height .kickoff + action .Bitcoin := by
  let height : Tx 1 1 → Nat := fun | .take1 => 144 | .challenge => 1 | _ => 0
  exact ⟨[.pegin, .cur_prekickoff, .kickoff, .challenge], height,
    ⟨chainOf _ _ fun _ h => h.elim⟩, by simp [SingleSpend, spent, inputs, sample],
    fun _ => rfl, (bip68_iff .Bitcoin _ (defaults _) height).mpr ⟨Nat.zero_le _, Nat.le_refl _⟩,
    by simp, by decide +kernel⟩

end Witness

end Formal
