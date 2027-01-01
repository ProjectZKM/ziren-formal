import Composition.BitVM.Principal.Proofs
import Composition.BitVM.Settlement.Proofs

namespace Composition.BitVM.Principal

open Machine

/-- External deposit and release have no corresponding token log entry.
    The two mints of an issue are distinct events in the extracted program. -/
def project (t : Terms) (path : Field) (m : Move) : List (Machine.Event Nat Nat) :=
  match m.kind with
  | .deposit | .release => []
  | .issue => [.minted t.instanceId, .minted t.instanceId]
  | .lock => [.escrowed t.instanceId t.graph]
  | .refund => [.refunded t.instanceId t.graph]
  | .burn => [.burned t.instanceId t.graph]
  | .payReward => [.settled t.instanceId t.graph path]

variable {W : World Nat Nat} {s : State Nat Nat Nat} {t : Terms}

/-- Fixed-unit transport of the extracted machine's graph bounds. Each
    escrow of this graph must use its one authorized peg-in amount. -/
theorem gateway_volume (reach : Reachable W s) (g p : Nat) :
    s.log.countP (Bridge.burn g) * p + s.log.countP (Bridge.refund g) * p ≤
      s.log.countP (Bridge.escrow g) * p ∧ s.log.countP (Bridge.burn g) * p ≤ p := by
  have inv := Settlement.safe reach g
  simp only [Settlement.counts, Settlement.Counts.safe] at inv
  have both := of_decide_eq_true inv
  rw [← Nat.add_mul]
  exact ⟨Nat.mul_le_mul_right _ both.1, by simpa using Nat.mul_le_mul_right p both.2⟩

/-- Destination and value require an independent transaction-output decoder.
    Graph coverage and a finalized ledger view establish the unique spend.
    A reward in the projection alone cannot establish the output data. -/
theorem confirmed {ledger : List (Spend Nat)} {xs : List Move} {path : Field}
    {r : Move} {o : Output} (reach : Reachable W s)
    (view : View W.digest W.parse W.accepted ledger) (graphs : Graphs W s ledger)
    (aligned : s.log = xs.reverse.flatMap (project t path))
    (source : (s.pegin t.instanceId).txid = t.pegin)
    (target : (s.graph t.graph).field path = t.take)
    (logged : r ∈ xs) (kind : r.kind = .payReward) (bound : o.bound t = true) :
    o.destination = t.script ∧ t.principal ≤ o.value ∧
      ∃ tx ∈ ledger, tx.txid = o.txid ∧ (t.pegin, 0) ∈ tx.inputs ∧
        ∀ other ∈ ledger, (t.pegin, 0) ∈ other.inputs → other = tx := by
  have paid : Machine.Event.settled t.instanceId t.graph path ∈ s.log := by
    rw [aligned]
    exact List.mem_flatMap.mpr ⟨r, by simpa using logged, by simp [project, kind]⟩
  obtain ⟨tx, mem, id, uses, only⟩ := Bridge.consumes reach view graphs _ _ _ paid
  obtain ⟨named, _, _, to, _, amount⟩ := payout bound
  rw [source] at uses only
  exact ⟨to, amount, tx, mem, id.trans (target.trans named.symm), uses, only⟩

end Composition.BitVM.Principal
