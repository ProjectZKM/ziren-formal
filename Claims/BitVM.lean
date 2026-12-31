import Projects.BitVMNode.BitvmGc.Graph.Proofs
import Projects.BitVMNode.BitvmGc.Timelocks.Maturity

/-! The transaction graph and timing budget meet at the spend of connector D.
Heights and inclusion are external inputs. Each transaction role denotes one
instance in a single confirmed history. -/
open BitVM.Graph BitVM.Timelocks

namespace Formal

variable {w v : Nat} {α : Type} {id : Tx w v → α} {history : List (Tx w v)}

/-- Exact direct competitors in the projected graph, and exclusion on a chain. -/
theorem bitvm_competitors (valid : SingleSpend id history) (b : Tx w v) :
    (Conflict .take1 b ↔ Take1Rival b) ∧ (Conflict .take2 b ↔ Take2Rival b) ∧
    (.take1 ∈ history → Take1Rival b → b ∉ history) ∧
    (.take2 ∈ history → Take2Rival b → b ∉ history) :=
  ⟨take1_conflicts b, take2_conflicts b, fun h => take1_excludes valid h b,
    fun h => take2_excludes valid h b⟩

/-- The eight extracted accessors return positive block-based sequence values. -/
theorem bitvm_delays (n : Network) (c : TimelockConfig)
    (ok : validate_timelock_config n c) :
    Policy n c ∧
    ∀ d ∈ [connector_z_timelock_blocks n c, take1_timelock_blocks n c,
      disprove_timelock_blocks n c, take2_timelock_blocks n c,
      watchtower_challenge_timelock_blocks n c, operator_ack_timelock_blocks n c,
      operator_commit_timelock_blocks n c, connector_f_timelock_blocks n c],
    1 ≤ d ∧ d ≤ 65535 :=
  ⟨accepted n c ok, sequences n c ok⟩

/-- A timely confirmed spend of D precludes Take2. The response may be timed
from Assert or from a commit before its timeout. The spend is arbitrary. The
timing inequalities show that it cannot itself be Take2. -/
theorem bitvm_take2 (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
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
    .take2 ∉ history := by
  have early : height spend <
      take2Height n c (height .operator_assert) (height .watchtower_challenge_init) := by
    rcases response with ⟨respond, arrive⟩ | ⟨commit, before, respond, arrive⟩
    · exact after_assert n c ok _ _ _ verified _ (Nat.le_refl _) respond arrive
    · exact after_commit n c ok _ _ commit verified _ before respond arrive
  intro taken
  have ne : Tx.take2 ≠ spend := fun h =>
    (Nat.ne_of_lt (Nat.lt_of_lt_of_le early (csv taken))) (congrArg height h.symm)
  have shared : Conflict .take2 spend :=
    ⟨ne, (.operator_assert, v), by simp [take2_inputs], usesD⟩
  exact exclusive valid shared taken confirmed

end Formal
