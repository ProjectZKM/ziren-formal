import Projects.BitVMNode.BitvmGc.Take1.Proofs

/-! The happy path races every other spend of a Kickoff output. Take1 waits for
the relative lock on connector A, the only lock among its five inputs. Heights
and inclusion are external inputs, as for Take2. -/
open BitVM.Graph BitVM.Timelocks BitVM.Take1

namespace Formal

variable {w v : Nat} {α : Type} {id : Tx w v → α} {history : List (Tx w v)}

/-- For accepted configurations BIP68 delays Take1 by exactly the extracted
connector A accessor after Kickoff, and the delay covers one action window. -/
theorem bitvm_take1_lock (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
    (height : Tx w v → Nat) :
    (Bip68 c height ↔ height .pegin ≤ height .take1 ∧
      height .kickoff + take1_timelock_blocks n c ≤ height .take1) ∧
    action n ≤ take1_timelock_blocks n c :=
  ⟨bip68_iff n c ok height, (accepted n c ok).take1⟩

/-- A confirmed spend of any Take1 input precludes Take1 if it confirms before
the connector A delay ends. The premise holds for every spend strictly inside
one action window, and for a spend one full action window after a one-block
observation if the delay has two blocks beyond that window. The spend is arbitrary. The
timing inequalities show that it cannot itself be Take1. -/
theorem bitvm_take1 (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
    (valid : SingleSpend id history) (height : Tx w v → Nat)
    (csv : .take1 ∈ history → Bip68 c height)
    (spend : Tx w v) (confirmed : spend ∈ history)
    (competes : ∃ p ∈ inputs (.take1 : Tx w v), p ∈ inputs spend)
    (response :
      height spend < height .kickoff + take1_timelock_blocks n c ∨
      height spend < height .kickoff + action n ∨
      (action n + 2 ≤ take1_timelock_blocks n c ∧
        ∃ observed, observed ≤ height .kickoff + 1 ∧ height spend ≤ observed + action n)) :
    .take1 ∉ history := by
  have early : height spend < take1Height n c (height .kickoff) := by
    rcases response with h | h | ⟨slack, observed, observe, respond⟩
    · exact h
    · exact after_kickoff n c ok _ _ h
    · exact after_observation n c slack _ observed _ observe respond
  intro taken
  have mature := ((bip68_iff n c ok height).mp (csv taken)).2
  have ne : Tx.take1 ≠ spend := fun h =>
    (Nat.ne_of_lt (Nat.lt_of_lt_of_le early mature)) (congrArg height h.symm)
  exact exclusive valid ⟨ne, competes⟩ taken confirmed

/-- The response model of the upstream `ChallengeBroadcast` specification. A
competing spend confirmed within the reaction and inclusion budget after Kickoff
precludes Take1 for every accepted configuration of a network with a safety
block, and for the shipped default of every network. -/
theorem bitvm_take1_response (n : Network) (c : TimelockConfig)
    (ok : validate_timelock_config n c) (room : 0 < safety n ∨ c = default_timelock_config n)
    (valid : SingleSpend id history) (height : Tx w v → Nat)
    (csv : .take1 ∈ history → Bip68 c height)
    (spend : Tx w v) (confirmed : spend ∈ history)
    (competes : ∃ p ∈ inputs (.take1 : Tx w v), p ∈ inputs spend)
    (response : height spend ≤ height .kickoff + reaction n + inclusion n) :
    .take1 ∉ history := by
  refine bitvm_take1 n c ok valid height csv spend confirmed competes (.inl ?_)
  rcases room with safe | rfl
  · exact after_response n c ok safe _ _ response
  · have := default_response n
    omega

/-- Regtest is the only network without a safety block. Its shipped default
exceeds the response budget. Its smallest accepted delay equals the budget, so a
single-spend history that respects BIP68 can confirm Take1 at the same height as
the last response. Timing alone does not decide that tie. -/
theorem bitvm_take1_regtest (w v : Nat) :
    (∀ n, 0 < safety n ↔ n ≠ .Regtest) ∧
    reaction .Regtest + inclusion .Regtest <
      take1_timelock_blocks .Regtest (default_timelock_config .Regtest) ∧
    ∃ c, validate_timelock_config .Regtest c ∧
      (∀ c', validate_timelock_config .Regtest c' →
        take1_timelock_blocks .Regtest c ≤ take1_timelock_blocks .Regtest c') ∧
      ∃ (history : List (Tx w v)) (height : Tx w v → Nat),
        SingleSpend (fun t => t) history ∧ .kickoff ∈ history ∧ .take1 ∈ history ∧
        Bip68 c height ∧
        height .take1 = height .kickoff + reaction .Regtest + inclusion .Regtest := by
  obtain ⟨c, ok, least⟩ := tight .Regtest 0
  have lock : take1_timelock_blocks .Regtest c = action .Regtest := by
    simpa [take1Height] using least
  refine ⟨safety_iff, default_response .Regtest, c, ok,
    fun c' ok' => lock ▸ (accepted .Regtest c' ok').take1, ?_⟩
  let height : Tx w v → Nat := fun
    | .take1 => 1 + reaction .Regtest + inclusion .Regtest | .kickoff => 1 | _ => 0
  refine ⟨[.pegin, .cur_prekickoff, .kickoff, .take1], height,
    by simp [SingleSpend, spent, inputs], by simp, by simp,
    (bip68_iff .Regtest c ok height).mpr ⟨Nat.zero_le _, ?_⟩, rfl⟩
  change 1 + take1_timelock_blocks .Regtest c ≤ 1 + reaction .Regtest + inclusion .Regtest
  rw [lock]
  decide +kernel

/-- Margin of the shipped defaults beyond the full action window, which already
includes the safety blocks. Bitcoin and Signet leave at least two more blocks,
the amount used by the third response premise of `bitvm_take1`. The Testnet
defaults equal the action window and Regtest adds one block. -/
theorem bitvm_take1_margin (n : Network) :
    (action n + 2 ≤ take1_timelock_blocks n (default_timelock_config n) ↔
      n = .Bitcoin ∨ n = .Signet) ∧
    take1_timelock_blocks n (default_timelock_config n) = action n +
      match n with | .Bitcoin => 126 | .Signet => 3 | .Regtest => 1 | .Testnet | .Testnet4 => 0 := by
  refine ⟨?_, default_margin n⟩
  rw [default_margin n]
  cases n <;> simp

/-- The premises of `bitvm_take1` and `bitvm_take1_response` are satisfiable. Here a Challenge confirms one
block after Kickoff on Bitcoin defaults. -/
example : ∃ (history : List (Tx w v)) (height : Tx w v → Nat),
    SingleSpend (fun t => t) history ∧ .challenge ∈ history ∧
    Bip68 (default_timelock_config .Bitcoin) height ∧
    (∃ p ∈ inputs (.take1 : Tx w v), p ∈ inputs (.challenge : Tx w v)) ∧
    height .challenge < height .kickoff + action .Bitcoin ∧ 0 < safety .Bitcoin ∧
    height .challenge ≤ height .kickoff + reaction .Bitcoin + inclusion .Bitcoin := by
  let height : Tx w v → Nat := fun | .take1 => 144 | .challenge => 1 | _ => 0
  refine ⟨[.pegin, .cur_prekickoff, .kickoff, .challenge], height,
    by simp [SingleSpend, spent, inputs], by simp,
    (bip68_iff .Bitcoin _ (defaults _) height).mpr ⟨Nat.zero_le _, Nat.le_refl _⟩,
    ⟨(.kickoff, 0), by simp [inputs]⟩, show 1 < 0 + action .Bitcoin by decide +kernel,
    by decide +kernel, show 1 ≤ 0 + reaction .Bitcoin + inclusion .Bitcoin by decide +kernel⟩

end Formal
