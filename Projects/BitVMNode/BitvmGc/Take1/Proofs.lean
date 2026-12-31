import Projects.BitVMNode.BitvmGc.Graph.Proofs
import Projects.BitVMNode.BitvmGc.Timelocks.Maturity
import Projects.BitVMNode.BitvmGc.Take1.Extraction

/-! Maturity of Take1 and the time left to a competing spend. Heights refer to
block confirmation. Only the input from connector A carries a relative lock. -/
open BitVM.Graph BitVM.Timelocks

namespace BitVM.Take1

/-- The delay BIP68 enforces for a height-based sequence. Time-based and
disabled sequences give no height bound. -/
def delay (txVersion sequence : Nat) : Nat :=
  if 2 ≤ txVersion ∧ sequence &&& 2147483648 = 0 ∧ sequence &&& 4194304 = 0
  then sequence &&& 65535 else 0

/-- Consensus enforcement for each input of a confirmed Take1. A zero delay
states that the parent confirms no later than Take1. -/
def Bip68 {w v : Nat} (c : TimelockConfig) (height : Tx w v → Nat) : Prop :=
  ∀ p ∈ (inputs (.take1 : Tx w v)).zip (nSequence c),
    height p.1.1 + delay version p.2 ≤ height .take1

def take1Height (n : Network) (c : TimelockConfig) (kickoff : Nat) : Nat :=
  kickoff + take1_timelock_blocks n c

/-- The five sequences pair with the five inputs. For an accepted configuration
the enforced delays are the Take1 accessor on input 1 and zero elsewhere. -/
theorem delays (w v : Nat) (n : Network) (c : TimelockConfig)
    (ok : validate_timelock_config n c) :
    (inputs (.take1 : Tx w v)).length = (nSequence c).length ∧
    (nSequence c).map (delay version) = [0, take1_timelock_blocks n c, 0, 0, 0] := by
  have bound := (Timelocks.sequences n c ok (take1_timelock_blocks n c) (by simp)).2
  unfold take1_timelock_blocks timelock_blocks at *
  have bit (i : Nat) (h : 16 ≤ i) : c.connector_a.val &&& 2 ^ i = 0 := by
    have small : c.connector_a.val < 2 ^ i :=
      Nat.lt_of_lt_of_le (by omega : _ < 2 ^ 16) (Nat.pow_le_pow_right (by decide) h)
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases e : i = j
    · subst e; simp [Nat.testBit_lt_two_pow small]
    · simp [e]
  have low : c.connector_a.val &&& 65535 = c.connector_a.val :=
    Nat.and_two_pow_sub_one_of_lt_two_pow (n := 16) (by omega)
  refine ⟨rfl, ?_⟩
  simp [nSequence, delay, version, bit 31 (by decide), bit 22 (by decide), low]

/-- On accepted configurations relative-lock enforcement amounts to the
connector A delay after Kickoff and the order of Take1 after the peg-in. -/
theorem bip68_iff {w v : Nat} (n : Network) (c : TimelockConfig)
    (ok : validate_timelock_config n c) (height : Tx w v → Nat) :
    Bip68 c height ↔ height .pegin ≤ height .take1 ∧
      take1Height n c (height .kickoff) ≤ height .take1 := by
  have h := (delays w v n c ok).2
  simp only [nSequence, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨free, lock, _⟩ := h
  simp only [Bip68, take1_inputs, nSequence, List.zip_cons_cons, List.zip_nil_left,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    free, lock, take1Height, Nat.add_zero]
  omega

/-- A spend strictly inside one action window after Kickoff precedes Take1. -/
theorem after_kickoff (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
    (kickoff spent : Nat) (timely : spent < kickoff + action n) :
    spent < take1Height n c kickoff := by
  have h := (accepted n c ok).take1
  unfold take1Height take1_timelock_blocks timelock_blocks
  omega

/-- The policy itself admits a delay of one action window. The bound of
`after_kickoff` cannot be relaxed to include the last block of the window. -/
theorem tight (n : Network) (kickoff : Nat) :
    ∃ c, validate_timelock_config n c ∧ take1Height n c kickoff = kickoff + action n := by
  let d := default_timelock_config n
  refine ⟨{ d with connector_a := ⟨action n, by cases n <;> decide +kernel⟩ }, ?_, rfl⟩
  have p := accepted n d (defaults n)
  have s := p.sequences
  refine (policy_iff n _).mpr
    ⟨?_, p.pegIn, Nat.le_refl _, p.proof, p.ack, p.commit, p.verifier, p.assertGap,
      p.confirmed, p.commitGap⟩
  simp only [csv, List.forall_mem_cons] at s ⊢
  refine ⟨s.1, ⟨?_, ?_⟩, s.2.2⟩ <;> cases n <;> decide +kernel

/-- The upstream Challenge model. The first look is at most `reaction - 1` blocks
after Kickoff, and a broadcast at tip `p` confirms by `p + 1 + inclusion`. The
last confirmation precedes Take1 whenever the budget has a safety block. -/
theorem after_response (n : Network) (c : TimelockConfig) (ok : validate_timelock_config n c)
    (safe : 0 < safety n) (kickoff spent : Nat)
    (respond : spent ≤ kickoff + reaction n + inclusion n) :
    spent < take1Height n c kickoff := by
  apply after_kickoff n c ok
  unfold action
  omega

theorem safety_iff (n : Network) : 0 < safety n ↔ n ≠ .Regtest := by
  cases n <;> simp <;> decide +kernel

/-- Every shipped default, including Regtest, exceeds the same response time. -/
theorem default_response (n : Network) :
    reaction n + inclusion n < take1_timelock_blocks n (default_timelock_config n) := by
  cases n <;> decide +kernel

/-- One block to observe the event followed by a full action window, including
safety, is a more conservative allowance. It needs two further blocks of delay. -/
theorem after_observation (n : Network) (c : TimelockConfig)
    (margin : action n + 2 ≤ take1_timelock_blocks n c) (kickoff observed spent : Nat)
    (observe : observed ≤ kickoff + 1) (respond : spent ≤ observed + action n) :
    spent < take1Height n c kickoff := by
  unfold take1Height
  omega

/-- The blocks each default leaves beyond the full action window. -/
theorem default_margin (n : Network) :
    take1_timelock_blocks n (default_timelock_config n) = action n +
      match n with | .Bitcoin => 126 | .Signet => 3 | .Regtest => 1 | .Testnet | .Testnet4 => 0 := by
  cases n <;> rfl

end BitVM.Take1
