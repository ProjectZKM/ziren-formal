import Projects.BitVMNode.BitvmGc.Timelocks.Generated

/-! The timing policy uses unbounded block counts. It describes a static budget.
Any guarantee about actual confirmation heights needs explicit response assumptions. -/

namespace BitVM.Timelocks

def reaction (n : Network) := (protocol_timing_budget n).reaction_blocks.val
def inclusion (n : Network) := (protocol_timing_budget n).inclusion_blocks.val
def safety (n : Network) := (protocol_timing_budget n).safety_blocks.val
def evidence (n : Network) := (protocol_timing_budget n).evidence_confirmations.val
def preparation (n : Network) := (protocol_timing_budget n).watchtower_proof_blocks.val

def action (n : Network) := reaction n + inclusion n + safety n
def settlement (n : Network) := evidence n + inclusion n + safety n

/-- A zero confirmation budget reserves no additional time. -/
def reserves (start stop duration : Nat) : Prop :=
  0 < duration → start + duration ≤ stop

/-- All eight transaction delays use positive, height-based BIP68 sequences. -/
def csv (n : Network) (c : TimelockConfig) : Prop :=
  ∀ d ∈ [connector_z_timelock_blocks n c, take1_timelock_blocks n c,
      disprove_timelock_blocks n c, take2_timelock_blocks n c,
      watchtower_challenge_timelock_blocks n c, operator_ack_timelock_blocks n c,
      operator_commit_timelock_blocks n c, connector_f_timelock_blocks n c],
    reaction n ≤ d ∧ d < 2^16

/-- Deadlines relative to their respective funding outputs. -/
structure Policy (n : Network) (c : TimelockConfig) : Prop where
  sequences : csv n c
  pegIn : c.connector_z = (default_timelock_config n).connector_z
  take1 : action n ≤ c.connector_a.val
  proof : preparation n + action n ≤ c.watchtower_challenge.val
  ack : c.watchtower_challenge.val + action n ≤ c.operator_ack.val
  commit : reserves (max c.watchtower_challenge.val c.operator_ack.val)
    c.operator_commit.val (settlement n)
  verifier : action n ≤ c.prover_connector.val
  assertGap : c.prover_connector.val + 2 * action n + 2 ≤ c.connector_d.val
  confirmed : reserves c.operator_commit.val c.connector_f.val (settlement n)
  commitGap : c.operator_commit.val + c.prover_connector.val + action n + inclusion n ≤
    c.connector_f.val

theorem height_mask (v : Fin 4294967296) (name : String) :
    ensure_bip68_height_based_sequence name v.val ↔ v.val < 2 ^ 16 := by
  simp only [ensure_bip68_height_based_sequence, ne_eq, Decidable.not_not, and_true]
  change v.val &&& 4294901760 = 0 ↔ v.val < 2^16
  constructor
  · intro h
    have all : v.val &&& (65535 ||| 4294901760) = v.val :=
      Nat.and_two_pow_sub_one_of_lt_two_pow (n := 32) v.isLt
    rw [Nat.and_or_distrib_left, h, Nat.or_zero] at all
    exact all ▸ Nat.and_lt_two_pow v.val (n := 16) (show 65535 < 2^16 by decide)
  · intro h
    have lo : v.val &&& 65535 = v.val := Nat.and_two_pow_sub_one_of_lt_two_pow (n := 16) h
    rw [← lo, Nat.and_assoc]
    exact Nat.and_zero v.val

theorem windows (n : Network) :
    0 < reaction n ∧ 0 < action n ∧ action n + inclusion n ≤ 24 ∧
    action_window (protocol_timing_budget n) = action n ∧
    disprove_window (protocol_timing_budget n) = action n + inclusion n ∧
    assert_disprove_window (protocol_timing_budget n) = 2 * action n + 2 ∧
    watchtower_proof_window (protocol_timing_budget n) = preparation n + action n ∧
    confirmed_action_window (protocol_timing_budget n) = settlement n := by
  cases n <;> decide +kernel

theorem defaults (n : Network) :
    validate_timelock_config n (default_timelock_config n) := by
  simp only [validate_timelock_config, height_mask, ensure_gap_at_least, ensure_at_least,
    and_true, true_and, Nat.not_lt, ne_eq, Decidable.not_not]
  cases n <;> decide +kernel

theorem accepted (n : Network) (c : TimelockConfig)
    (h : validate_timelock_config n c) : Policy n c := by
  obtain ⟨_,pos,bound,act,dis,late,proof,conf⟩ := windows n
  simp only [validate_timelock_config, height_mask, ensure_gap_at_least, ensure_at_least,
    and_true, true_and, Nat.not_lt, ne_eq, Decidable.not_not, act, dis, late, proof, conf] at h
  rcases h with ⟨⟨z,rz⟩,⟨a,ra⟩,⟨p,rp⟩,⟨d,rd⟩,⟨w,rw⟩,⟨k,rk⟩,⟨t,rt⟩,⟨f,rf⟩,
    fixed,take1,prep,ack,commit,verifier,assertGap,confirmed,commitGap⟩
  constructor
  · simp only [csv, connector_z_timelock_blocks, take1_timelock_blocks,
      disprove_timelock_blocks, take2_timelock_blocks, watchtower_challenge_timelock_blocks,
      operator_ack_timelock_blocks, operator_commit_timelock_blocks, connector_f_timelock_blocks,
      timelock_blocks, reaction, List.mem_cons, List.not_mem_nil, or_false]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by assumption, by assumption⟩
  · exact Fin.ext fixed
  · exact take1
  · exact prep
  · omega
  · intro hp
    omega
  · exact verifier
  · omega
  · intro hp
    omega
  · omega


/-- The independent bounds are sufficient as well as necessary. -/
theorem policy_iff (n : Network) (c : TimelockConfig) :
    validate_timelock_config n c ↔ Policy n c := by
  refine ⟨accepted n c, ?_⟩
  rintro ⟨seq,fixed,take1,prep,ack,commit,verifier,assertGap,confirmed,commitGap⟩
  obtain ⟨_,_,_,act,dis,late,proof,conf⟩ := windows n
  simp only [csv, connector_z_timelock_blocks, take1_timelock_blocks,
      disprove_timelock_blocks, take2_timelock_blocks, watchtower_challenge_timelock_blocks,
      operator_ack_timelock_blocks, operator_commit_timelock_blocks, connector_f_timelock_blocks,
      timelock_blocks, reaction, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] at seq
  simp only [validate_timelock_config, height_mask, ensure_gap_at_least, ensure_at_least,
    and_true, true_and, Nat.not_lt, ne_eq, Decidable.not_not, act, dis, late, proof, conf]
  rcases seq with ⟨⟨rz,z⟩,⟨ra,a⟩,⟨rp,p⟩,⟨rd,d⟩,⟨rw,w⟩,⟨rk,k⟩,⟨rt,t⟩,⟨rf,f⟩⟩
  refine ⟨⟨z,rz⟩,⟨a,ra⟩,⟨p,rp⟩,⟨d,rd⟩,⟨w,rw⟩,⟨k,rk⟩,⟨t,rt⟩,⟨f,rf⟩,
    congrArg Fin.val fixed,take1,prep,?_,?_,verifier,?_,?_,?_⟩
  all_goals unfold reserves at commit confirmed
  all_goals omega

end BitVM.Timelocks
