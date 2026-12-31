import Projects.BitVMNode.BitvmGc.Timelocks.Policy

/-! Conditional maturity bounds for Take-2. All heights refer to block confirmation.
The two funding transactions may be confirmed in either order. -/

namespace BitVM.Timelocks

def take2Height (n : Network) (c : TimelockConfig) (asserted initialized : Nat) : Nat :=
  max (asserted + take2_timelock_blocks n c) (initialized + connector_f_timelock_blocks n c)

/-- The generated accessors preserve all eight fields in transaction order. -/
theorem delays (n : Network) (c : TimelockConfig) :
    [connector_z_timelock_blocks n c, take1_timelock_blocks n c,
      disprove_timelock_blocks n c, take2_timelock_blocks n c,
      watchtower_challenge_timelock_blocks n c, operator_ack_timelock_blocks n c,
      operator_commit_timelock_blocks n c, connector_f_timelock_blocks n c] =
    [c.connector_z.val, c.connector_a.val, c.prover_connector.val, c.connector_d.val,
      c.watchtower_challenge.val, c.operator_ack.val, c.operator_commit.val, c.connector_f.val] := by
  rfl

/-- The mask and positive reaction budget exclude zero and non-height sequences. -/
theorem sequences (n : Network) (c : TimelockConfig)
    (h : validate_timelock_config n c) :
    ∀ d ∈ [connector_z_timelock_blocks n c, take1_timelock_blocks n c,
      disprove_timelock_blocks n c, take2_timelock_blocks n c,
      watchtower_challenge_timelock_blocks n c, operator_ack_timelock_blocks n c,
      operator_commit_timelock_blocks n c, connector_f_timelock_blocks n c],
    1 ≤ d ∧ d ≤ 65535 := by
  intro d hd
  obtain ⟨lo,hi⟩ := (accepted n c h).sequences d hd
  have hr := (windows n).1
  omega

/-- The D clock suffices even if F is already mature at the time of Assert.
Allow a block to observe Assert and one whole action window for each response. -/
theorem after_assert (n : Network) (c : TimelockConfig) (h : validate_timelock_config n c)
    (asserted initialized observed verified disproved : Nat)
    (observe : observed ≤ asserted + 1)
    (respond : verified ≤ observed + action n)
    (includeX : disproved ≤ verified + disprove_timelock_blocks n c + action n) :
    disproved < take2Height n c asserted initialized := by
  have hd := (accepted n c h).assertGap
  apply Nat.lt_of_lt_of_le _ (Nat.le_max_left _ _)
  unfold take2_timelock_blocks timelock_blocks
  unfold disprove_timelock_blocks timelock_blocks at includeX
  omega

/-- The F clock suffices for a commit strictly before T6. The bound accounts for
one reaction, two inclusions, one safety allowance and the prover CSV. -/
theorem after_commit (n : Network) (c : TimelockConfig) (h : validate_timelock_config n c)
    (asserted initialized committed verified disproved : Nat)
    (timely : committed < initialized + operator_commit_timelock_blocks n c)
    (respond : verified ≤ committed + reaction n + inclusion n)
    (includeX : disproved ≤ verified + disprove_timelock_blocks n c + inclusion n + safety n) :
    disproved < take2Height n c asserted initialized := by
  have hf := (accepted n c h).commitGap
  apply Nat.lt_of_lt_of_le _ (Nat.le_max_right _ _)
  unfold connector_f_timelock_blocks timelock_blocks
  unfold operator_commit_timelock_blocks timelock_blocks at timely
  unfold disprove_timelock_blocks timelock_blocks at includeX
  unfold action at hf
  omega

/-- Under a positive settlement budget the later of the challenge and ACK
deadlines leaves enough time for evidence to settle by the commit deadline. -/
theorem confirmed_evidence (n : Network) (c : TimelockConfig)
    (h : validate_timelock_config n c) (positive : 0 < settlement n)
    (initialized broadcast mined confirmed : Nat)
    (timely : broadcast ≤ initialized + max (watchtower_challenge_timelock_blocks n c)
      (operator_ack_timelock_blocks n c))
    (included : mined ≤ broadcast + inclusion n)
    (depth : confirmed ≤ mined + evidence n) :
    confirmed + safety n ≤ initialized + operator_commit_timelock_blocks n c := by
  have hc := (accepted n c h).commit positive
  unfold settlement at hc
  unfold watchtower_challenge_timelock_blocks operator_ack_timelock_blocks timelock_blocks at timely
  unfold operator_commit_timelock_blocks timelock_blocks
  omega

/-- Both timeouts precede F when the ACK phase ends by T6. -/
theorem timeouts (n : Network) (c : TimelockConfig) (h : validate_timelock_config n c)
    (ordered : operator_ack_timelock_blocks n c ≤ operator_commit_timelock_blocks n c) :
    operator_ack_timelock_blocks n c < connector_f_timelock_blocks n c ∧
    operator_commit_timelock_blocks n c < connector_f_timelock_blocks n c := by
  have hf := (accepted n c h).commitGap
  have ha := (windows n).2.1
  unfold operator_ack_timelock_blocks operator_commit_timelock_blocks timelock_blocks at ordered
  unfold operator_ack_timelock_blocks operator_commit_timelock_blocks connector_f_timelock_blocks
    timelock_blocks
  omega

/-- A positive settlement allowance supplies the phase order without any further premise. -/
theorem ack_before_commit (n : Network) (c : TimelockConfig)
    (h : validate_timelock_config n c) (positive : 0 < settlement n) :
    operator_ack_timelock_blocks n c < operator_commit_timelock_blocks n c := by
  have hc := (accepted n c h).commit positive
  unfold operator_ack_timelock_blocks operator_commit_timelock_blocks timelock_blocks
  omega

theorem default_timeouts (n : Network) :
    let c := default_timelock_config n
    operator_ack_timelock_blocks n c < connector_f_timelock_blocks n c ∧
    operator_commit_timelock_blocks n c < connector_f_timelock_blocks n c := by
  apply timeouts n _ (defaults n)
  cases n <;> decide +kernel

end BitVM.Timelocks
