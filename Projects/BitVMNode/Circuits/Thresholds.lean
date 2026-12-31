import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Threshold logic the state-chain, commit-chain and operator programs rely on:
the tendermint-rs voting power tally behind `verify_sequencer_commit`
(`state-chain/src/cbft.rs`), the publisher multisignature loop
(`commit-chain/src/publisher.rs`), and the comparison of a watchtower claim
with the operator's chain (`bitcoin-light-client-circuit/src/lib.rs`).
Signature validity is a parameter. These are reviewed models. -/

set_option linter.deprecated false

namespace BitVM.Circuits.Thresholds

/-! ### Voting power -/

/-- `TrustThresholdFraction::is_enough_power` at two thirds: strictly more than
two thirds of the total. The products stay in `u64` because tendermint bounds
the total power by `i64::MAX / 8`. -/
def Enough (signed total : Nat) : Prop := total * 2 < signed * 3

instance (a b : Nat) : Decidable (Enough a b) := by unfold Enough; infer_instance

/-- `voting_power_in_impl`: walk the validator set in order. A validator with a
valid non-absent vote adds its power. A vote index seen before is an error.
The walk stops when the power is enough. The result is the counted validators. -/
def tally {V : Type} (power : V → Nat) (vote : V → Option Nat) (total : Nat) :
    List Nat → Nat → List V → Option (List V × Nat)
  | _, p, [] => some ([], p)
  | seen, p, v :: rest =>
    match vote v with
    | none => tally power vote total seen p rest
    | some idx =>
      if idx ∈ seen then none
      else if Enough (p + power v) total then some ([v], p + power v)
      else (tally power vote total (idx :: seen) (p + power v) rest).map
        fun r => (v :: r.1, r.2)

/-- `verify_commit`: the tally succeeds and its power is enough. -/
def Accepts {V : Type} (power : V → Nat) (vote : V → Option Nat) (vals : List V) : Prop :=
  ∃ counted p, tally power vote (vals.map power).sum [] 0 vals = some (counted, p) ∧
    Enough p (vals.map power).sum

theorem tally_spec {V : Type} (power : V → Nat) (vote : V → Option Nat) (total : Nat) :
    ∀ (vals : List V) (seen : List Nat) (p : Nat) (counted : List V) (q : Nat),
      tally power vote total seen p vals = some (counted, q) →
      counted.Sublist vals ∧ q = p + (counted.map power).sum ∧
      (∀ v ∈ counted, ∃ idx, vote v = some idx ∧ idx ∉ seen) ∧
      (counted.map vote).Nodup := by
  intro vals
  induction vals with
  | nil =>
    intro seen p counted q h
    simp only [tally, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons v rest ih =>
    intro seen p counted q h
    rw [tally] at h
    cases hv : vote v with
    | none =>
      simp only [hv] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih seen p counted q h
      exact ⟨h1.cons _, h2, h3, h4⟩
    | some idx =>
      simp only [hv] at h
      split at h
      · cases h
      rename_i hseen
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, by simp, by simp [hv, hseen], by simp⟩
      · cases hr : tally power vote total (idx :: seen) (p + power v) rest with
        | none => simp [hr] at h
        | some r =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h1, h2, h3, h4⟩ := ih (idx :: seen) (p + power v) r.1 r.2 hr
          refine ⟨h1.cons_cons _, by simp [h2]; omega, ?_, ?_⟩
          · intro w hw
            rcases List.mem_cons.1 hw with rfl | hw
            · exact ⟨idx, hv, hseen⟩
            · obtain ⟨j, hj, hjs⟩ := h3 w hw
              exact ⟨j, hj, fun hmem => hjs (List.mem_cons_of_mem _ hmem)⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hmem => ?_, h4⟩
            obtain ⟨w, hw, hwv⟩ := List.mem_map.1 hmem
            obtain ⟨j, hj, hjs⟩ := h3 w hw
            rw [hv] at hwv
            rw [hj] at hwv
            simp only [Option.some.injEq] at hwv
            exact hjs (by simp [hwv])

/-- Soundness of the tally. An accepted commit has counted validators that
are taken in order from the set, each with a valid vote, no two sharing a
vote, and with more than two thirds of the total power. -/
theorem tally_sound {V : Type} (power : V → Nat) (vote : V → Option Nat) (vals : List V)
    (h : Accepts power vote vals) :
    ∃ counted : List V, counted.Sublist vals ∧ (∀ v ∈ counted, (vote v).isSome) ∧
      (counted.map vote).Nodup ∧ Enough (counted.map power).sum (vals.map power).sum := by
  obtain ⟨counted, p, ht, he⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := tally_spec power vote _ vals [] 0 counted p ht
  refine ⟨counted, h1, fun v hv => ?_, h4, by simpa [h2] using he⟩
  obtain ⟨idx, hidx, _⟩ := h3 v hv
  simp [hidx]

/-- Two sets with more than two thirds of the power share members holding
more than one third. Two conflicting commits therefore need more than a third
of the power to sign both. -/
theorem quorum_intersection {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Nat)
    (A B : Finset ι) (hA : Enough (∑ i ∈ A, w i) (∑ i, w i))
    (hB : Enough (∑ i ∈ B, w i) (∑ i, w i)) :
    (∑ i, w i) < (∑ i ∈ A ∩ B, w i) * 3 := by
  unfold Enough at hA hB
  have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have h2 : ∑ i ∈ A ∪ B, w i ≤ ∑ i, w i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- A power of exactly two thirds is not enough, and one unit more is. -/
example : ¬ Enough 2 3 ∧ Enough 3 3 ∧ ¬ Enough 66 99 ∧ Enough 67 99 := by decide

/-! ### Publisher multisignature -/

/-- The matching loop of `verify_p2wsh_multisig_witness`: keys in order, each
tried against the current signature, stopping at the threshold. The result is
the number of matched. -/
def matched {K S : Type} (valid : S → K → Bool) (threshold : Nat) : List K → List S → Nat → Nat
  | [], _, m => m
  | _, [], m => m
  | k :: ks, s :: ss, m =>
    if valid s k then (if threshold ≤ m + 1 then m + 1 else matched valid threshold ks ss (m + 1))
    else matched valid threshold ks (s :: ss) m

theorem matches_spec {K S : Type} (valid : S → K → Bool) (threshold : Nat) :
    ∀ (keys : List K) (sigs : List S) (m : Nat),
      ∃ signers : List K, signers.Sublist keys ∧
        matched valid threshold keys sigs m = m + signers.length ∧
        ∀ k ∈ signers, ∃ s ∈ sigs, valid s k = true := by
  intro keys
  induction keys with
  | nil => intro sigs m; exact ⟨[], by simp, by simp [matched], by simp⟩
  | cons k ks ih =>
    intro sigs m
    cases sigs with
    | nil => exact ⟨[], by simp, by simp [matched], by simp⟩
    | cons s ss =>
      rw [matched]
      by_cases hv : valid s k = true
      · rw [if_pos hv]
        by_cases ht : threshold ≤ m + 1
        · rw [if_pos ht]
          exact ⟨[k], by simp, by simp, by simp [hv]⟩
        · rw [if_neg ht]
          obtain ⟨signers, h1, h2, h3⟩ := ih ss (m + 1)
          refine ⟨k :: signers, h1.cons_cons _, by rw [h2]; simp; omega, ?_⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨s, by simp, hv⟩
          · obtain ⟨t, ht', hvt⟩ := h3 x hx
            exact ⟨t, by simp [ht'], hvt⟩
      · rw [if_neg hv]
        obtain ⟨signers, h1, h2, h3⟩ := ih (s :: ss) m
        exact ⟨signers, h1.cons _, h2, h3⟩

/-- Soundness of the publisher check. If the loop reaches the threshold, at
least `threshold` keys of the set, distinct when the set has no repeated key,
each verified one of the supplied signatures. -/
theorem multisig_sound {K S : Type} (valid : S → K → Bool) (threshold : Nat) (keys : List K)
    (sigs : List S) (hk : keys.Nodup) (h : threshold ≤ matched valid threshold keys sigs 0) :
    ∃ signers : List K, signers.Sublist keys ∧ signers.Nodup ∧ threshold ≤ signers.length ∧
      ∀ k ∈ signers, ∃ s ∈ sigs, valid s k = true := by
  obtain ⟨signers, h1, h2, h3⟩ := matches_spec valid threshold keys sigs 0
  exact ⟨signers, h1, h1.nodup hk, by omega, h3⟩

/-- One signature cannot count for two keys, and signatures out of key order
do not match. -/
example : matched (fun (s k : Nat) => s == k) 2 [1, 2, 3] [1, 1] 0 = 1 ∧
    matched (fun (s k : Nat) => s == k) 2 [1, 2, 3] [2, 1] 0 = 1 ∧
    matched (fun (s k : Nat) => s == k) 2 [1, 2, 3] [1, 3] 0 = 2 := by decide

/-! ### Watchtower claim against the operator -/

/-- `WatchtowerPublicOutputs` with the work and height as numbers. -/
structure Claim where
  genesis : List Nat
  work : Nat
  height : Nat

/-- `check_watchtower_claim_against_operator`: `true` for `Ok`. -/
def claimOk (c : Claim) (genesis : List Nat) (work height : Nat) : Bool :=
  if c.genesis ≠ genesis then true
  else if work < c.work then false
  else if height < c.height then false
  else true

/-- The operator proof survives a verified claim exactly when the claim is from
another genesis or has at most the operator's work and commit height. Equal
work passes. -/
theorem claim_check (c : Claim) (genesis : List Nat) (work height : Nat) :
    claimOk c genesis work height = true ↔
      (c.genesis = genesis → c.work ≤ work ∧ c.height ≤ height) := by
  unfold claimOk
  by_cases hg : c.genesis = genesis <;> simp [hg]

end BitVM.Circuits.Thresholds
