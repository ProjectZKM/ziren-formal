import Projects.BitVML2Contracts.Proofs
import Projects.BitVML2Contracts.Lifecycle.Extracted

/- Exact success conditions and post-states of the eight entries. -/
namespace Stake.Lifecycle

variable {σ : Type}

/-- Every operator's lock is backed and every record is a uint256. -/
def Sound (s : Storage) : Prop :=
  ∀ a, s.lockedStakes a ≤ s.stakes a ∧ s.stakes a < 2^256

theorem blank_sound : Sound .blank := fun _ => by simp [Storage.blank]

/-- `initialize` runs once, with two nonzero addresses. -/
theorem initialize_result (self : Nat) (T : Token σ) (x : Call) (w : World σ) :
    Entry.initialize.code.exec self T x w =
      if w.storage.initialized = false ∧ x.arg .stakeToken ≠ 0 ∧ x.arg .gatewayAddress ≠ 0
      then some { w with storage := { w.storage with
        initialized := true
        stakeToken := x.arg .stakeToken
        gatewayAddress := x.arg .gatewayAddress } }
      else none := by
  by_cases h : w.storage.initialized = false <;>
    by_cases ht : x.arg .stakeToken = 0 <;> by_cases hg : x.arg .gatewayAddress = 0 <;>
    simp [Entry.code, initializeCode, Code.exec, Code.run, Cond.eval, Expr.eval,
      Storage.assign, h, ht, hg]

/-- `stake` succeeds exactly when the token pull succeeds and the credit fits
in a word. It credits the caller only. -/
theorem stake_result (self : Nat) (T : Token σ) (x : Call) (w : World σ) :
    Entry.stake.code.exec self T x w =
      (T.transferFrom w.storage.stakeToken self x.sender self (x.arg .amount) w.tokens).bind fun e =>
        if w.storage.stakes x.sender + x.arg .amount < 2^256
        then some ⟨{ w.storage with
          stakes := update w.storage.stakes x.sender (w.storage.stakes x.sender + x.arg .amount) }, e⟩
        else none := by
  cases ht : T.transferFrom w.storage.stakeToken self x.sender self (x.arg .amount) w.tokens <;>
    by_cases h : w.storage.stakes x.sender + x.arg .amount < 2^256 <;>
    simp [Entry.code, stakeCode, Code.exec, Code.run, Expr.eval, Storage.read, Storage.write, h, ht]

/-- `unstake` pays the caller from the unlocked part of the caller's stake. -/
theorem unstake_result (self : Nat) (T : Token σ) (x : Call) (w : World σ)
    (h : Sound w.storage) :
    Entry.unstake.code.exec self T x w =
      if w.storage.lockedStakes x.sender + x.arg .amount ≤ w.storage.stakes x.sender
      then (T.transfer w.storage.stakeToken self x.sender (x.arg .amount) w.tokens).map fun e =>
        ⟨{ w.storage with
          stakes := update w.storage.stakes x.sender (w.storage.stakes x.sender - x.arg .amount) }, e⟩
      else none := by
  have le := (h x.sender).1
  by_cases free : w.storage.lockedStakes x.sender + x.arg .amount ≤ w.storage.stakes x.sender
  · have h1 : x.arg .amount ≤ w.storage.stakes x.sender - w.storage.lockedStakes x.sender := by omega
    have h2 : x.arg .amount ≤ w.storage.stakes x.sender := by omega
    simp only [Entry.code, unstakeCode, Code.exec, Code.run, Cond.eval, Expr.eval]
    cases ht : T.transfer w.storage.stakeToken self x.sender (x.arg .amount) w.tokens <;>
      simp [Storage.read, Storage.write, le, h1, h2, free, ht]
  · have h1 : ¬ x.arg .amount ≤ w.storage.stakes x.sender - w.storage.lockedStakes x.sender := by omega
    simp [Entry.code, unstakeCode, Code.exec, Code.run, Cond.eval, Expr.eval,
      Storage.read, le, h1, free]

theorem lockStake_result (self : Nat) (T : Token σ) (x : Call) (w : World σ)
    (h : Sound w.storage) :
    Entry.lockStake.code.exec self T x w =
      if (x.sender = x.arg .operator ∨ x.sender = w.storage.gatewayAddress) ∧
        w.storage.lockedStakes (x.arg .operator) + x.arg .amount ≤ w.storage.stakes (x.arg .operator)
      then some { w with storage := { w.storage with
        lockedStakes := update w.storage.lockedStakes (x.arg .operator)
          (w.storage.lockedStakes (x.arg .operator) + x.arg .amount) } }
      else none := by
  obtain ⟨le, word⟩ := h (x.arg .operator)
  by_cases free : w.storage.lockedStakes (x.arg .operator) + x.arg .amount ≤
      w.storage.stakes (x.arg .operator)
  · have h1 : x.arg .amount ≤ w.storage.stakes (x.arg .operator) -
        w.storage.lockedStakes (x.arg .operator) := by omega
    have h2 : w.storage.lockedStakes (x.arg .operator) + x.arg .amount < 2^256 := by omega
    by_cases hop : x.sender = x.arg .operator <;>
      by_cases hgw : x.sender = w.storage.gatewayAddress <;>
      simp_all [Entry.code, lockStakeCode, Code.exec, Code.run, Cond.eval, Expr.eval,
        Storage.read, Storage.write, Storage.slot]
  · have h1 : ¬ x.arg .amount ≤ w.storage.stakes (x.arg .operator) -
        w.storage.lockedStakes (x.arg .operator) := by omega
    by_cases hop : x.sender = x.arg .operator <;>
      by_cases hgw : x.sender = w.storage.gatewayAddress <;>
      simp_all [-Nat.not_le, Entry.code, lockStakeCode, Code.exec, Code.run, Cond.eval, Expr.eval,
        Storage.read, Storage.slot]

/-- Natural subtraction saturates, so an excessive request clears the lock. -/
theorem unlockStake_result (self : Nat) (T : Token σ) (x : Call) (w : World σ) :
    Entry.unlockStake.code.exec self T x w =
      if x.sender = w.storage.gatewayAddress
      then some { w with storage := { w.storage with
        lockedStakes := update w.storage.lockedStakes (x.arg .operator)
          (w.storage.lockedStakes (x.arg .operator) - x.arg .amount) } }
      else none := by
  by_cases hgw : x.sender = w.storage.gatewayAddress <;>
    by_cases ha : x.arg .amount ≤ w.storage.lockedStakes (x.arg .operator)
  all_goals simp [Entry.code, unlockStakeCode, Code.exec, Code.run, Cond.eval, Expr.eval,
    Storage.read, Storage.write, Storage.slot, hgw, ha]
  congr 1; omega

/-- `slashStake` takes the locked part first and pays the gateway. -/
theorem slashStake_result (self : Nat) (T : Token σ) (x : Call) (w : World σ) :
    Entry.slashStake.code.exec self T x w =
      if x.sender = w.storage.gatewayAddress ∧ x.arg .amount ≤ w.storage.stakes (x.arg .operator)
      then (T.transfer w.storage.stakeToken self w.storage.gatewayAddress (x.arg .amount) w.tokens).map
        fun e => ⟨{ w.storage with
          stakes := update w.storage.stakes (x.arg .operator)
            (w.storage.stakes (x.arg .operator) - x.arg .amount)
          lockedStakes := update w.storage.lockedStakes (x.arg .operator)
            (w.storage.lockedStakes (x.arg .operator) - x.arg .amount) }, e⟩
      else none := by
  by_cases hgw : x.sender = w.storage.gatewayAddress
  case neg => simp [Entry.code, slashStakeCode, Code.exec, Code.run, Cond.eval, Expr.eval,
    Storage.slot, hgw]
  by_cases ha : x.arg .amount ≤ w.storage.stakes (x.arg .operator)
  case neg => simp [Entry.code, slashStakeCode, Code.exec, Code.run, Cond.eval, Expr.eval,
    Storage.slot, Storage.read, hgw, ha]
  simp only [Entry.code, slashStakeCode, Code.exec, Code.run, Cond.eval, Expr.eval]
  by_cases hl : x.arg .amount < w.storage.lockedStakes (x.arg .operator)
  · have hle : x.arg .amount ≤ w.storage.lockedStakes (x.arg .operator) := by omega
    cases ht : T.transfer w.storage.stakeToken self w.storage.gatewayAddress (x.arg .amount) w.tokens <;>
      simp [Storage.read, Storage.write, Storage.slot, hgw, ha, hl, hle, ht]
  · have hz : w.storage.lockedStakes (x.arg .operator) - x.arg .amount = 0 := by omega
    cases ht : T.transfer w.storage.stakeToken self w.storage.gatewayAddress (x.arg .amount) w.tokens <;>
      simp [Storage.read, Storage.write, Storage.slot, hgw, ha, hl, hz, ht]

/-- `signed` is the abstract result of the library signature check. -/
theorem registerPubkey_result (self : Nat) (T : Token σ) (x : Call) (w : World σ) :
    Entry.registerPubkey.code.exec self T x w =
      if w.storage.addressToPubkey x.sender = 0 ∧ w.storage.pubkeyToAddress (x.arg .pubkey) = 0 ∧
        (x.arg .pubkeyPrefix = 2 ∨ x.arg .pubkeyPrefix = 3) ∧ x.signed = true
      then some { w with storage := { w.storage with
        addressToPubkey := update w.storage.addressToPubkey x.sender (x.arg .pubkey)
        pubkeyToAddress := update w.storage.pubkeyToAddress (x.arg .pubkey) x.sender } }
      else none := by
  by_cases h1 : w.storage.addressToPubkey x.sender = 0 <;>
    by_cases h2 : w.storage.pubkeyToAddress (x.arg .pubkey) = 0 <;>
    by_cases h3 : x.arg .pubkeyPrefix = 2 <;> by_cases h4 : x.arg .pubkeyPrefix = 3 <;>
    by_cases h5 : x.signed <;>
    simp_all [Entry.code, registerPubkeyCode, Code.exec, Code.run, Cond.eval, Expr.eval,
      Storage.read, Storage.write]

theorem unregisterPubkey_result (self : Nat) (T : Token σ) (x : Call) (w : World σ) :
    Entry.unregisterPubkey.code.exec self T x w =
      if w.storage.addressToPubkey x.sender ≠ 0 ∧ w.storage.lockedStakes x.sender = 0
      then some { w with storage := { w.storage with
        addressToPubkey := update w.storage.addressToPubkey x.sender 0
        pubkeyToAddress := update w.storage.pubkeyToAddress
          (w.storage.addressToPubkey x.sender) 0 } }
      else none := by
  by_cases h1 : w.storage.addressToPubkey x.sender = 0 <;>
    by_cases h2 : w.storage.lockedStakes x.sender = 0 <;>
    simp [Entry.code, unregisterPubkeyCode, Code.exec, Code.run, Cond.eval, Expr.eval,
      Storage.read, Storage.write, h1, h2]

/-- The projection used by the single-operator model of `lockStake` and `unlockStake`. -/
def project (x : Call) (s : Storage) : Input :=
  ⟨x.sender, x.arg .operator, s.gatewayAddress, s.stakes (x.arg .operator),
    s.lockedStakes (x.arg .operator), x.arg .amount⟩

/-- The full-storage program and the single-operator program agree on `lockStake`. -/
theorem lock_agrees (self : Nat) (T : Token σ) (x : Call) (w : World σ)
    (h : Sound w.storage) (amount : x.arg .amount < 2^256) :
    Entry.lockStake.code.exec self T x w =
      (Stake.lockStake.run (project x w.storage)).map fun l =>
        { w with storage := w.storage.write .lockedStakes (x.arg .operator) l } := by
  rw [lockStake_result self T x w h,
    Stake.lock_result _ ⟨(h _).1, (h _).2, amount⟩]
  split <;> rename_i c <;> simp [project, c, Storage.write]

theorem unlock_agrees (self : Nat) (T : Token σ) (x : Call) (w : World σ) :
    Entry.unlockStake.code.exec self T x w =
      (Stake.unlockStake.run (project x w.storage)).map fun l =>
        { w with storage := w.storage.write .lockedStakes (x.arg .operator) l } := by
  rw [unlockStake_result, Stake.unlock_result]
  split <;> rename_i c <;> simp [project, c, Storage.write]

end Stake.Lifecycle
