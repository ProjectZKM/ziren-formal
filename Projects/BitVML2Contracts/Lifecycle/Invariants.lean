import Projects.BitVML2Contracts.Lifecycle.Results

/- Invariants over arbitrary finite call sequences. -/
namespace Stake.Lifecycle

variable {σ : Type}

/-- The operator whose record a call may change. -/
def Entry.subject (x : Call) : Entry → Option Nat
  | .initialize => none
  | .stake | .unstake | .registerPubkey | .unregisterPubkey => some x.sender
  | .lockStake | .unlockStake | .slashStake => some (x.arg .operator)

/-- Facts of the calling convention. The source makes external calls only to
the stake token, so the contract never calls itself. -/
structure Call.Valid (contract : Nat) (x : Call) : Prop where
  nonzero : x.sender ≠ 0
  sender : x.sender < 2^160
  operator : x.arg .operator < 2^160
  external : x.sender ≠ contract

/-- Tokens credited to a record by a successful call. -/
def Entry.credit (x : Call) : Entry → Nat
  | .stake => x.arg .amount
  | _ => 0

/-- Tokens debited from a record by a successful call. -/
def Entry.debit (x : Call) : Entry → Nat
  | .unstake | .slashStake => x.arg .amount
  | _ => 0

def Entry.succeeds (e : Entry) (self : Nat) (T : Token σ) (x : Call) (w : World σ) : Bool :=
  (e.code.exec self T x w).isSome

/-- `History self T env start paid out w` holds when `w` follows `start` after
finitely many calls and token transitions made by other parties. A call may use
any entry, caller and arguments, and may revert. `env` limits the transitions
of other parties. `paid` and `out` add up the credits and debits of the
successful calls. -/
inductive History (self : Nat) (T : Token σ) (env : σ → σ → Prop) (start : World σ) :
    Nat → Nat → World σ → Prop
  | start : History self T env start 0 0 start
  | call {paid out : Nat} {w : World σ} (e : Entry) (x : Call) (valid : x.Valid self)
      (prev : History self T env start paid out w) :
      History self T env start
        (paid + if e.succeeds self T x w then e.credit x else 0)
        (out + if e.succeeds self T x w then e.debit x else 0)
        (e.code.after self T x w)
  | other {paid out : Nat} {w : World σ} (tokens : σ) (move : env w.tokens tokens)
      (prev : History self T env start paid out w) :
      History self T env start paid out ⟨w.storage, tokens⟩

/-- A reverted call changes neither the storage nor the token state. -/
theorem revert_unchanged (c : Code) (self : Nat) (T : Token σ) (x : Call) (w : World σ)
    (h : c.exec self T x w = none) : c.after self T x w = w := by
  simp [Code.after, h]

/-- Case analysis for a property of the result of one call. -/
theorem after_cases (e : Entry) (self : Nat) (T : Token σ) (x : Call) (w : World σ)
    (P : World σ → Prop) (reverted : P w)
    (success : ∀ v, e.code.exec self T x w = some v → P v) : P (e.code.after self T x w) := by
  unfold Code.after
  cases h : e.code.exec self T x w with
  | none => exact reverted
  | some v => exact success v h

/-- The possible storage after a successful call. -/
theorem success_storage (e : Entry) (self : Nat) (T : Token σ) (x : Call) (w v : World σ)
    (h : Sound w.storage) (run : e.code.exec self T x w = some v) :
    match e with
    | .initialize => w.storage.initialized = false ∧ v.tokens = w.tokens ∧
        v.storage = { w.storage with
          initialized := true
          stakeToken := x.arg .stakeToken
          gatewayAddress := x.arg .gatewayAddress }
    | .stake => w.storage.stakes x.sender + x.arg .amount < 2^256 ∧
        T.transferFrom w.storage.stakeToken self x.sender self (x.arg .amount) w.tokens =
          some v.tokens ∧
        v.storage = { w.storage with
          stakes := update w.storage.stakes x.sender (w.storage.stakes x.sender + x.arg .amount) }
    | .unstake => w.storage.lockedStakes x.sender + x.arg .amount ≤ w.storage.stakes x.sender ∧
        T.transfer w.storage.stakeToken self x.sender (x.arg .amount) w.tokens = some v.tokens ∧
        v.storage = { w.storage with
          stakes := update w.storage.stakes x.sender (w.storage.stakes x.sender - x.arg .amount) }
    | .lockStake => w.storage.lockedStakes (x.arg .operator) + x.arg .amount ≤
          w.storage.stakes (x.arg .operator) ∧ v.tokens = w.tokens ∧
        v.storage = { w.storage with
          lockedStakes := update w.storage.lockedStakes (x.arg .operator)
            (w.storage.lockedStakes (x.arg .operator) + x.arg .amount) }
    | .unlockStake => v.tokens = w.tokens ∧
        v.storage = { w.storage with
          lockedStakes := update w.storage.lockedStakes (x.arg .operator)
            (w.storage.lockedStakes (x.arg .operator) - x.arg .amount) }
    | .slashStake => x.sender = w.storage.gatewayAddress ∧
        x.arg .amount ≤ w.storage.stakes (x.arg .operator) ∧
        T.transfer w.storage.stakeToken self w.storage.gatewayAddress (x.arg .amount) w.tokens =
          some v.tokens ∧
        v.storage = { w.storage with
          stakes := update w.storage.stakes (x.arg .operator)
            (w.storage.stakes (x.arg .operator) - x.arg .amount)
          lockedStakes := update w.storage.lockedStakes (x.arg .operator)
            (w.storage.lockedStakes (x.arg .operator) - x.arg .amount) }
    | .registerPubkey => w.storage.addressToPubkey x.sender = 0 ∧
        w.storage.pubkeyToAddress (x.arg .pubkey) = 0 ∧ v.tokens = w.tokens ∧
        v.storage = { w.storage with
          addressToPubkey := update w.storage.addressToPubkey x.sender (x.arg .pubkey)
          pubkeyToAddress := update w.storage.pubkeyToAddress (x.arg .pubkey) x.sender }
    | .unregisterPubkey => w.storage.addressToPubkey x.sender ≠ 0 ∧ v.tokens = w.tokens ∧
        v.storage = { w.storage with
          addressToPubkey := update w.storage.addressToPubkey x.sender 0
          pubkeyToAddress := update w.storage.pubkeyToAddress
            (w.storage.addressToPubkey x.sender) 0 } := by
  cases e
  case «initialize» =>
    rw [initialize_result] at run
    split at run
    · rename_i c; cases run; exact ⟨c.1, rfl, rfl⟩
    · cases run
  case stake =>
    rw [stake_result] at run
    cases ht : T.transferFrom w.storage.stakeToken self x.sender self (x.arg .amount) w.tokens with
    | none => simp [ht] at run
    | some t =>
      rw [ht, Option.bind_some] at run
      split at run
      · rename_i fits; cases run; exact ⟨fits, rfl, rfl⟩
      · cases run
  case unstake =>
    rw [unstake_result self T x w h] at run
    split at run
    · rename_i free
      cases ht : T.transfer w.storage.stakeToken self x.sender (x.arg .amount) w.tokens with
      | none => simp [ht] at run
      | some t => rw [ht] at run; cases run; exact ⟨free, rfl, rfl⟩
    · cases run
  case lockStake =>
    rw [lockStake_result self T x w h] at run
    split at run
    · rename_i c; cases run; exact ⟨c.2, rfl, rfl⟩
    · cases run
  case unlockStake =>
    rw [unlockStake_result] at run
    split at run
    · cases run; exact ⟨rfl, rfl⟩
    · cases run
  case slashStake =>
    rw [slashStake_result] at run
    split at run
    · rename_i c
      cases ht : T.transfer w.storage.stakeToken self w.storage.gatewayAddress (x.arg .amount)
        w.tokens with
      | none => simp [ht] at run
      | some t => rw [ht] at run; cases run; exact ⟨c.1, c.2, rfl, rfl⟩
    · cases run
  case registerPubkey =>
    rw [registerPubkey_result] at run
    split at run
    · rename_i c; cases run; exact ⟨c.1, c.2.1, rfl, rfl⟩
    · cases run
  case unregisterPubkey =>
    rw [unregisterPubkey_result] at run
    split at run
    · rename_i c; cases run; exact ⟨c.1, rfl, rfl⟩
    · cases run

/-- One call by any caller preserves `locked ≤ total` for every operator. -/
theorem sound_step (e : Entry) (self : Nat) (T : Token σ) (x : Call) (w : World σ)
    (h : Sound w.storage) : Sound (e.code.after self T x w).storage := by
  refine after_cases e self T x w (fun v => Sound v.storage) h fun v run a => ?_
  have post := success_storage e self T x w v h run
  have ha := h a
  cases e <;> simp only at post
  case «initialize» => rw [post.2.2]; exact ha
  case stake =>
    rw [post.2.2]; simp only [update]; split
    · subst a; omega
    · exact ha
  case unstake =>
    rw [post.2.2]; simp only [update]; split
    · subst a; omega
    · exact ha
  case lockStake =>
    rw [post.2.2]; simp only [update]; split
    · subst a; omega
    · exact ha
  case unlockStake =>
    rw [post.2]; simp only [update]; split
    · subst a; omega
    · exact ha
  case slashStake =>
    rw [post.2.2.2]; simp only [update]; split
    · subst a; omega
    · exact ha
  case registerPubkey => rw [post.2.2.2]; exact ha
  case unregisterPubkey => rw [post.2.2]; exact ha

theorem history_sound {self : Nat} {T : Token σ} {env : σ → σ → Prop} {start w : World σ}
    {paid out : Nat} (h : Sound start.storage) (run : History self T env start paid out w) :
    Sound w.storage := by
  induction run with
  | start => exact h
  | call e x _ _ ih => exact sound_step e self T x _ ih
  | other _ _ _ ih => exact ih

/-- From blank storage, any finite sequence of the eight entries by any callers
keeps every operator's lock within that operator's stake. The token and the
actions of other token holders are arbitrary. -/
theorem locked_le_total {self : Nat} {T : Token σ} {env : σ → σ → Prop} {tokens : σ}
    {w : World σ} {paid out : Nat}
    (run : History self T env ⟨.blank, tokens⟩ paid out w) (operator : Nat) :
    w.storage.lockedStakes operator ≤ w.storage.stakes operator :=
  (history_sound blank_sound run operator).1

/-- A call changes the stake, lock and key of its subject only. -/
theorem isolation (e : Entry) (self : Nat) (T : Token σ) (x : Call) (w : World σ)
    (h : Sound w.storage) (other : Nat) (ne : e.subject x ≠ some other) :
    (e.code.after self T x w).storage.stakes other = w.storage.stakes other ∧
    (e.code.after self T x w).storage.lockedStakes other = w.storage.lockedStakes other ∧
    (e.code.after self T x w).storage.addressToPubkey other =
      w.storage.addressToPubkey other := by
  refine after_cases e self T x w (fun v => v.storage.stakes other = w.storage.stakes other ∧
    v.storage.lockedStakes other = w.storage.lockedStakes other ∧
    v.storage.addressToPubkey other = w.storage.addressToPubkey other) ⟨rfl, rfl, rfl⟩
    fun v run => ?_
  have post := success_storage e self T x w v h run
  cases e <;> simp only at post <;>
    simp only [Entry.subject, ne_eq, Option.some.injEq] at ne
  case «initialize» => rw [post.2.2]; exact ⟨rfl, rfl, rfl⟩
  all_goals
    have ne' := Ne.symm ne
    first
    | rw [post.2.2.2]; simp [update, ne']
    | rw [post.2.2]; simp [update, ne']
    | rw [post.2]; simp [update, ne']

/-- Successful initialization is permanent and fixes the token and the gateway. -/
theorem configuration_fixed {self : Nat} {T : Token σ} {env : σ → σ → Prop}
    {start w : World σ} {paid out : Nat} (h : Sound start.storage)
    (ready : start.storage.initialized = true) (run : History self T env start paid out w) :
    w.storage.initialized = true ∧ w.storage.stakeToken = start.storage.stakeToken ∧
      w.storage.gatewayAddress = start.storage.gatewayAddress := by
  induction run with
  | start => exact ⟨ready, rfl, rfl⟩
  | other _ _ _ ih => exact ih
  | @call _ _ w e x _ prev ih =>
    refine after_cases e self T x w (fun v => v.storage.initialized = true ∧
      v.storage.stakeToken = start.storage.stakeToken ∧
      v.storage.gatewayAddress = start.storage.gatewayAddress) ih fun v run => ?_
    have post := success_storage e self T x w v (history_sound h prev) run
    cases e <;> simp only at post
    case «initialize» => rw [ih.1] at post; cases post.1
    all_goals first
      | rw [post.2.2.2]; exact ih
      | rw [post.2.2]; exact ih
      | rw [post.2]; exact ih

/-- The two key maps are mutually inverse on nonzero addresses and keys. -/
def Registry (s : Storage) : Prop :=
  ∀ a k, a ≠ 0 → k ≠ 0 → (s.addressToPubkey a = k ↔ s.pubkeyToAddress k = a)

theorem registry_step (e : Entry) (self : Nat) (T : Token σ) (x : Call) (w : World σ)
    (h : Sound w.storage) (valid : x.Valid self) (reg : Registry w.storage) :
    Registry (e.code.after self T x w).storage := by
  refine after_cases e self T x w (fun v => Registry v.storage) reg fun v run a k ha hk => ?_
  have post := success_storage e self T x w v h run
  have r := reg a k ha hk
  cases e <;> simp only at post
  case registerPubkey =>
    obtain ⟨free, unused, _, eq⟩ := post
    rw [eq]; simp only [update]
    split <;> split <;> subst_vars <;> omega
  case unregisterPubkey =>
    obtain ⟨_, _, eq⟩ := post
    have own := reg x.sender k valid.nonzero hk
    rw [eq]; simp only [update]
    split <;> split <;> subst_vars <;> omega
  all_goals first
    | rw [post.2.2.2]; exact r
    | rw [post.2.2]; exact r
    | rw [post.2]; exact r

/-- From blank storage each registered key has one owner. A slash resolves its
operator through `pubkeyToAddress`. -/
theorem registry_inverse {self : Nat} {T : Token σ} {env : σ → σ → Prop} {tokens : σ}
    {w : World σ} {paid out : Nat} (run : History self T env ⟨.blank, tokens⟩ paid out w) :
    Registry w.storage := by
  induction run with
  | start => intro a k ha hk; simp [Storage.blank, eq_comm, ha, hk]
  | call e x valid prev ih =>
    exact registry_step e self T x _ (history_sound blank_sound prev) valid ih
  | other _ _ _ ih => exact ih

end Stake.Lifecycle
