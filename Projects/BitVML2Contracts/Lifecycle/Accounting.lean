import Projects.BitVML2Contracts.Lifecycle.Invariants

/- The sum of all recorded stakes and the tokens held by the contract. -/
namespace Stake.Lifecycle

variable {σ : Type}

def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem sum_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumBelow f n = sumBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBelow, ih fun i hi => h i (by omega), h n (by omega)]

theorem sum_update (f : Nat → Nat) (k v n : Nat) (h : k < n) :
    sumBelow (update f k v) n + f k = sumBelow f n + v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    by_cases eq : k = n
    · subst eq
      have same : sumBelow (update f k v) k = sumBelow f k :=
        sum_congr _ _ _ fun i hi => by simp [update, Nat.ne_of_lt hi]
      have at_k : update f k v k = v := by simp [update]
      omega
    · have at_n : update f k v n = f n := by simp [update, Ne.symm eq]
      have := ih (by omega)
      omega

theorem le_sum (f : Nat → Nat) (k n : Nat) (h : k < n) : f k ≤ sumBelow f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    by_cases eq : k = n
    · subst eq; omega
    · have := ih (by omega); omega

/-- The sum of the recorded stakes of all 160-bit addresses. -/
def Storage.recorded (s : Storage) : Nat := sumBelow s.stakes (2^160)

/-- The stake token balance of the contract. -/
def World.custody (self : Nat) (T : Token σ) (w : World σ) : Nat :=
  T.balance w.storage.stakeToken self w.tokens

/-- A successful transfer between two distinct accounts moves exactly the
requested amount. This is the assumption on the token. It fails for tokens
that charge a fee on transfer. -/
structure Exact (T : Token σ) : Prop where
  transfer : ∀ token caller to amount s s', caller ≠ to →
    T.transfer token caller to amount s = some s' →
    T.balance token caller s' + amount = T.balance token caller s ∧
    T.balance token to s' = T.balance token to s + amount
  transferFrom : ∀ token caller src dst amount s s', src ≠ dst →
    T.transferFrom token caller src dst amount s = some s' →
    T.balance token src s' + amount = T.balance token src s ∧
    T.balance token dst s' = T.balance token dst s + amount

/-- A successful call changes the recorded sum by the amount it requested from
the token. Every other call leaves the sum unchanged. The token is arbitrary. -/
theorem recorded_step (e : Entry) (self : Nat) (T : Token σ) (x : Call) (w v : World σ)
    (h : Sound w.storage) (valid : x.Valid self) (run : e.code.exec self T x w = some v) :
    v.storage.recorded + e.debit x = w.storage.recorded + e.credit x := by
  have post := success_storage e self T x w v h run
  have hs := sum_update w.storage.stakes x.sender
  have ho := sum_update w.storage.stakes (x.arg .operator)
  have := valid.sender
  have := valid.operator
  cases e <;> simp only at post <;> simp only [Entry.debit, Entry.credit, Storage.recorded]
  case «initialize» => rw [post.2.2]
  case stake =>
    rw [post.2.2]
    have := hs (w.storage.stakes x.sender + x.arg .amount) _ valid.sender
    simp only; omega
  case unstake =>
    rw [post.2.2]
    have := hs (w.storage.stakes x.sender - x.arg .amount) _ valid.sender
    simp only; omega
  case lockStake => rw [post.2.2]
  case unlockStake => rw [post.2]
  case slashStake =>
    rw [post.2.2.2]
    have := ho (w.storage.stakes (x.arg .operator) - x.arg .amount) _ valid.operator
    simp only; omega
  case registerPubkey => rw [post.2.2.2]
  case unregisterPubkey => rw [post.2.2]

/-- With an exact token the contract balance moves by the same amount. -/
theorem custody_step (e : Entry) (self : Nat) (T : Token σ) (exact_ : Exact T) (x : Call)
    (w v : World σ) (h : Sound w.storage) (valid : x.Valid self)
    (run : e.code.exec self T x w = some v) :
    T.balance w.storage.stakeToken self v.tokens + e.debit x =
      w.custody self T + e.credit x := by
  have post := success_storage e self T x w v h run
  cases e <;> simp only at post <;> simp only [Entry.debit, Entry.credit, World.custody]
  case stake => exact (exact_.transferFrom _ _ _ _ _ _ _ valid.external post.2.1).2
  case unstake => exact (exact_.transfer _ _ _ _ _ _ (Ne.symm valid.external) post.2.1).1
  case slashStake =>
    exact (exact_.transfer _ _ _ _ _ _ (post.1 ▸ Ne.symm valid.external) post.2.2.1).1
  case «initialize» => rw [post.2.1]
  case lockStake => rw [post.2.1]
  case unlockStake => rw [post.1]
  case registerPubkey => rw [post.2.2.1]
  case unregisterPubkey => rw [post.2.1]

/-- For any entry, caller and arguments, the change of the recorded sum equals
the change of the contract's token balance. The equation avoids subtraction. -/
theorem accounting_step (e : Entry) (self : Nat) (T : Token σ) (exact_ : Exact T) (x : Call)
    (w : World σ) (h : Sound w.storage) (valid : x.Valid self) :
    (e.code.after self T x w).storage.recorded + w.custody self T =
      w.storage.recorded +
        T.balance w.storage.stakeToken self (e.code.after self T x w).tokens := by
  refine after_cases e self T x w (fun v => v.storage.recorded + w.custody self T =
    w.storage.recorded + T.balance w.storage.stakeToken self v.tokens) rfl fun v run => ?_
  have := recorded_step e self T x w v h valid run
  have := custody_step e self T exact_ x w v h valid run
  omega

/-- Over any history the recorded sum is the initial sum plus all successful
deposits minus all successful withdrawals and slashes. -/
theorem accounting_history {self : Nat} {T : Token σ} {env : σ → σ → Prop}
    {start w : World σ} {paid out : Nat} (h : Sound start.storage)
    (run : History self T env start paid out w) :
    w.storage.recorded + out = start.storage.recorded + paid := by
  induction run with
  | start => rfl
  | other _ _ _ ih => exact ih
  | @call paid out w e x valid prev ih =>
    simp only [Entry.succeeds, Code.after]
    rcases Option.eq_none_or_eq_some (e.code.exec self T x w) with run | ⟨v, run⟩
    · simpa [run] using ih
    · have := recorded_step e self T x w v (history_sound h prev) valid run
      simp only [run, Option.isSome_some, ite_true, Option.getD_some]
      omega

/-- The contract always holds enough tokens for all recorded stakes, provided
that the token is exact and that no other party can lower the balance of the
contract. Direct donations are allowed. -/
theorem solvent {self : Nat} {T : Token σ} {env : σ → σ → Prop}
    {start w : World σ} {paid out : Nat} (exact_ : Exact T)
    (passive : ∀ s s', env s s' → ∀ token, T.balance token self s ≤ T.balance token self s')
    (h : Sound start.storage) (ready : start.storage.initialized = true)
    (funded : start.storage.recorded ≤ start.custody self T)
    (run : History self T env start paid out w) :
    w.storage.recorded ≤ w.custody self T := by
  induction run with
  | start => exact funded
  | other tokens move _ ih => exact Nat.le_trans ih (passive _ _ move _)
  | @call paid out w e x valid prev ih =>
    have step := accounting_step e self T exact_ x w (history_sound h prev) valid
    have before := configuration_fixed h ready prev
    have next := configuration_fixed h ready (.call e x valid prev)
    unfold World.custody at step ih ⊢
    rw [next.2.1, ← before.2.1]
    omega

/-- After deployment each operator's record is covered by the tokens held. -/
theorem stake_covered {self : Nat} {T : Token σ} {env : σ → σ → Prop} {tokens : σ}
    {token gateway : Nat} {w : World σ} {paid out : Nat} (exact_ : Exact T)
    (passive : ∀ s s', env s s' → ∀ token, T.balance token self s ≤ T.balance token self s')
    (run : History self T env
      ⟨{ Storage.blank with initialized := true, stakeToken := token, gatewayAddress := gateway },
        tokens⟩ paid out w)
    (operator : Nat) (address : operator < 2^160) :
    w.storage.stakes operator ≤ w.custody self T := by
  have zero : ∀ n, sumBelow (fun _ => 0) n = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [sumBelow, ih]
  have covered := solvent exact_ passive blank_sound rfl
    (by simp [Storage.recorded, Storage.blank, zero]) run
  exact Nat.le_trans (le_sum _ _ _ address) covered

end Stake.Lifecycle
