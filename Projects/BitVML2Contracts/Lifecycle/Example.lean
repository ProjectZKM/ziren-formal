import Projects.BitVML2Contracts.Lifecycle.Accounting

/- A concrete token and a concrete lifecycle that satisfy every hypothesis. -/
namespace Stake.Lifecycle.Example

/-- Balances indexed by token and account. -/
abbrev Bank := Nat → Nat → Nat

def move (token src dst amount : Nat) (s : Bank) : Option Bank :=
  if amount ≤ s token src then
    let debited := update (s token) src (s token src - amount)
    some fun t => if t = token then update debited dst (debited dst + amount) else s t
  else none

/-- Allowances are omitted. They only restrict the calls that succeed. -/
def bank : Token Bank where
  transfer token caller to amount := move token caller to amount
  transferFrom token _ src dst amount := move token src dst amount
  balance token account s := s token account

theorem move_exact (token src dst amount : Nat) (s s' : Bank) (ne : src ≠ dst)
    (h : move token src dst amount s = some s') :
    s' token src + amount = s token src ∧ s' token dst = s token dst + amount := by
  unfold move at h
  split at h
  · cases h
    simp [update, ne, Ne.symm ne]
    omega
  · cases h

theorem bank_exact : Exact bank where
  transfer _ _ _ _ _ _ ne h := move_exact _ _ _ _ _ _ ne h
  transferFrom _ _ _ _ _ _ _ ne h := move_exact _ _ _ _ _ _ ne h

/-- Other parties may donate and may not spend the tokens of contract 1. -/
def Passive (s s' : Bank) : Prop := ∀ token, s token 1 ≤ s' token 1

def args (operator amount : Nat) : Arg → Nat
  | .operator => operator
  | .amount => amount
  | .stakeToken => 2
  | .gatewayAddress => 3
  | .pubkey => 7
  | .pubkeyPrefix => 2

/-- Operator 4 owns 100 units of token 2 before deployment. -/
def wallets : Bank := fun token account => if token = 2 ∧ account = 4 then 100 else 0

def donate (s : Bank) : Bank := fun t a => if t = 2 ∧ a = 1 then s t a + 5 else s t a

def call (e : Entry) (sender operator amount : Nat) (w : World Bank) : World Bank :=
  e.code.after 1 bank ⟨sender, args operator amount, true⟩ w

def deployed : World Bank := call .initialize 9 0 0 ⟨.blank, wallets⟩
def registered : World Bank := call .registerPubkey 4 0 0 deployed
def staked : World Bank := call .stake 4 0 100 registered
def locked : World Bank := call .lockStake 4 4 60 staked
def rejected : World Bank := call .unstake 4 0 41 locked
def slashed : World Bank := call .slashStake 3 4 30 rejected
def withdrawn : World Bank := call .unstake 4 0 40 slashed
def donated : World Bank := ⟨withdrawn.storage, donate withdrawn.tokens⟩

/-- Registration, a deposit of 100, a lock of 60, a rejected withdrawal of 41,
a slash of 30, a withdrawal of 40 and a donation of 5 form a history. -/
theorem example_history : History 1 bank Passive ⟨.blank, wallets⟩ 100 70 donated := by
  have valid : ∀ a b c, a ≠ 0 → a < 2^160 → b < 2^160 → a ≠ 1 →
      Call.Valid 1 ⟨a, args b c, true⟩ := fun _ _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  refine .other _ ?_ (w := withdrawn) ?_
  · intro token
    simp only [donate]
    split <;> omega
  · exact .call .unstake _ (valid 4 0 40 (by decide) (by decide) (by decide) (by decide)) <|
      .call .slashStake _ (valid 3 4 30 (by decide) (by decide) (by decide) (by decide)) <|
      .call .unstake _ (valid 4 0 41 (by decide) (by decide) (by decide) (by decide)) <|
      .call .lockStake _ (valid 4 4 60 (by decide) (by decide) (by decide) (by decide)) <|
      .call .stake _ (valid 4 0 100 (by decide) (by decide) (by decide) (by decide)) <|
      .call .registerPubkey _ (valid 4 0 0 (by decide) (by decide) (by decide) (by decide)) <|
      .call .initialize _ (valid 9 0 0 (by decide) (by decide) (by decide) (by decide)) .start

/-- The final record is 30, fully locked, and the contract holds 35 tokens. -/
theorem example_final :
    donated.storage.stakes 4 = 30 ∧ donated.storage.lockedStakes 4 = 30 ∧
    donated.custody 1 bank = 35 ∧ donated.storage.pubkeyToAddress 7 = 4 := by
  decide

/-- The coverage theorem applies to a deposit, a slash and a withdrawal. -/
theorem example_covered (w : World Bank) (paid out : Nat)
    (run : History 1 bank Passive
      ⟨{ Storage.blank with initialized := true, stakeToken := 2, gatewayAddress := 3 }, wallets⟩
      paid out w) : w.storage.stakes 4 ≤ w.custody 1 bank :=
  stake_covered bank_exact (fun _ _ h => h) run 4 (by decide)

end Stake.Lifecycle.Example
