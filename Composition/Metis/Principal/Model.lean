import Composition.Metis.ERC20.Accounting

/-! Reconcile one standard token pair with independently observed effects.
Transaction batches are chronological. The underlying bridge history is newest first. -/
namespace Metis.ERC20.Principal

structure Binding where
  commitment : Nat
  token : Nat
  representation : Nat
  escrow : Nat
  l1Vault : Nat
  l2Vault : Nat
  deriving DecidableEq, Repr

structure Accounts where
  principal : Snapshot
  l1Fees : Nat
  l2Fees : Nat
  deriving DecidableEq, Repr

structure Scope where
  pair : Binding
  inbound : SourceDomain
  outbound : SourceDomain
  keys : List Key
  fee : Key → Nat
  start : Accounts

/-- ERC20 transfer with zero denoting mint or burn. The key and effect
select the chain. The amount is always in the common token base unit. -/
structure Transfer where
  token : Nat
  sender : Nat
  recipient : Nat
  amount : Nat
  deriving DecidableEq, Repr

/-- The native bridge fee credited to the source-chain operations vault. -/
structure Charge where
  vault : Nat
  amount : Nat
  deriving DecidableEq, Repr

structure Line where
  event : Event
  token : Option Transfer
  nativeFee : Option Charge
  deriving DecidableEq, Repr

/-- Measured balance of the debit owner or payout beneficiary for this leg. -/
structure Change where
  token : Nat
  owner : Nat
  before : Nat
  after : Nat
  deriving DecidableEq, Repr

structure Reading where
  line : Line
  change : Option Change
  deriving DecidableEq, Repr

structure Receipt where
  ok : Bool
  pair : Binding
  entries : List Reading
  accounts : Accounts
  deriving DecidableEq, Repr

def inbound (k : Key) : Bool := k.domain.direction == .EthereumToMetis

def expected (s : Scope) (e : Event) : Line :=
  let k := e.1
  let p := s.pair
  let a := k.asset.amount
  let release := fun who => Transfer.mk p.token p.escrow who a
  let mint := fun who => Transfer.mk p.representation 0 who a
  match e.2 with
  | .debit =>
    let debit := if inbound k then Transfer.mk p.token k.sender p.escrow a
      else Transfer.mk p.representation k.sender 0 a
    ⟨e, some debit, some ⟨if inbound k then p.l1Vault else p.l2Vault, s.fee k⟩⟩
  | .deliver =>
    let who := payee .Delivery k.asset
    ⟨e, some (if inbound k then mint who else release who), none⟩
  | .refund _ =>
    let who := payee .Refund k.asset
    ⟨e, some (if inbound k then release who else mint who), none⟩
  | .cancel _ => ⟨e, none, none⟩

def Reading.accurate (r : Reading) : Bool :=
  match r.line.token, r.change with
  | none, none => true
  | some t, some c =>
    c.token == t.token &&
      if r.line.event.2 == .debit then c.owner == t.sender && c.after + t.amount == c.before
      else c.owner == t.recipient && c.before + t.amount == c.after
  | _, _ => false

def admissible (s : Scope) : Bool :=
  let x := s.start.principal
  s.pair.commitment != 0 && s.inbound.direction == .EthereumToMetis &&
  s.outbound.direction == .MetisToEthereum &&
  decide (s.keys.map (fun k => (k.domain, k.nonce))).Nodup &&
  s.keys.all (fun k => k.asset.mappingCommitment == s.pair.commitment &&
    k.domain == (if inbound k then s.inbound else s.outbound)) &&
  decide (x.supply ≤ x.locked ∧ x.locked ≤ x.balance)

def deposits (s : Scope) (h : History) := totals h s.keys (fun _ => true) .EthereumToMetis
def withdrawals (s : Scope) (h : History) := totals h s.keys (fun _ => true) .MetisToEthereum

/-- Directional outstanding amounts include cancelled but unpaid claims. -/
def liabilities (s : Scope) (h : History) (a : Accounts) : Nat :=
  a.principal.supply + (deposits s h).outstanding + (withdrawals s h).outstanding

def fees (s : Scope) (h : History) (d : Direction) : Nat :=
  (h.map fun e => if e.2 == .debit && e.1.domain.direction == d then s.fee e.1 else 0).sum

/-- Check actual token reserves separately from the locked counter. No
subtraction can truncate an overdraft. Native fees have separate ledgers. -/
def balances (s : Scope) (h : History) (a : Accounts) : Bool :=
  let x := s.start.principal
  let y := a.principal
  let d := deposits s h
  let w := withdrawals s h
  decide (y.locked + w.delivered + d.refunded = x.locked + d.principal ∧
          y.balance + w.delivered + d.refunded = x.balance + d.principal ∧
          y.supply + w.principal = x.supply + d.delivered + w.refunded ∧
          a.l1Fees = s.start.l1Fees + fees s h .EthereumToMetis ∧
          a.l2Fees = s.start.l2Fees + fees s h .MetisToEthereum)

/-- The bridge prepends effects. Only the new suffix in chronological
order is attributable to this atomic transaction. -/
def changes (prior post : History) : History :=
  (post.take (post.length - prior.length)).reverse

def matchesReceipt (s : Scope) (h : History) (batch : List Command) (r : Receipt) : Bool :=
  let out := bridge.run h batch
  r.ok == out.ok && r.pair == s.pair &&
    out.state.all (fun e => s.keys.contains e.1) &&
    r.entries.map Reading.line == (changes h out.state).map (expected s) &&
    r.entries.all Reading.accurate && balances s out.state r.accounts

def replay (s : Scope) (h : History) : List (List Command) → List (Option Receipt) → Bool
  | [], [] => true
  | batch :: tail, some r :: rest =>
    matchesReceipt s h batch r && replay s (bridge.run h batch).state tail rest
  | _, _ => false

/-- Missing observations, extra observations and discrepancies all fail closed. -/
def check (s : Scope) (batches : List (List Command)) (receipts : List (Option Receipt)) : Bool :=
  admissible s && replay s [] batches receipts

end Metis.ERC20.Principal
