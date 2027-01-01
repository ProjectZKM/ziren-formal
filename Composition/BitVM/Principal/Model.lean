import Std

/-! Principal accounting for a single peg-in and one posted withdrawal graph.
A stream is ordered oldest first. A unit is one satoshi or its pegBTC equivalent.
The chain, deployment and finalized ledger view are fixed outside the stream. -/
namespace Composition.BitVM.Principal

def fee (p : Nat) : Nat := 5000 + p * 50 / 10000
def reward (p : Nat) : Nat := 3000 + p * 30 / 10000
def token (sats : Nat) : Nat := sats * 10^10

/-- A trusted graph binding, supplied separately from observed movements.
The destination is the operator's BTC script, distinct from its EVM address. -/
structure Terms where
  instanceId : Nat
  graph : Nat
  pegin : Nat
  principal : Nat
  depositor : Nat
  operator : Nat
  script : Nat
  take : Nat

def Terms.valid (t : Terms) : Prop :=
  t.principal * 50 < 2^64 ∧ fee t.principal < t.principal

/-- A confirmed output and its input accounting. Only the first input is
    attributed to this peg-in. Other input values must be independently known. -/
structure Output where
  txid : Nat
  inputTx : Nat
  index : Nat
  destination : Nat
  value : Nat
  otherInputs : Nat
  miner : Nat
  anchor : Nat
  deriving DecidableEq

def Output.bound (t : Terms) (o : Output) : Bool :=
  o.txid == t.take && o.inputTx == t.pegin && o.index == 0 &&
  o.destination == t.script && o.anchor == 240 &&
  decide (o.miner + o.anchor ≤ o.otherInputs) &&
  o.value + o.miner + o.anchor == t.principal + o.otherInputs

inductive Kind where
  | deposit | issue | lock | refund | burn | release | payReward
  deriving DecidableEq, Repr

/-- The attempt key is the ordinal of the successful initialization, starting at one.
    Incoming deposit and issuance use zero. -/
structure Move where
  kind : Kind
  instanceId : Nat
  graph : Nat
  attempt : Nat
  beneficiary : Nat
  amount : Nat
  charge : Nat
  deriving DecidableEq, Repr

inductive Stage where
  | empty | funded
  | issued (canceled : Nat)
  | locked (canceled : Nat)
  | burned (canceled : Nat)
  | released (canceled : Nat)
  | rewarded (canceled : Nat)
  deriving DecidableEq, Repr

def Stage.canceled : Stage → Nat
  | .empty | .funded => 0
  | .issued n | .locked n | .burned n | .released n | .rewarded n => n

def Stage.next : Stage → Kind → Option Stage
  | .empty, .deposit => some .funded
  | .funded, .issue => some (.issued 0)
  | .issued n, .lock => some (.locked n)
  | .locked n, .refund => some (.issued (n+1))
  | .locked n, .burn => some (.burned n)
  | .burned n, .release => some (.released n)
  | .released n, .payReward => some (.rewarded n)
  | _, _ => none

/-- The debit/credit account is the funding operator for a lock, the recipient
    for credits, and zero for a burn. A deposit names the authorized output-zero txid. -/
def quote (t : Terms) (s : Stage) (k : Kind) : Move :=
  let common := Move.mk k t.instanceId t.graph
  let i := s.canceled + 1
  match k with
  | .deposit => common 0 t.pegin t.principal 0
  | .issue => common 0 t.depositor (t.principal - fee t.principal) (fee t.principal)
  | .lock | .refund => common i t.operator t.principal 0
  | .burn => common i 0 t.principal 0
  | .release => common i t.script t.principal 0
  | .payReward => common i t.operator (reward t.principal) 0

def step (t : Terms) (s : Stage) (m : Move) : Option Stage :=
  if m = quote t s m.kind then s.next m.kind else none

/-- Cumulative movements in satoshi units, including repeated escrow attempts. -/
structure Totals where
  deposited : Nat := 0
  minted : Nat := 0
  fees : Nat := 0
  escrowed : Nat := 0
  refunded : Nat := 0
  burned : Nat := 0
  released : Nat := 0
  rewards : Nat := 0
  deriving DecidableEq, Repr

def add (a : Totals) (m : Move) : Totals :=
  match m.kind with
  | .deposit => {a with deposited := a.deposited + m.amount}
  | .issue => {a with minted := a.minted + m.amount, fees := a.fees + m.charge}
  | .lock => {a with escrowed := a.escrowed + m.amount}
  | .refund => {a with refunded := a.refunded + m.amount}
  | .burn => {a with burned := a.burned + m.amount}
  | .release => {a with released := a.released + m.amount}
  | .payReward => {a with rewards := a.rewards + m.amount}

/-- Canonical account at a transaction boundary. -/
def account (p : Nat) : Stage → Totals
  | .empty => {}
  | .funded => {deposited := p}
  | .issued n => ⟨p, p - fee p, fee p, n*p, n*p, 0, 0, 0⟩
  | .locked n => ⟨p, p - fee p, fee p, (n+1)*p, n*p, 0, 0, 0⟩
  | .burned n => ⟨p, p - fee p, fee p, (n+1)*p, n*p, p, 0, 0⟩
  | .released n => ⟨p, p - fee p, fee p, (n+1)*p, n*p, p, p, 0⟩
  | .rewarded n => ⟨p, p - fee p, fee p, (n+1)*p, n*p, p, p, reward p⟩

def Totals.custody (a : Totals) := a.deposited - a.released
def Totals.issuanceDue (a : Totals) := a.deposited - (a.minted + a.fees)
def Totals.outstanding (a : Totals) := a.minted + a.fees - a.burned
def Totals.paymentDue (a : Totals) := a.burned - a.released
def Totals.locked (a : Totals) := a.escrowed - (a.refunded + a.burned)
def Totals.retainedFees (a : Totals) := a.fees - a.rewards

def Conserved (a : Totals) : Prop :=
  a.minted + a.fees ≤ a.deposited ∧ a.burned ≤ a.minted + a.fees ∧
  a.released ≤ a.burned ∧ a.refunded + a.burned ≤ a.escrowed ∧ a.rewards ≤ a.fees ∧
  a.custody = a.issuanceDue + a.outstanding + a.paymentDue ∧
  a.escrowed = a.refunded + a.burned + a.locked ∧
  a.fees = a.rewards + a.retainedFees

def Stage.paid : Stage → Bool
  | .released _ | .rewarded _ => true
  | _ => false

inductive Verdict where
  | matched | mismatch | unknown
  deriving DecidableEq, Repr

/-- The external verifier must supply authenticated, complete evidence for
    this prefix. A normalized output alone cannot establish confirmation. -/
def compare (t : Terms) (evidence : Bool) (o : Option Output) (xs : List Move) : Verdict :=
  if !evidence then .unknown
  else if t.principal * 50 ≥ 2^64 ∨ t.principal ≤ fee t.principal then .mismatch
  else match xs.foldlM (step t) .empty with
    | none => .mismatch
    | some s => match s.paid, o with
      | false, none => .matched
      | true, some output => if output.bound t then .matched else .mismatch
      | _, _ => .unknown

end Composition.BitVM.Principal
