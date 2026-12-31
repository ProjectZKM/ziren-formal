import Composition.BitVM.Disprove.Domain

/-! Storage projection of the Gateway. It keeps both status maps, the fields that
tie a graph and a withdrawal to a peg-in, and a log of token movements and final
outcomes. Guards on other data are omitted, which only admits more calls. -/
namespace Composition.BitVM.Machine

inductive PeginStatus where
  | none | pending | withdrawable | processing | locked | claimed | discarded
  deriving DecidableEq, Repr

inductive WithdrawStatus where
  | none | processing | initialized | canceled | complete | disproved
  deriving DecidableEq, Repr

structure Pegin (α : Type) where
  status : PeginStatus
  txid : α

structure Withdrawal (ι α : Type) where
  status : WithdrawStatus
  txid : α
  inst : ι

/-- Peg-in amounts are not projected. A `settled` event stands for the operator
reward and names the posted field that identified the Take transaction. -/
inductive Event (ι γ : Type) where
  | minted (i : ι)
  | escrowed (i : ι) (g : γ)
  | refunded (i : ι) (g : γ)
  | burned (i : ι) (g : γ)
  | settled (i : ι) (g : γ) (path : Field)
  | disproved (g : γ) (kind : Disprove.Kind)

structure State (ι γ α : Type) where
  pegin : ι → Pegin α
  graph : γ → Disprove.Data α
  withdraw : γ → Withdrawal ι α
  log : List (Event ι γ)

/-- The peg-in is selected by the instance argument or by the withdrawal. -/
inductive Site where
  | argument | stored

/-- The record whose peg-in identifier the posted graph must match. -/
inductive Owner where
  | pegin | withdrawal

inductive Op where
  | peginIs (site : Site) (s : PeginStatus)
  | withdrawIn (allowed : List WithdrawStatus)
  | instanceParsed | graphUnposted | graphOnPegin
  | graphBound (owner : Owner)
  | txidIs (key : Field)
  | verified
  | setPegin (site : Site) (s : PeginStatus)
  | setWithdraw (s : WithdrawStatus)
  | setPeginTxid | setGraph | setInstance | setWithdrawTxid
  | mint | escrow | refund | burn

/-- State-changing entries other than the three that settle a withdrawal. -/
inductive Entry where
  | postPeginRequest | answerPeginRequest | postPeginData | postGraphData
  | initWithdraw | committeeCancelWithdraw | proceedWithdraw | unlockOperatorStake

/-- Arguments of one call. An entry ignores those that it does not take. -/
structure Args (ι γ α : Type) where
  inst : ι
  graph : γ
  data : Disprove.Data α
  raw : Raw

variable {ι γ α : Type} [DecidableEq ι] [DecidableEq γ]

def put {κ β : Type} [DecidableEq κ] (f : κ → β) (k : κ) (b : β) : κ → β :=
  fun x => if x = k then b else f x

/-- Interpretation of external data. `owner` is the instance that `_parsePegin`
reads from a peg-in transaction and `accepted` holds for the identifiers with an
inclusion proof that the light client accepts in some call. -/
structure World (ι α : Type) where
  digest : List UInt8 → α
  parse : List UInt8 → Option (List (α × Nat))
  owner : Raw → Option ι
  accepted : α → Prop
  zero : α
  unused : ι

def State.site (s : State ι γ α) (a : Args ι γ α) : Site → ι
  | .argument => a.inst
  | .stored => (s.withdraw a.graph).inst

def World.txid (W : World ι α) (r : Raw) : α := W.digest (packed.flatMap r.part)

def Op.allow (W : World ι α) (a : Args ι γ α) (s : State ι γ α) : Op → Prop
  | .peginIs site st => (s.pegin (s.site a site)).status = st
  | .withdrawIn allowed => (s.withdraw a.graph).status ∈ allowed
  | .instanceParsed => W.owner a.raw = some a.inst
  | .graphUnposted => (s.graph a.graph).field .peginTxid = W.zero
  | .graphOnPegin => a.data.field .peginTxid = (s.pegin a.inst).txid
  | .graphBound owner => (s.graph a.graph).field .peginTxid ≠ W.zero ∧
      (s.graph a.graph).field .peginTxid = match owner with
        | .pegin => (s.pegin a.inst).txid
        | .withdrawal => (s.withdraw a.graph).txid
  | .txidIs key => W.txid a.raw = (s.graph a.graph).field key
  | .verified => W.accepted (W.txid a.raw)
  | _ => True

def State.setPegin (s : State ι γ α) (i : ι) (p : Pegin α) : State ι γ α :=
  { s with pegin := put s.pegin i p }

def State.setWithdraw (s : State ι γ α) (g : γ) (w : Withdrawal ι α) : State ι γ α :=
  { s with withdraw := put s.withdraw g w }

def State.emit (s : State ι γ α) (e : Event ι γ) : State ι γ α := { s with log := e :: s.log }

def Op.apply (W : World ι α) (a : Args ι γ α) (s : State ι γ α) : Op → State ι γ α
  | .setPegin site st => s.setPegin (s.site a site) ⟨st, (s.pegin (s.site a site)).txid⟩
  | .setWithdraw st =>
    s.setWithdraw a.graph ⟨st, (s.withdraw a.graph).txid, (s.withdraw a.graph).inst⟩
  | .setPeginTxid => s.setPegin a.inst ⟨(s.pegin a.inst).status, W.txid a.raw⟩
  | .setGraph => { s with graph := put s.graph a.graph a.data }
  | .setInstance =>
    s.setWithdraw a.graph ⟨(s.withdraw a.graph).status, (s.withdraw a.graph).txid, a.inst⟩
  | .setWithdrawTxid =>
    s.setWithdraw a.graph
      ⟨(s.withdraw a.graph).status, (s.pegin a.inst).txid, (s.withdraw a.graph).inst⟩
  | .mint => s.emit (.minted a.inst)
  | .escrow => s.emit (.escrowed a.inst a.graph)
  | .refund => s.emit (.refunded (s.withdraw a.graph).inst a.graph)
  | .burn => s.emit (.burned (s.withdraw a.graph).inst a.graph)
  | _ => s

/-- A failed guard reverts the call, so only complete runs change the state. -/
def exec (W : World ι α) (a : Args ι γ α) (out : State ι γ α) : List Op → State ι γ α → Prop
  | [], s => out = s
  | op :: ops, s => op.allow W a s ∧ exec W a out ops (op.apply W a s)

end Composition.BitVM.Machine
