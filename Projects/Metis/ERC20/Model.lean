import Projects.Metis.ERC20.Generated
import Lib.Execution

/-! Projection onto one standard token pair. The key is the decoded message-ID
preimage with message type fixed to AssetTransfer. The caller supplies verified
openings and the success of external operations. -/
namespace Metis.ERC20

structure Key where
  domain : SourceDomain
  nonce : Nat
  sender : Nat
  asset : AssetTransfer
  deriving DecidableEq, Repr

/-- A retained origin or a settlement record together with its requested identity. -/
inductive Proof
  | applied (origin retained network : Nat)
  | accepted (height expected consensusHeight recordID : Nat)
  deriving DecidableEq, Repr

def Proof.matches (side : Anchor) (network : Nat) : Proof → Bool
  | .applied wanted retained net => side == .Applied && wanted == retained && net == network
  | .accepted h expected height actual =>
      side == .Accepted && h != 0 && h == height && expected == actual

/-- A successful opening includes canonical decoding, membership or a result
slot at this key, deployment and finality. Those checks are external. -/
structure Opening where
  key : Key
  proof : Proof
  verified : Bool

def Opening.valid (o : Opening) (k : Key) (refund : Bool) : Bool :=
  let d := k.domain
  let side := if refund then refundAnchor d.direction else deliveryAnchor d.direction
  let network := if refund then d.targetNetworkInstanceId else d.sourceNetworkInstanceId
  o.verified && o.key == k && o.proof.matches side network

inductive Effect
  | debit
  | deliver
  | cancel (word : Nat)
  | refund (word : Nat)
  deriving DecidableEq, Repr

abbrev Event := Key × Effect
abbrev History := List Event

/-- Newest first. An entry represents a committed principal effect or cancellation. -/
def localLog (k : Key) : History → List Effect
  | [] => []
  | (id, e) :: rest => if id = k then e :: localLog k rest else localLog k rest

inductive Action
  | send (admittedAndCollected : Bool)
  | execute (root : Opening) (route : ReceiveRoute) (paused disabled strict paid : Bool)
  | cancelAsset (root : Opening) (route : ReceiveRoute) (disabled : Bool) (caller : Nat)
  | refundAsset (slot : Opening) (word : Nat) (route : SendRoute) (dispatcherAndPaid : Bool)

abbrev Command := Key × Action

def retiredWord (cutoff : Nat) : Nat := (cutoff <<< 8) ||| 3

/-- Reconstruct the destination status. Only a nonterminal result can be
disabled. A source refund leaves its remote cancellation code unchanged. -/
def resultAt (disabled : Bool) : Option Effect → ResultCode
  | none | some .debit => if disabled then .Disabled else .None
  | some .deliver => .Succeeded
  | some (.cancel w) | some (.refund w) =>
      if w == 2 then .CancelledByRecipient else .CancelledByRetirement

def pendingAt (latest : Option Effect) (disabled : Bool) : Bool :=
  latest.isSome && pending (resultAt disabled latest)

/-- Delivery and cancellation leave the source debit recorded. -/
def debitAt : Option Effect → DebitStatus
  | none => .None
  | some (.refund _) => .Refunded
  | _ => .Recorded

/-- Relate an authenticated remote slot to the observed history. A pending
message may have either administrative setting. A refund leaves the remote
cancellation word intact. -/
def slotAgrees (w : Nat) : Option Effect → Bool
  | none | some .debit => w == 0 || w == 4
  | some .deliver => w == 1
  | some (.cancel value) | some (.refund value) => w == value

def consumable (latest : Option Effect) (w nonce : Nat) (r : SendRoute) : Bool :=
  debitAt latest == .Recorded && slotAgrees w latest && cancelOK w nonce r.status r.cutoff

def skipped (strict : Bool) : Option (Option Effect) := if strict then none else some none

/-- Single-message projection of executeMessages, cancelAsset and refundAsset.
Failure aborts the enclosing transaction. A non-strict skip may still cancel
a retired message. Remote result openings must agree with the prior cancellation. -/
def decideEffect (k : Key) (latest : Option Effect) : Action → Option (Option Effect)
  | .send ok =>
      if ok && latest.isNone && validPayees k.asset && k.asset.mappingCommitment != 0 &&
          k.sender != 0 && k.domain.bridgeVersion == 1 && decide (k.nonce < 2^64 - 1) then
        some (some .debit)
      else none
  | .execute root r paused disabled strict paid =>
      if !root.valid k false || !routeOK r k.nonce || latest.isNone then none
      else if !pendingAt latest disabled then skipped strict
      else if r.status == .Retired then
        if strict then none else some (some (.cancel (retiredWord r.cutoff)))
      else if blocked paused (resultAt disabled latest) then skipped strict
      else if paid then some (some .deliver) else none
  | .cancelAsset root r disabled caller =>
      if !(root.valid k false && routeOK r k.nonce && pendingAt latest disabled) then none
      else if r.status == .Retired then some (some (.cancel (retiredWord r.cutoff)))
      else if caller == k.asset.recipient then some (some (.cancel 2)) else none
  | .refundAsset slot word r ok =>
      if slot.valid k true && consumable latest word k.nonce r && ok
      then some (some (.refund word)) else none

def bridge : Lib.Execution.Model History Command where
  commit h c := do
    let outcome ← decideEffect c.1 (localLog c.1 h).head? c.2
    return match outcome with
      | none => h
      | some effect => (c.1, effect) :: h

def view : Lib.Execution.View History Command (List Command) Bool := ⟨id, fun _ out => out.ok⟩

end Metis.ERC20
