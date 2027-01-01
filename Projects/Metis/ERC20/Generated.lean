/- Generated from the Solidity AST and the bridge protocol. See extract.py. -/
namespace Metis.ERC20

inductive Direction where
  | EthereumToMetis | MetisToEthereum
  deriving DecidableEq, Repr

inductive ResultCode where
  | None | Succeeded | CancelledByRecipient | CancelledByRetirement | Disabled
  deriving DecidableEq, Repr

inductive DebitStatus where
  | None | Recorded | Refunded
  deriving DecidableEq, Repr

inductive SendStatus where
  | Disabled | Enabled | Closed | Paused
  deriving DecidableEq, Repr

inductive ReceiveStatus where
  | Unprepared | Prepared | Retired
  deriving DecidableEq, Repr

inductive Payout where
  | Delivery | Refund
  deriving DecidableEq, Repr

structure SourceDomain where
  sourceChainId : Nat
  sourceNetworkInstanceId : Nat
  targetChainId : Nat
  targetNetworkInstanceId : Nat
  outboxInstanceId : Nat
  bridgeVersion : Nat
  direction : Direction
  deriving DecidableEq, Repr

structure AssetTransfer where
  mappingCommitment : Nat
  amount : Nat
  recipient : Nat
  refundRecipient : Nat
  deriving DecidableEq, Repr

structure SendRoute where
  status : SendStatus
  cutoff : Nat
  deriving DecidableEq, Repr

structure ReceiveRoute where
  status : ReceiveStatus
  cutoff : Nat
  deriving DecidableEq, Repr

def pending (code : ResultCode) : Bool :=
  ((code == ResultCode.None) || (code == ResultCode.Disabled))

def blocked (paused : Bool) (code : ResultCode) : Bool :=
  (paused || (code == ResultCode.Disabled))

def routeOK (route : ReceiveRoute) (nonce : Nat) : Bool :=
  ((route.status == ReceiveStatus.Prepared) || ((route.status == ReceiveStatus.Retired) && (decide (nonce < route.cutoff))))

def cancelOK (word nonce : Nat) (status : SendStatus) (cutoff : Nat) : Bool :=
  (word == 2) ||
  (((status == SendStatus.Closed) && (decide (nonce < cutoff))) && (word == ((cutoff <<< 8) ||| 3)))

def validPayees (t : AssetTransfer) : Bool :=
  (((t.amount != 0) && (t.recipient != 0)) && (t.refundRecipient != 0))

def payee (purpose : Payout) (t : AssetTransfer) : Nat :=
  if (purpose == Payout.Delivery) then t.recipient else t.refundRecipient

inductive Anchor where
  | Applied | Accepted
  deriving DecidableEq, Repr

def deliveryAnchor : Direction → Anchor
  | .MetisToEthereum => .Accepted
  | .EthereumToMetis => .Applied

def refundAnchor : Direction → Anchor
  | .EthereumToMetis => .Accepted
  | .MetisToEthereum => .Applied

def fixtureAmount : Nat := 30

end Metis.ERC20
