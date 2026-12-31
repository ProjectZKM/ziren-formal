/- Storage-level semantics for every state-changing entry of StakeManagement.
Arithmetic is checked uint256. The stake token is an external state machine. -/
namespace Stake.Lifecycle

inductive Map where
  | stakes | lockedStakes | addressToPubkey | pubkeyToAddress

inductive Slot where
  | stakeToken | gatewayAddress

inductive Arg where
  | operator | amount | stakeToken | gatewayAddress | pubkey | pubkeyPrefix

/-- Contract storage. Addresses, keys and amounts are natural numbers. -/
structure Storage where
  initialized : Bool
  stakeToken : Nat
  gatewayAddress : Nat
  stakes : Nat → Nat
  lockedStakes : Nat → Nat
  addressToPubkey : Nat → Nat
  pubkeyToAddress : Nat → Nat

/-- The proxy storage before its constructor calls `initialize`. -/
def Storage.blank : Storage :=
  ⟨false, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

def update (f : Nat → Nat) (key value : Nat) : Nat → Nat :=
  fun k => if k = key then value else f k

def Storage.read (s : Storage) : Map → Nat → Nat
  | .stakes => s.stakes
  | .lockedStakes => s.lockedStakes
  | .addressToPubkey => s.addressToPubkey
  | .pubkeyToAddress => s.pubkeyToAddress

def Storage.write (s : Storage) (m : Map) (key value : Nat) : Storage :=
  match m with
  | .stakes => { s with stakes := update s.stakes key value }
  | .lockedStakes => { s with lockedStakes := update s.lockedStakes key value }
  | .addressToPubkey => { s with addressToPubkey := update s.addressToPubkey key value }
  | .pubkeyToAddress => { s with pubkeyToAddress := update s.pubkeyToAddress key value }

def Storage.slot (s : Storage) : Slot → Nat
  | .stakeToken => s.stakeToken
  | .gatewayAddress => s.gatewayAddress

def Storage.assign (s : Storage) (r : Slot) (value : Nat) : Storage :=
  match r with
  | .stakeToken => { s with stakeToken := value }
  | .gatewayAddress => { s with gatewayAddress := value }

/-- `signed` is the outcome of the library signature check on the digest for
this sender, the submitted key and the submitted signature. -/
structure Call where
  sender : Nat
  arg : Arg → Nat
  signed : Bool

/-- External token contracts over an arbitrary state. The first argument of
each operation is the token address and the second is its caller. None covers
a revert and a returned `false`, which the callers treat alike. The type gives
the token no access to the contract storage, so it excludes reentrancy. -/
structure Token (σ : Type) where
  transfer (token caller to amount : Nat) : σ → Option σ
  transferFrom (token caller src dst amount : Nat) : σ → Option σ
  balance (token account : Nat) : σ → Nat

structure World (σ : Type) where
  storage : Storage
  tokens : σ

inductive Expr where
  | lit (n : Nat) | sender | self | temp
  | arg (a : Arg) | slot (r : Slot)
  | read (m : Map) (key : Expr)
  | add (a b : Expr) | sub (a b : Expr)

inductive Cond where
  | eq (a b : Expr) | ne (a b : Expr) | ge (a b : Expr) | gt (a b : Expr)
  | or (a b : Cond)

inductive Code where
  | done
  | initializer (rest : Code)
  | require (test : Cond) (rest : Code)
  | branch (test : Cond) (yes no rest : Code)
  | bind (value : Expr) (rest : Code)
  | write (m : Map) (key value : Expr) (rest : Code)
  | assign (r : Slot) (value : Expr) (rest : Code)
  | transfer (to amount : Expr) (rest : Code)
  | transferFrom (src dst amount : Expr) (rest : Code)
  | verifySignature (rest : Code)

/-- None is an arithmetic exception. -/
def Expr.eval (self : Nat) (x : Call) (s : Storage) (temp : Nat) : Expr → Option Nat
  | .lit n => some n
  | .sender => some x.sender
  | .self => some self
  | .temp => some temp
  | .arg a => some (x.arg a)
  | .slot r => some (s.slot r)
  | .read m key => do
    let k ← key.eval self x s temp
    some (s.read m k)
  | .add a b => do
    let l ← a.eval self x s temp
    let r ← b.eval self x s temp
    if l + r < 2^256 then some (l + r) else none
  | .sub a b => do
    let l ← a.eval self x s temp
    let r ← b.eval self x s temp
    if r ≤ l then some (l - r) else none

def Cond.eval (self : Nat) (x : Call) (s : Storage) (temp : Nat) : Cond → Option Bool
  | .eq a b => do
    let l ← a.eval self x s temp
    let r ← b.eval self x s temp
    some (decide (l = r))
  | .ne a b => do
    let l ← a.eval self x s temp
    let r ← b.eval self x s temp
    some (decide (l ≠ r))
  | .ge a b => do
    let l ← a.eval self x s temp
    let r ← b.eval self x s temp
    some (decide (r ≤ l))
  | .gt a b => do
    let l ← a.eval self x s temp
    let r ← b.eval self x s temp
    some (decide (r < l))
  | .or a b => do
    if ← a.eval self x s temp then some true else b.eval self x s temp

/-- The state carries one local word. None denotes revert. -/
def Code.run {σ : Type} (self : Nat) (T : Token σ) (x : Call) :
    Code → Nat × World σ → Option (Nat × World σ)
  | .done, z => some z
  | .initializer rest, (t, w) =>
    if w.storage.initialized then none
    else rest.run self T x (t, { w with storage := { w.storage with initialized := true } })
  | .require test rest, (t, w) => do
    if ← test.eval self x w.storage t then rest.run self T x (t, w) else none
  | .branch test yes no rest, (t, w) => do
    let z ← if ← test.eval self x w.storage t then yes.run self T x (t, w)
      else no.run self T x (t, w)
    rest.run self T x z
  | .bind value rest, (t, w) => do
    let v ← value.eval self x w.storage t
    rest.run self T x (v, w)
  | .write m key value rest, (t, w) => do
    let v ← value.eval self x w.storage t
    let k ← key.eval self x w.storage t
    rest.run self T x (t, { w with storage := w.storage.write m k v })
  | .assign r value rest, (t, w) => do
    let v ← value.eval self x w.storage t
    rest.run self T x (t, { w with storage := w.storage.assign r v })
  | .transfer to amount rest, (t, w) => do
    let r ← to.eval self x w.storage t
    let a ← amount.eval self x w.storage t
    let e ← T.transfer w.storage.stakeToken self r a w.tokens
    rest.run self T x (t, { w with tokens := e })
  | .transferFrom src dst amount rest, (t, w) => do
    let p ← src.eval self x w.storage t
    let q ← dst.eval self x w.storage t
    let a ← amount.eval self x w.storage t
    let e ← T.transferFrom w.storage.stakeToken self p q a w.tokens
    rest.run self T x (t, { w with tokens := e })
  | .verifySignature rest, z =>
    if x.signed then rest.run self T x z else none

/-- The world after a successful call. None denotes revert. -/
def Code.exec {σ : Type} (c : Code) (self : Nat) (T : Token σ) (x : Call) (w : World σ) :
    Option (World σ) :=
  (c.run self T x (0, w)).map Prod.snd

/-- A reverted call leaves the storage and the token state intact. -/
def Code.after {σ : Type} (c : Code) (self : Nat) (T : Token σ) (x : Call) (w : World σ) :
    World σ :=
  (c.exec self T x w).getD w

end Stake.Lifecycle
