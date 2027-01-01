import Composition.Metis.ERC20.Examples
import Lib.Simulation

/-! Single-message interleavings on a prepared Standard ERC20 route. -/
namespace Metis.ERC20.Settlement
open Examples Lib.Simulation

inductive Attempt
  | strict | nonStrict | cancel | refund
  deriving DecidableEq, Repr

def actions : List Attempt := [.strict, .nonStrict, .cancel, .refund, .refund]
def schedules : List (List Attempt) := distinctSchedules actions
def retries : List Attempt := [.refund, .refund]

def deliveryRoot (k : Key) : Opening :=
  match k.domain.direction with
  | .EthereumToMetis => applied k
  | .MetisToEthereum => accepted k

def hasCancellation (k : Key) (h : History) : Bool := (localLog k h).contains (.cancel 2)

/-- The fixture makes a recipient-cancellation opening available immediately
after cancellation. Its availability is unaffected by a later refund. -/
def refundSlot (k : Key) (h : History) : Opening :=
  let opening := match k.domain.direction with
    | .EthereumToMetis => accepted k
    | .MetisToEthereum => applied k
  {opening with verified := hasCancellation k h}

def prepare (k : Key) (h : History) : Attempt → Action
  | .strict => execute (deliveryRoot k) true
  | .nonStrict => execute (deliveryRoot k) false
  | .cancel => .cancelAsset (deliveryRoot k) ⟨.Prepared, 0⟩ false k.asset.recipient
  | .refund => .refundAsset (refundSlot k h) 2 ⟨.Enabled, 0⟩ true

/-- The adapter chooses the opening at transaction entry. The existing
bridge transition decides every result and commits its principal effect. -/
def machine (k : Key) : Lib.Execution.Model History Attempt :=
  ⟨fun h a => bridge.commit h (k, prepare k h a)⟩

def transaction : Lib.Execution.View History Attempt Attempt Bool :=
  ⟨fun a => [a], fun _ r => r.ok⟩

def start (k : Key) := bridge.run [] [(k, .send true)]

def amounts (k : Key) (h : History) : Totals :=
  totals h [k] (fun _ => true) k.domain.direction

def safe (k : Key) (h : History) : Bool :=
  let t := amounts k h
  t.principal == t.delivered + t.refunded + t.outstanding &&
    decide (h.countP (delivered k) + h.countP (refunded k) ≤ 1)

abbrev Replay := Report History Attempt Bool

def run (k : Key) (xs : List Attempt) : Replay :=
  replay (machine k) transaction (start k).state xs

def retry (k : Key) (r : Replay) : Replay := resume (machine k) transaction r retries

/-- Successful skips leave the event history exactly unchanged. A new
cancellation changes history even when it has no immediate token payout. -/
def noChange (s : History) : List (Frame History Attempt Bool) → Nat
  | [] => 0
  | f :: fs => (f.ok && f.state == s).toNat + noChange f.state fs

structure Tally where
  postStates : Nat
  delivered : Nat
  refunded : Nat
  pending : Nat
  unchangedSuccesses : Nat
  deriving Repr, DecidableEq

def tally (k : Key) (xs : List Replay) : Tally :=
  let terminal := fun (r : Replay) => (localLog k r.final).head?
  ⟨(xs.map (·.frames.length)).sum,
    xs.countP (fun r => terminal r == some .deliver),
    xs.countP (fun r => terminal r == some (.refund 2)),
    xs.countP (fun r => terminal r == some (.cancel 2)),
    (xs.map (fun r => noChange (start k).state r.frames)).sum⟩

def baseline (k : Key) := schedules.map (run k)

def resumed (k : Key) := (baseline k).map (retry k)

end Metis.ERC20.Settlement
