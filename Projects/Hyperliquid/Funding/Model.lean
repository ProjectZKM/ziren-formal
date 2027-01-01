/-! Hyperliquid's standard BTC perpetual. Signed size in 10⁻⁵ BTC, oracle
    price in micro-USDT per BTC and account delta in micro-USDC. An integer
    rate denotes a decimal fraction multiplied by 10¹⁸. These working scales
    and rounding policies are explicit replay assumptions. -/
namespace Hyperliquid.Funding

def lotScale : Int := 10 ^ 5
def priceScale : Int := 10 ^ 6
def rateScale : Int := 10 ^ 18
def denominator : Int := lotScale * rateScale

def interest8 : Int := rateScale / 10000
def dampener : Int := 5 * rateScale / 10000
def cap : Int := rateScale / 200

inductive Rounding | floor | ceil | towardZero | nearestAway
  deriving DecidableEq, Repr

/-- Positive denominator. Lean integer division rounds down. On a tie the
    nearestAway policy selects the integer farther from zero. -/
def rounded (mode : Rounding) (n d : Int) : Int :=
  let q := n / d
  let r := n % d
  match mode with
  | .floor => q
  | .ceil => if r = 0 then q else q + 1
  | .towardZero => if n < 0 ∧ r ≠ 0 then q + 1 else q
  | .nearestAway => if 2 * r > d ∨ (2 * r = d ∧ 0 ≤ n) then q + 1 else q

def clip (bound x : Int) : Int := max (-bound) (min bound x)

/-- Eight-hour rate from the average premium, before the hourly cap. -/
def rate8 (premium : Int) : Int :=
  premium + clip dampener (interest8 - premium)

/-- The cap applies to the hourly amount. The clamp is scaled by eight so
    that the fractional rate is rounded only after the clamp. -/
def hourlyRate (mode : Rounding) (premium : Int) : Int :=
  rounded mode (clip (8 * cap) (rate8 premium)) 8

structure Prices where
  oracle : Nat
  impactBid : Nat
  impactAsk : Nat
  deriving DecidableEq, Repr

def impactDifference (x : Prices) : Int :=
  ((x.impactBid - x.oracle : Nat) : Int) - ((x.oracle - x.impactAsk : Nat) : Int)

/-- The bid and ask are supplied impact prices for 20,000 USDC of BTC. -/
def sample (mode : Rounding) (x : Prices) : Option Int :=
  if x.oracle = 0 then none
  else some (rounded mode (impactDifference x * rateScale) x.oracle)

def hourMs : Nat := 3600000
def sampleMs : Nat := 5000
def samplesPerHour : Nat := hourMs / sampleMs

/-- This optional reconstruction assumes one complete hour of equally
    spaced observations. No policy for imputing missing samples is inferred. -/
def fromSamples (mode : Rounding) (xs : List Prices) : Option Int := do
  if xs.length ≠ samplesPerHour then none else
    let ps ← xs.mapM (sample mode)
    let avg := rounded mode ps.sum samplesPerHour
    return hourlyRate mode avg

/-- A positive position is long. A positive result credits the account.
    The supplied rate is already hourly, including when read from funding history. -/
def numerator (position : Int) (oracle : Nat) (rate : Int) : Int :=
  -position * oracle * rate

def payment (mode : Rounding) (position : Int) (oracle : Nat) (rate : Int) : Int :=
  rounded mode (numerator position oracle rate) denominator

/-- Count UTC-aligned logical boundaries in (lastMs, nowMs]. A later API
    observation time can be distinct from the logical settlement boundary. -/
def due (lastMs nowMs : Nat) : Nat := nowMs / hourMs - lastMs / hourMs

def nextBoundary (lastMs : Nat) : Nat := (lastMs / hourMs + 1) * hourMs

structure Account where
  lastMs : Nat
  balance : Int
  deriving DecidableEq, Repr

structure Snapshot where
  boundary : Nat
  position : Int
  oracle : Nat
  mark : Nat
  rate : Int
  deriving DecidableEq, Repr

def valid (lastMs : Nat) (x : Snapshot) : Bool :=
  decide (x.boundary = nextBoundary lastMs ∧ 0 < x.oracle ∧ -cap ≤ x.rate ∧ x.rate ≤ cap)

/-- Accept a single hourly observation or a clock advance within an hour.
    Gaps need one independent observation per crossed hour. Reject malformed
    input without fabricating a zero payment or reusing the latest price. -/
def advance (mode : Rounding) (s : Account) (nowMs : Nat) (x : Option Snapshot) : Option Account :=
  if nowMs < s.lastMs then none else
  match x with
  | none => if due s.lastMs nowMs = 0 then some {s with lastMs := nowMs} else none
  | some obs =>
    if due s.lastMs nowMs = 1 ∧ valid s.lastMs obs then
      some ⟨nowMs, s.balance + payment mode obs.position obs.oracle obs.rate⟩
    else none

end Hyperliquid.Funding
