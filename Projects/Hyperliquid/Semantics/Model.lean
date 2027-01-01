import Projects.Hyperliquid.Funding.Model

/-! An expression over a signed gross quantity. Decimal truncation is
toward zero. All semantic domains use mathematical integers. -/
namespace Hyperliquid.Semantics
open Funding

inductive Expr where
  | gross
  | neg (x : Expr)
  | truncate (places : Nat) (x : Expr)

def places : Nat := (toString denominator).length - 1
/-- The only payment expression consumed by all three generators. -/
def rule : Expr := .truncate places (.neg .gross)

def Expr.eval (g : Int) : Expr → Int
  | .gross => g
  | .neg x => -x.eval g
  | .truncate k x => (x.eval g).tdiv (10 ^ k)

theorem scale_exact : (10 : Int) ^ places = denominator := by decide +kernel

theorem toward_zero (x d : Int) (pos : 0 < d) :
    x.tdiv d = rounded .towardZero x d := by
  simp only [Int.tdiv_eq_ediv, Int.sign_eq_one_of_pos pos, Int.dvd_iff_emod_eq_zero]
  simp only [rounded]
  split <;> split <;> omega

theorem funding_payment (position : Int) (oracle : Nat) (rate : Int) :
    rule.eval (position * oracle * rate) = payment .towardZero position oracle rate := by
  simp only [rule, Expr.eval, scale_exact, payment, numerator, Int.neg_mul]
  exact toward_zero _ _ (by decide)

theorem exact_multiple (k : Int) : rule.eval (k * denominator) = -k := by
  simp only [rule, Expr.eval, scale_exact, Int.neg_tdiv, Int.mul_tdiv_cancel k
    (show denominator ≠ 0 by decide)]

/- SMT-LIB integer division is Euclidean for positive divisors. The lowerings
use absolute magnitude or a correction for negative inputs with a nonzero remainder. -/
inductive Smt where
  | input
  | neg (x : Smt)
  | div (x : Smt) (d : Nat)
  | negative (x yes no : Smt)
  | adjust (x : Smt) (d : Nat)

def Smt.eval (g : Int) : Smt → Int
  | .input => g
  | .neg x => -x.eval g
  | .div x d => x.eval g / d
  | .negative x a b => if x.eval g < 0 then a.eval g else b.eval g
  | .adjust x d =>
    let n := x.eval g
    if n < 0 ∧ n % d ≠ 0 then n / d + 1 else n / d

def Expr.lowerSmt (adjust : Bool) : Expr → Smt
  | .gross => .input
  | .neg x => .neg (x.lowerSmt adjust)
  | .truncate k x =>
    let n := x.lowerSmt adjust
    let d := 10 ^ k
    if adjust then .adjust n d else .negative n (.neg (.div (.neg n) d)) (.div n d)

theorem smt_correct (e : Expr) (adjust : Bool) (g : Int) :
    (e.lowerSmt adjust).eval g = e.eval g := by
  induction e with
  | gross => rfl
  | neg _ ih => simp only [Expr.lowerSmt, Smt.eval, Expr.eval, ih]
  | truncate k x ih =>
    cases adjust
    · simp only [Expr.lowerSmt, Bool.false_eq_true, ↓reduceIte, Smt.eval, ih,
        Expr.eval, Int.natCast_pow, show ((10 : Nat) : Int) = 10 by rfl]
      split
      · rw [← Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -x.eval g by omega), Int.neg_tdiv, Int.neg_neg]
      · exact (Int.tdiv_eq_ediv_of_nonneg (by omega)).symm
    · simp only [Expr.lowerSmt, ↓reduceIte, Smt.eval, ih, Expr.eval, Int.natCast_pow, show ((10 : Nat) : Int) = 10 by rfl]
      exact (toward_zero _ _ (Int.pow_pos (by decide))).symm

/- TLA+ numbers are represented by a sign bit and least significant digit
first. TLC never has to evaluate the gross amount or a large divisor. -/
abbrev Digits := List (Fin 10)

def magnitude : Digits → Nat
  | [] => 0
  | d :: ds => d.val + 10 * magnitude ds

def digits : Nat → Digits
  | 0 => []
  | n+1 => ⟨(n+1) % 10, by omega⟩ :: digits ((n+1) / 10)
termination_by n => n
decreasing_by omega

theorem magnitude_digits (n : Nat) : magnitude (digits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [digits, magnitude]
    | succ n =>
      rw [digits, magnitude, ih ((n+1)/10) (by omega)]
      exact Nat.mod_add_div _ _

theorem magnitude_drop (xs : Digits) (k : Nat) :
    magnitude (xs.drop k) = magnitude xs / 10^k := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_comm k 1, ← List.drop_drop, ih, Nat.pow_add, Nat.pow_one,
      ← Nat.div_div_eq_div_mul]
    cases xs with
    | nil => simp [magnitude]
    | cons x xs =>
      have h : magnitude (x :: xs) / 10 = magnitude xs := by
        rw [magnitude]
        omega
      rw [h]
      rfl

structure Signed where
  negative : Bool
  ds : Digits

def Signed.value (x : Signed) : Int :=
  if x.negative then -(magnitude x.ds : Int) else magnitude x.ds

def Signed.normalize (x : Signed) : Signed :=
  if x.ds.isEmpty then ⟨false, []⟩ else x

theorem normalize_value (x : Signed) : x.normalize.value = x.value := by
  rcases x with ⟨n, ds⟩
  cases ds <;> cases n <;> simp [Signed.normalize, Signed.value, magnitude]

def encode (x : Int) : Signed := ⟨decide (x < 0), digits x.natAbs⟩

theorem decode_encode (x : Int) : (encode x).value = x := by
  simp only [Signed.value, encode, magnitude_digits, decide_eq_true_eq]
  split <;> omega

inductive Tla where
  | input
  | flip (x : Tla)
  | drop (k : Nat) (x : Tla)

def Expr.lowerTla : Expr → Tla
  | .gross => .input
  | .neg x => .flip x.lowerTla
  | .truncate k x => .drop k x.lowerTla

def Tla.eval (g : Signed) : Tla → Signed
  | .input => g
  | .flip x => let n := x.eval g; ⟨!n.negative, n.ds⟩
  | .drop k x => let n := x.eval g; ⟨n.negative, n.ds.drop k⟩

theorem drop_correct (x : Signed) (k : Nat) :
    (Signed.mk x.negative (x.ds.drop k)).value = x.value.tdiv (10 ^ k) := by
  cases x with
  | mk neg ds =>
    cases neg <;> simp [Signed.value, magnitude_drop, Int.natCast_ediv]

theorem tla_correct (e : Expr) (x : Signed) :
    (e.lowerTla.eval x).value = e.eval x.value := by
  induction e with
  | gross => rfl
  | neg a ih =>
    simp only [Expr.lowerTla, Tla.eval, Expr.eval]
    rw [← ih]
    simp only [Signed.value]
    cases (a.lowerTla.eval x).negative <;> simp
  | truncate k a ih =>
    simp only [Expr.lowerTla, Tla.eval, Expr.eval, drop_correct, ih]

theorem agree (g : Int) :
    (rule.lowerTla.eval (encode g)).normalize.value = rule.eval g ∧
    (rule.lowerSmt false).eval g = rule.eval g ∧ (rule.lowerSmt true).eval g = rule.eval g := by
  rw [normalize_value, tla_correct, decode_encode, smt_correct, smt_correct]
  exact ⟨rfl, rfl, rfl⟩

theorem agree_payment (position : Int) (oracle : Nat) (rate : Int) :
    let g := position * oracle * rate
    let p := payment .towardZero position oracle rate
    (rule.lowerTla.eval (encode g)).normalize.value = p ∧
    (rule.lowerSmt false).eval g = p ∧ (rule.lowerSmt true).eval g = p := by
  dsimp only
  rw [← funding_payment]
  exact agree _

end Hyperliquid.Semantics
