import Lib.SmtCodec

/-! Executable interpretation of generated SMT queries. Evaluation is partial.
Only a successful evaluation of all assertions to true counts as a witness. -/
namespace Lib.SmtCodec

inductive Value where
  | num (n : Int)
  | flag (b : Bool)
  deriving Repr, DecidableEq

open Value

abbrev Env := String → List Value → Option Value
abbrev Valuation := String → Int

def numeral (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldlM (fun n c => if '0' ≤ c && c ≤ '9' then some (10 * n + (c.toNat - 48))
    else none) 0

def builtin : Env
  | "true", [] => some (flag true)
  | "false", [] => some (flag false)
  | "not", [flag b] => some (flag (!b))
  | "and", flag b :: rest => rest.foldlM (fun v w => match v, w with
      | flag x, flag y => some (flag (x && y))
      | _, _ => none) (flag b)
  | "or", flag b :: rest => rest.foldlM (fun v w => match v, w with
      | flag x, flag y => some (flag (x || y))
      | _, _ => none) (flag b)
  | "xor", [flag x, flag y] => some (flag (x != y))
  | "=>", [flag x, flag y] => some (flag (!x || y))
  | "ite", [flag b, num x, num y] => some (num (if b then x else y))
  | "ite", [flag b, flag x, flag y] => some (flag (if b then x else y))
  | "=", [num x, num y] => some (flag (decide (x = y)))
  | "=", [flag x, flag y] => some (flag (x == y))
  | "distinct", [num x, num y] => some (flag (decide (x ≠ y)))
  | "distinct", [flag x, flag y] => some (flag (x != y))
  | "<", [num x, num y] => some (flag (decide (x < y)))
  | ">", [num x, num y] => some (flag (decide (x > y)))
  | "<=", [num x, num y] => some (flag (decide (x ≤ y)))
  | ">=", [num x, num y] => some (flag (decide (x ≥ y)))
  | "-", [num n] => some (num (-n))
  | "+", num x :: num y :: rest => rest.foldlM (fun v w => match v, w with
      | num a, num b => some (num (a+b))
      | _, _ => none) (num (x+y))
  | "-", num x :: num y :: rest => rest.foldlM (fun v w => match v, w with
      | num a, num b => some (num (a-b))
      | _, _ => none) (num (x-y))
  | "*", [num x, num y] => some (num (x*y))
  | "div", [num x, num y] => if y > 0 then some (num (x/y)) else none
  | "mod", [num x, num y] => if y > 0 then some (num (x%y)) else none
  | n, [] => (numeral n.toList).map (fun k => num k)
  | _, _ => none

def assign (env : Env) (x : List Char) (v : Value) : Env :=
  fun sym args => if sym == String.ofList x then
    if args.isEmpty then some v else none
  else env sym args

def eval : Nat → Env → Form → Option Value
  | 0, _, _ => none
  | k+1, env, .group (.atom name :: args) => do
    if name == "let".toList then
      let [.group [.group [.atom x, v]], body] := args | none
      let a ← eval k env v
      eval k (assign env x a) body
    else
      env (String.ofList name) (← args.mapM (eval k env))
  | _+1, env, .atom name => env (String.ofList name) []
  | _, _, _ => none

def params : Env → List Form → List Value → Option Env
  | env, [], [] => some env
  | env, .group [.atom x, .atom s] :: ps, num i :: vs =>
    if s == "Int".toList then params (assign env x (num i)) ps vs else none
  | _, _, _ => none

def execute (fuel : Nat) (inputs : Valuation) (state : Env × Bool)
    (cmd : Command) : Option (Env × Bool) := do
  let (env, ok) := state
  match cmd with
  | .input n =>
    let val := inputs (String.ofList n)
    return (assign env n (num val), ok)
  | .define n ps ty body =>
    let next : Env := fun f args => do
      if f != String.ofList n then env f args
      else
        let v ← eval fuel (← params env ps args) body
        match v with
        | num _ => if ty == "Int".toList then some v else none
        | flag _ => if ty == "Bool".toList then some v else none
    return (next, ok)
  | .check b =>
    let .flag value ← eval fuel env b | none
    return (env, ok && value)

def holds (fuel : Nat) (inputs : Valuation) (cs : List Command) : Option Bool :=
  (cs.foldlM (execute fuel inputs) (builtin, true)).map Prod.snd

def models (fuel : Nat) (inputs : Valuation) (s : List Char) : Prop :=
  ((read s).bind (holds fuel inputs)) = some true

theorem model_iff (fuel inputs) {cs} (h : validAll (lower cs) = true) :
    models fuel inputs (serialize cs) ↔ holds fuel inputs cs = some true := by
  rw [models, read_serialize h]; rfl

theorem preserve_unsat (fuel) {cs} (h : validAll (lower cs) = true) :
    (¬ ∃ i, models fuel i (serialize cs)) ↔ (¬ ∃ i, holds fuel i cs = some true) := by
  simp only [model_iff _ _ h]

/-- A partial evaluation that fails cannot certify UNSAT. Establish a
total relation with the business predicate independently. -/
theorem no_disagreement (fuel) {cs} (h : validAll (lower cs) = true)
    (P : Valuation → Bool)
    (meaning : ∀ i, holds fuel i cs = some (!P i)) :
    (¬ ∃ i, models fuel i (serialize cs)) ↔ ∀ i, P i = true := by
  simp [model_iff _ _ h, meaning]

end Lib.SmtCodec
