import Projects.Ziren.ZkmCoreMachine.Agreement.Table
import Projects.Ziren.ZkmCoreMachine.Agreement.Checker.Message
import Lean

/-!
`conjuncts% c` is the syntax of the extracted definition `c`, `terms% c` that of a list of
ports and `tuples% c` that of the messages of a bus. Each is a hint: the file of a module
proves by reduction that the syntax means what the definition says.
-/
namespace Ziren.Agreement
open Lean Meta Elab Term

/-- The conjunction of a part of the relation. -/
def Every (s : Nat → F) : List Conjunct → Prop
  | [] => True
  | [f] => f.Holds InByteTable s
  | f :: g :: l => f.Holds InByteTable s ∧ Every s (g :: l)

theorem every {s : Nat → F} {l : List Conjunct} (h : ∀ f ∈ l, f.Holds InByteTable s) :
    Every s l := by
  induction l with
  | nil => trivial
  | cons f l ih =>
    have rest := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    cases l with
    | nil => exact h f List.mem_cons_self
    | cons g l => exact ⟨h f List.mem_cons_self, rest⟩

/-- The values of the syntax of a list of ports. -/
noncomputable def termsAt (s : Nat → F) (l : List Term) : List F := l.map fun x => x.at s

/-- The values of the syntax of a list of messages. -/
noncomputable def tuplesAt (s : Nat → F) (l : List (Term × List Term)) : List (F × List F) :=
  l.map fun t => (t.1.at s, t.2.map fun x => x.at s)

namespace Reify

def nat (e : Expr) : MetaM Nat := do
  let some n := e.nat? <|> e.rawNatLit? | throwError "expected a numeral, got{indentExpr e}"
  return n

partial def term (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let args := e.getAppArgs
  let un (c : Name) (x : Expr) := return mkApp (mkConst c) (← term x)
  let bin (c : Name) := return mkApp2 (mkConst c) (← term args[4]!) (← term args[5]!)
  match e.getAppFn.constName? with
  | some ``OfNat.ofNat => return mkApp (mkConst ``Term.num) (mkRawNatLit (← nat args[1]!))
  | some ``HAdd.hAdd => bin ``Term.add
  | some ``HSub.hSub => bin ``Term.sub
  | some ``HMul.hMul => bin ``Term.mul
  | some ``Neg.neg => un ``Term.neg args[2]!
  | some ``Inv.inv =>
    let x := args[2]!
    unless x.isAppOf ``OfNat.ofNat do throwError "unexpected inverse{indentExpr e}"
    return mkApp (mkConst ``Term.inv) (mkRawNatLit (← nat x.getAppArgs[1]!))
  | some c@(.str _ field) =>
    -- A named constant, such as the identifier of a system call.
    if args.isEmpty then
      let some x := (← getConstInfo c).value? | throwError "unexpected constant {c}"
      return ← term x
    let some i := (field.toList.drop 1 |> String.ofList).toNat? | throwError "unexpected term{indentExpr e}"
    return mkApp (mkConst ``Term.var) (mkRawNatLit i)
  | _ => throwError "unexpected term{indentExpr e}"

/-- The argument of `ZMod.val`. -/
def value? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``ZMod.val 2 then some e.appArg! else none

def value (e : Expr) : MetaM Expr := do
  let some x := value? e | throwError "expected a value{indentExpr e}"
  term x

def zero (e : Expr) : MetaM Expr := do
  let some (_, x, _) := e.eq? | throwError "expected an equation{indentExpr e}"
  term x

def operations : List (String × Nat) :=
  [("byte_and", 0), ("byte_or", 1), ("byte_xor", 2), ("byte_nor", 9), ("byte_shr_carry", 5)]

def conjunct (e : Expr) : MetaM Expr := do
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Eq => return mkApp (mkConst ``Conjunct.zero) (← zero e)
  | some ``LE.le =>
    return mkApp2 (mkConst ``Conjunct.le) (← value args[2]!) (mkRawNatLit (← nat args[3]!))
  | some ``LT.lt => match value? args[3]! with
    | some y => return mkApp2 (mkConst ``Conjunct.below) (← value args[2]!) (← term y)
    | none =>
      return mkApp2 (mkConst ``Conjunct.lt) (← value args[2]!) (mkRawNatLit (← nat args[3]!))
  | some ``Iff =>
    let less := args[1]!.getAppArgs
    return mkApp3 (mkConst ``Conjunct.iff) (← zero args[0]!) (← value less[2]!) (← value less[3]!)
  | some (.str (.str _ helper) "rel") =>
    let some op := operations.lookup helper | throwError "unexpected helper {helper}"
    let some (_, ins) := args[0]!.listLit? | throwError "expected a list"
    let some (_, outs) := args[1]!.listLit? | throwError "expected a list"
    match ins, outs with
    | [b, c], [a] =>
      let args := #[mkRawNatLit op, ← term a, ← term b, ← term c]
      return mkAppN (mkConst ``Conjunct.bitwise) args
    | [b, c], [a, r] =>
      let args := #[← term a, ← term r, ← term b, ← term c]
      return mkAppN (mkConst ``Conjunct.shift) args
    | _, _ => throwError "unexpected helper{indentExpr e}"
  | _ => throwError "unexpected conjunct{indentExpr e}"

partial def conjuncts (e : Expr) (out : Array Expr) : MetaM (Array Expr) := do
  match e.and? with
  | some (a, b) => conjuncts b (out.push (← conjunct a))
  | none => return out.push (← conjunct e)

def body (c : Syntax) (k : Expr → MetaM Expr) : TermElabM Expr := do
  let name ← realizeGlobalConstNoOverload c
  let some value := (← getConstInfo name).value? | throwError "expected a definition"
  lambdaTelescope value fun _ body => k body

elab "conjuncts% " c:ident : term => body c fun e => do
  mkListLit (mkConst ``Conjunct) (← conjuncts e #[]).toList

/-- The elements of a list. Lean elaborates a long literal with `let` for its tails. -/
partial def elements (e : Expr) : MetaM (List Expr) := do
  match e.consumeMData with
  | .letE _ _ x b _ => elements (b.instantiate1 x)
  | e =>
    if e.isAppOfArity ``List.nil 1 then return []
    unless e.isAppOfArity ``List.cons 3 do throwError "expected a list{indentExpr e}"
    return e.getAppArgs[1]! :: (← elements e.appArg!)

def list (e : Expr) : MetaM Expr := do
  mkListLit (mkConst ``Term) (← (← elements e).mapM term)

elab "terms% " c:ident : term => body c list

/-- A tuple with its multiplicity, or a tuple with multiplicity one. -/
def tuple (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``Prod.mk 4 then
    mkAppM ``Prod.mk #[← term e.getAppArgs[2]!, ← list e.appArg!]
  else mkAppM ``Prod.mk #[mkApp (mkConst ``Term.num) (mkRawNatLit 1), ← list e]

elab "tuples% " c:ident : term => body c fun e => do
  let type ← mkAppM ``Prod #[mkConst ``Term, ← mkAppM ``List #[mkConst ``Term]]
  let l ← if e.consumeMData.isAppOf ``Prod.mk then pure [e] else elements e
  if l.all (·.isAppOf ``Prod.mk) then mkListLit type (← l.mapM tuple)
  else mkListLit type [← tuple e]

/-- Close an equation by reduction in the kernel alone, as a lemma of its own. -/
elab "kernel_rfl" : tactic => Tactic.liftMetaTactic fun g => g.withContext do
  let type ← instantiateMVars (← g.getType)
  let some (_, x, _) := type.eq? | throwError "expected an equation"
  g.assign (← mkAuxTheorem type (← mkEqRefl x))
  return []

end Reify

/-- Evaluate every part of the check in the kernel. -/
macro "relation_checked" : tactic => `(tactic| exact
  { ordered := by kernel_rfl
    entries := by kernel_rfl
    gates := by kernel_rfl
    parts := by
      repeat' first
        | exact List.Forall₂.nil
        | refine List.Forall₂.cons ?_ ?_
        | kernel_rfl })

end Ziren.Agreement
