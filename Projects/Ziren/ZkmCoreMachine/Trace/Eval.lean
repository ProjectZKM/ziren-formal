import Lean
import ZirenDet.Basic

/-! Executable evaluation of extracted row constraints on concrete rows.

`trace_rows M [n₀, n₁, …] rows out` reads the definitions `M.W`, `M.constraints_k`,
`M.constraints`, `M.inputs` and `M.outputs` that the proofs use. A row is an array
with one field element per field of `M.W`, in declaration order, and
`M.traceRow a` is the witness built from it. The command adds

* `M.traceProp a` with a kernel-checked proof `M.traceProp.eq` that it is the
  unmodified proposition `M.constraints (M.traceRow a)`, and its decision procedure
  `M.traceDec`, assembled from the instances of the conjuncts. The verdict on a row
  is `decide (M.traceProp a)`.
* `M.traceVals_k`, the value of each conjunct: `(x - y).val` for an equation
  `x = y`, and zero or one for any other decidable proposition.
* `M.traceIns` and `M.traceOuts` with kernel-checked proofs that they equal
  `M.inputs (M.traceRow a)` and `M.outputs (M.traceRow a)`.

A structure with more than 255 fields has no runtime representation in Lean 4.35.
The compiled definitions therefore read the array directly: every projection
`w.vN` is replaced by the matching array read, which is what the projection of
`M.traceRow a` reduces to. The compiled definitions also call the
field operations through the small functions `fadd`, `fmul`, … below, because the
compiler otherwise spends minutes specialising the `ZMod` instances in a module
with thousands of conjuncts. Both rewrites are covered by the kernel-checked
equations above, which unfold them. The command then runs these definitions on
every row of the file `rows`. Nothing here is a proof about all rows. -/

namespace Ziren.Trace
open Lean Meta Elab Command
open ZirenDet

/-- Zero when the proposition holds. -/
def propVal (p : Prop) [Decidable p] : Nat := if p then 0 else 1

@[noinline] def fadd (x y : F) : F := x + y
@[noinline] def fsub (x y : F) : F := x - y
@[noinline] def fmul (x y : F) : F := x * y
@[noinline] def fneg (x : F) : F := -x
@[noinline] def fval (x : F) : Nat := x.val
@[noinline] def fget (a : Array F) (i : Nat) : F := a.getD i 0
@[noinline] def fdec (x y : F) : Decidable (x = y) := inferInstance

def field : Expr := mkConst ``ZirenDet.F

/-- The same term with the field operations called through the functions above. -/
def wrap (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => do
    let args := e.getAppArgs
    let binary (f : Name) := mkApp2 (mkConst f) args[4]! args[5]!
    let out :=
      if e.isAppOfArity ``HAdd.hAdd 6 && args[0]! == field then binary ``fadd
      else if e.isAppOfArity ``HSub.hSub 6 && args[0]! == field then binary ``fsub
      else if e.isAppOfArity ``HMul.hMul 6 && args[0]! == field then binary ``fmul
      else if e.isAppOfArity ``Neg.neg 3 && args[0]! == field then
        mkApp (mkConst ``fneg) args[2]!
      else if e.isAppOfArity ``ZMod.val 2 then mkApp (mkConst ``fval) args[1]!
      else if e.isAppOfArity ``Array.getD 4 && args[0]! == field then
        mkApp2 (mkConst ``fget) args[1]! args[2]!
      else e
    return .done out)

/-- The first `n` conjuncts along the right spine. -/
def conjuncts : Nat → Expr → MetaM (List Expr)
  | 0, _ => throwError "empty conjunction"
  | 1, e => pure [e]
  | n + 2, e => do
    let some (a, b) := e.and? | throwError "expected {n + 2} conjuncts at{indentExpr e}"
    return a :: (← conjuncts (n + 1) b)

partial def spine (e : Expr) : List Expr :=
  match e.and? with
  | some (a, b) => a :: spine b
  | none => [e]

/-- A decision procedure for a right-nested conjunction from those of its parts. -/
def decideAll : List (Expr × Expr) → MetaM (Expr × Expr)
  | [] => throwError "empty conjunction"
  | [p] => pure p
  | (c, i) :: rest => do
    let (d, j) ← decideAll rest
    return (mkAnd c d, mkApp4 (mkConst ``instDecidableAnd) c d i j)

/-- The value of a conjunct, its decision procedure and whether it is an equation. -/
def value (c : Expr) : MetaM (Expr × Expr × Bool) := do
  match c.eq? with
  | some (type, a, b) =>
    unless type == field do throwError "equation outside the field{indentExpr c}"
    return (mkApp (mkConst ``fval) (mkApp2 (mkConst ``fsub) a b),
      mkApp2 (mkConst ``fdec) a b, true)
  | none =>
    let inst ← synthInstance (mkApp (mkConst ``Decidable) c)
    return (mkApp2 (mkConst ``propVal) c inst, inst, false)

def declare (name : Name) (type value : Expr) (compile := true) : MetaM Unit := do
  let decl := .defnDecl {
    name, levelParams := [], type, value := ← instantiateMVars value,
    hints := .abbrev, safety := .safe }
  if compile then addAndCompile decl else addDecl decl

def cells : Expr := mkApp (mkConst ``Array [Level.zero]) field

/-- The body of `M.source` at the row `a`, with each projection read from the array. -/
def atRow (ns source : Name) (a : Expr) : MetaM Expr := do
  let record := ns ++ `W
  let fields := getStructureFields (← getEnv) record
  let index : Std.HashMap Name Nat :=
    (List.range fields.size).foldl (fun m i => m.insert fields[i]! i) {}
  let zero ← mkAppOptM ``OfNat.ofNat #[field, mkRawNatLit 0, none]
  let read (i : Nat) := mkApp4 (mkConst ``Array.getD [Level.zero]) field a (mkNatLit i) zero
  let body := (← getConstInfo source).value!
  lambdaTelescope body fun xs b => do
    unless xs.size == 1 do throwError "{source} is not a function of one row"
    let w := xs[0]!
    let b := b.replace fun e =>
      match e with
      | .app (.const f _) x =>
        if x == w then
          match f with
          | .str p s => if p == record then (index[Name.mkSimple s]?).map read else none
          | _ => none
        else none
      | .proj s i x => if x == w && s == record then some (read i) else none
      | _ => none
    if b.containsFVar w.fvarId! then throwError "{source} uses its row outside projections"
    return b

/-- `M.traceRow a`: the witness with field `i` read from position `i`. -/
def row (ns : Name) : MetaM Nat := do
  let fields := getStructureFields (← getEnv) (ns ++ `W)
  let zero ← mkAppOptM ``OfNat.ofNat #[field, mkRawNatLit 0, none]
  withLocalDeclD `a cells fun a => do
    let args := (List.range fields.size).map fun i =>
      mkApp4 (mkConst ``Array.getD [Level.zero]) field a (mkNatLit i) zero
    declare (ns ++ `traceRow) (← mkArrow cells (mkConst (ns ++ `W)))
      (← mkLambdaFVars #[a] (mkAppN (mkConst (ns ++ `W ++ `mk)) args.toArray)) (compile := false)
  return fields.size

def atTraceRow (ns source : Name) (a : Expr) : Expr :=
  mkApp (mkConst source) (mkApp (mkConst (ns ++ `traceRow)) a)

/-- Adds `name : Array F → Prop` and a compiled decision procedure `dec` for it. -/
def decidable (name dec : Name) (a : Expr) (parts : Array (Expr × Expr)) : MetaM Unit := do
  let (prop, inst) ← decideAll parts.toList
  declare name (← mkArrow cells (mkSort .zero)) (← mkLambdaFVars #[a] prop) (compile := false)
  declare dec (← mkForallFVars #[a] (mkApp (mkConst ``Decidable) (mkApp (mkConst name) a)))
    (← mkLambdaFVars #[a] inst)

/-- Adds the evaluators of one chunk and returns the kinds of its conjuncts. -/
def chunk (ns : Name) (k n : Nat) : MetaM String := do
  let source := ns ++ Name.mkSimple s!"constraints_{k}"
  withLocalDeclD `a cells fun a => do
    let parts ← conjuncts n (← wrap (← atRow ns source a))
    let mut vals := #[]
    let mut decs := #[]
    let mut kinds := ""
    for c in parts do
      let (v, inst, eq) ← value c
      vals := vals.push v
      kinds := kinds.push (if eq then 'e' else 'p')
      decs := decs.push (c, inst)
    decidable (ns ++ Name.mkSimple s!"traceProp_{k}") (ns ++ Name.mkSimple s!"traceDec_{k}") a decs
    let list ← mkListLit (mkConst ``Nat) vals.toList
    declare (ns ++ Name.mkSimple s!"traceVals_{k}")
      (← mkArrow cells (mkApp (mkConst ``Array [Level.zero]) (mkConst ``Nat)))
      (← mkLambdaFVars #[a] (← mkAppM ``List.toArray #[list]))
    return kinds

/-- `M.traceProp a` with its decision procedure and the proof that it is
`M.constraints (M.traceRow a)`. -/
def whole (ns : Name) : MetaM Unit := do
  let source := ns ++ `constraints
  let body := (← getConstInfo source).value!
  withLocalDeclD `a cells fun a => do
    let mut decs := #[]
    for c in spine (body.beta #[mkApp (mkConst (ns ++ `traceRow)) a]) do
      let chunk? := match c.getAppFn.constName? with
        | some (.str p s) =>
          if p == ns && s.startsWith "constraints_" then some (toString (s.drop 12)) else none
        | _ => none
      match chunk? with
      | some k =>
        decs := decs.push (mkApp (mkConst (ns ++ Name.mkSimple ("traceProp_" ++ k))) a,
          mkApp (mkConst (ns ++ Name.mkSimple ("traceDec_" ++ k))) a)
      | none => decs := decs.push (c, ← synthInstance (mkApp (mkConst ``Decidable) c))
    decidable (ns ++ `traceProp) (ns ++ `traceDec) a decs
    let lhs := mkApp (mkConst (ns ++ `traceProp)) a
    addDecl <| .thmDecl {
      name := ns ++ `traceProp ++ `eq, levelParams := []
      type := ← mkForallFVars #[a] (← mkEq lhs (atTraceRow ns source a))
      value := ← mkLambdaFVars #[a] (← mkEqRefl lhs) }

/-- A port list read from the array, with a proof that it is the extracted list. -/
def ports (ns : Name) (source target : String) : MetaM Unit := do
  let list := mkApp (mkConst ``List [Level.zero]) field
  let name := ns ++ Name.mkSimple target
  withLocalDeclD `a cells fun a => do
    declare name (← mkArrow cells list)
      (← mkLambdaFVars #[a] (← wrap (← atRow ns (ns ++ Name.mkSimple source) a)))
    let lhs := mkApp (mkConst name) a
    addDecl <| .thmDecl {
      name := name ++ `eq, levelParams := []
      type := ← mkForallFVars #[a] (← mkEq lhs (atTraceRow ns (ns ++ Name.mkSimple source) a))
      value := ← mkLambdaFVars #[a] (← mkEqRefl lhs) }

def sparse (values : Array Nat) : String := Id.run do
  let mut out := ""
  for i in [:values.size] do
    if values[i]! != 0 then out := out ++ s!" {i}:{values[i]!}"
  return out

def numbers (values : List F) : String :=
  " ".intercalate (values.map fun x => toString x.val)

/-- The decimal numbers of a line. -/
def parse (line : String) : Array Nat := Id.run do
  let mut out := #[]
  let mut current := 0
  let mut pending := false
  for c in line.toList do
    if c.isDigit then
      current := current * 10 + (c.toNat - 48)
      pending := true
    else if pending then
      out := out.push current
      current := 0
      pending := false
  return if pending then out.push current else out

/-- One line per row: verdict, nonzero conjunct values, inputs and outputs. -/
def run (width : Nat) (ok : Array F → Bool) (vals : List (Array F → Array Nat))
    (ins outs : Array F → List F) (kinds rows out : String) : IO Unit := do
  let handle ← IO.FS.Handle.mk out .write
  handle.putStrLn s!"{width} {kinds}"
  let input ← IO.FS.Handle.mk rows .read
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let read := parse line
    unless read.size == width do throw <| IO.userError s!"row width {read.size} in {rows}"
    let a : Array F := read.map fun n => ((n : ℕ) : F)
    let values := vals.foldl (fun acc f => acc ++ f a) #[]
    handle.putStrLn
      s!"{if ok a then 1 else 0} |{sparse values} | {numbers (ins a)} | {numbers (outs a)}"

syntax "trace_rows " ident " [" num,* "] " str str : command

elab_rules : command
  | `(trace_rows $m:ident [$counts,*] $rows:str $out:str) => do
    let ns := m.getId
    let counts := counts.getElems.map (·.getNat)
    let (kinds, width) ← liftTermElabM do
      let width ← row ns
      let mut kinds := ""
      for h : k in [:counts.size] do
        kinds := kinds ++ (← chunk ns k counts[k])
      whole ns
      ports ns "inputs" "traceIns"
      ports ns "outputs" "traceOuts"
      return (kinds, width)
    let vals ← (List.range counts.size).mapM fun k =>
      `($(mkIdent (ns ++ Name.mkSimple s!"traceVals_{k}")))
    let vals ← `([$(vals.toArray),*])
    elabCommand (← `(#eval Ziren.Trace.run $(quote width)
      (fun a => @decide ($(mkIdent (ns ++ `traceProp)) a) ($(mkIdent (ns ++ `traceDec)) a))
      $vals $(mkIdent (ns ++ `traceIns)) $(mkIdent (ns ++ `traceOuts)) $(quote kinds) $rows $out))

end Ziren.Trace
