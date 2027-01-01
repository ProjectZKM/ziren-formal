import Projects.Ziren.ZkmCoreMachine.Precompile.RowCheck

set_option autoImplicit false

/-! The command `row_data` turns an extracted relation into data for the checker of
[RowCheck](RowCheck.lean).

For the relation `constraints` of the named module it declares the list `rows` of its
constraints and the theorem `rows_hold`: a row that satisfies the relation satisfies every
constraint of the list. The kernel checks the theorem by unfolding both sides, so the command
is not trusted. -/

namespace ZirenDet.Bridge.Precompile.Rows
open Lean Meta Elab Command

private def app (name : Name) (args : Array Expr) : Expr := mkAppN (.const name []) args

/-- The expression data of a field expression whose columns are `w.vN`. -/
partial def expression (e : Expr) : MetaM Expr := do
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return app ``E.add #[← expression a, ← expression b]
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return app ``E.sub #[← expression a, ← expression b]
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return app ``E.mul #[← expression a, ← expression b]
  | (``Neg.neg, #[_, _, a]) => return app ``E.neg #[← expression a]
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) =>
    return if n = 0 then app ``E.zero #[] else if n = 1 then app ``E.one #[]
      else app ``E.c #[mkRawNatLit n]
  | (.str _ column, #[_]) =>
    let some n := (column.drop 1).toNat? | throwError "unexpected column {e}"
    return app ``E.v #[mkRawNatLit n]
  | _ => throwError "unexpected expression {e}"

private def representative (e : Expr) : MetaM Expr := do
  let (``ZMod.val, #[_, a]) := e.getAppFnArgs | throwError "unexpected term {e}"
  expression a

private def constraint (e : Expr) : MetaM Expr := do
  match e.getAppFnArgs with
  | (``Eq, #[_, a, _]) => return app ``C.eq #[← expression a]
  | (``LE.le, #[_, _, a, b]) => return app ``C.le #[← representative a, b]
  | (``LT.lt, #[_, _, a, b]) =>
    if b.isAppOf ``ZMod.val then return app ``C.lt #[← representative a, ← representative b]
    else return app ``C.bound #[← representative a, b]
  | _ => throwError "unexpected constraint {e}"

private partial def conjuncts (e : Expr) : List Expr :=
  match e.getAppFnArgs with
  | (``And, #[a, b]) => a :: conjuncts b
  | _ => [e]

private def value (name : Name) : MetaM Expr := do
  let some e := (← getConstInfo name).value? | throwError "no definition {name}"
  return e

private def define (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-- `row_data M` declares `M.rows` and `M.rows_hold` for the relation `M.constraints`. -/
elab "row_data " module:ident : command => liftTermElabM do
  let relation ← realizeGlobalConstNoOverload (mkIdentFrom module (module.getId ++ `constraints))
  let space := relation.getPrefix
  let row := Expr.const (space ++ `W) []
  let type := Expr.const ``C []
  let chunkType := mkApp (.const ``List [.zero]) type
  let chunks ← lambdaTelescope (← value relation) fun _ body => do
    (conjuncts body).mapM fun chunk => do
      let .const name _ := chunk.getAppFn | throwError "unexpected chunk {chunk}"
      let data ← lambdaTelescope (← value name) fun _ body => (conjuncts body).mapM (constraint ·)
      let chunkName := space ++ name.componentsRev.head!.appendAfter "_data"
      define chunkName chunkType (← mkListLit type data)
      return mkConst chunkName
  define (space ++ `rows) (mkApp (.const ``List [.zero]) chunkType) (← mkListLit chunkType chunks)
  let holds ← withLocalDeclD `w row fun w =>
    withLocalDeclD `h (mkApp (.const relation []) w) fun h => do
      let columns := mkApp (.const (space ++ `W ++ `row) []) w
      let type := app ``All #[columns, .const (space ++ `rows) []]
      return (← mkForallFVars #[w, h] type, ← mkLambdaFVars #[w, h] h)
  addDecl (.thmDecl
    { name := space ++ `rows_hold, levelParams := [], type := holds.1, value := holds.2 })

end ZirenDet.Bridge.Precompile.Rows
