import Lean

/- Loaded after the selected project imports by lean_dependencies.py. No theorem is
   asserted here. We inspect the imported constants, including theorem proof terms. -/
open Lean
namespace ZFDependencies

/-- A postorder table preserves sharing in large proof terms. Binder names and source
    metadata are irrelevant to the de Bruijn indices in the kernel term. -/
private structure Table where
  seen : Std.HashMap Expr Nat := {}
  nodes : Array Json := #[]

private partial def intern (e : Expr) : StateM Table Nat := do
  if let some i := (← get).seen[e]? then return i
  let node ← match e with
    | .mdata _ t => return ← intern t
    | .app f x => pure <| Json.arr #["app", ← intern f, ← intern x]
    | .lam _ t b bi => pure <| Json.arr #["lam", ← intern t, ← intern b, reprStr bi]
    | .forallE _ t b bi => pure <| Json.arr #["forall", ← intern t, ← intern b, reprStr bi]
    | .letE _ t v b _ => pure <| Json.arr #["let", ← intern t, ← intern v, ← intern b]
    | .proj n i b => pure <| Json.arr #["proj", toString n, i, ← intern b]
    | .const n ls => pure <| Json.arr #["const", toString n, reprStr ls]
    | .sort l => pure <| Json.arr #["sort", reprStr l]
    | .lit (.natVal n) => pure <| Json.arr #["nat", toString n]
    | .lit (.strVal s) => pure <| Json.arr #["str", s]
    | .bvar i => pure <| Json.arr #["var", i]
    | .fvar id => pure <| Json.arr #["free", toString id.name]
    | .mvar id => pure <| Json.arr #["meta", toString id.name]
  let i := (← get).nodes.size
  modify fun t => ⟨t.seen.insert e i, t.nodes.push node⟩
  return i

private def term (e : Expr) : Json := .arr ((intern e).run {}).2.nodes

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def structureInfo (c : ConstantInfo) : List Name × Json :=
  match c with
  | .inductInfo v => (v.all ++ v.ctors, .arr #[toJson v.all, toJson v.ctors, v.numParams, v.numIndices])
  | .ctorInfo v => ([v.induct], .arr #[v.cidx, v.numParams, v.numFields])
  | .recInfo v =>
    let rules := v.rules.map fun r => Json.arr #[toString r.ctor, r.nfields, term r.rhs]
    (v.all ++ v.rules.flatMap (fun r => r.ctor :: r.rhs.getUsedConstants.toList), toJson rules)
  | _ => ([], .null)

/-- Record an external reference but do not recursively traverse its library. -/
def emit (env : Environment) (roots localRoots : List String) : IO Unit := do
  IO.println s!"ZF-LEAN {Lean.versionString}"
  let mut todo := roots.map String.toName
  let mut seen : NameSet := {}
  while let n :: tail := todo do
    todo := tail
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"missing declaration {n}"
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"missing owner for {n}"
    let owner := env.allImportedModuleNames[idx.toNat]!
    let external := !localRoots.contains (toString owner.getRoot)
    let mut fields := [("name", toJson n), ("module", toJson owner), ("kind", toJson (kind c)),
      ("external", toJson external), ("unsafe", toJson c.isUnsafe)]
    unless external do
      let body := c.value? (allowOpaque := true)
      let typeUses := c.type.getUsedConstants
      let bodyUses := (body.map Expr.getUsedConstants).getD #[]
      let (related, extra) := structureInfo c
      todo := typeUses.toList ++ bodyUses.toList ++ related ++ todo
      fields := [("typeUses", toJson typeUses), ("bodyUses", toJson bodyUses),
        ("related", toJson related), ("params", toJson c.levelParams), ("type", term c.type),
        ("body", toJson (body.map term)), ("extra", extra)] ++ fields
    IO.println ("ZF-DECL " ++ (Json.mkObj fields).compress)

end ZFDependencies
