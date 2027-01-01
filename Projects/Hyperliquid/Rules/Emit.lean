import Projects.Hyperliquid.Rules.Model

namespace Hyperliquid.Rules

inductive Target | lean | tla | smt
  deriving DecidableEq

def Var.label : Var → String
  | .n => "x" | .leverage => "lev" | .lots => "sz"
  | .equity => "eqty" | .required => "mm" | .failed => "flag"

def lit (t : Target) (n : Int) : String :=
  if n < 0 then
    if t = .smt then s!"(- {n.natAbs})" else s!"({n})"
  else toString n

def binary (t : Target) (lean tla smt a b : String) (cmp := false) : String :=
  match t with
  | .lean =>
    let term := s!"({a} {lean} {b})"
    if cmp then s!"(decide {term})" else term
  | .tla => s!"({a} {tla} {b})"
  | .smt => s!"({smt} {a} {b})"

def Term.render (t : Target) : Term α → String
  | .arg k => k.label
  | .num n => lit t n
  | .add x y => binary t "+" "+" "+" (x.render t) (y.render t)
  | .sub x y => binary t "-" "-" "-" (x.render t) (y.render t)
  | .scale k x => binary t "*" "*" "*" (toString k) (x.render t)
  | .branch p x y =>
    match t with
    | .lean => s!"(if {p.render t} then {x.render t} else {y.render t})"
    | .tla => s!"(IF {p.render t} THEN {x.render t} ELSE {y.render t})"
    | .smt => s!"(ite {p.render t} {x.render t} {y.render t})"
  | .lt x y => binary t "<" "<" "<" (x.render t) (y.render t) true
  | .le x y => binary t "≤" "<=" "<=" (x.render t) (y.render t) true
  | .eq x y => binary t "=" "=" "=" (x.render t) (y.render t) true
  | .ne x y => binary t "≠" "#" "distinct" (x.render t) (y.render t) true
  | .both p q => binary t "&&" "/\\" "and" (p.render t) (q.render t)

def marginCases : List (Int × Int) :=
  [-1, 0, 1].flatMap fun offset => [0, 1, 20, 21, 40, 41].map fun l => (cut + offset, l)

def liquidationCases : List (Int × Int × Int × Int) :=
  [(0, -1, 3, 1), (1, -1, 0, 1), (-1, 0, 0, 1), (1, 1, 3, 0), (-1, 1, 3, 1),
   (1, 2, 3, 1), (-1, 2, 3, 0), (1, 3, 3, 1), (-1, 3, 3, 0), (1, 4, 3, 1)]

def mismatch (call : String) (expected : Bool) := if expected then s!"(not {call})" else call

def marginFunctions (mode : MarginMode) : String :=
  let (cap, admit, charge) := marginRule cut mode
  s!"(define-fun cap ((x Int)) Int {cap.render .smt})\n" ++
  s!"(define-fun admit ((x Int) (lev Int)) Bool {admit.render .smt})\n" ++
  s!"(define-fun charge ((x Int)) Int {charge.render .smt})\n"

def liquidationFunctions (mode : LiquidationMode) : String :=
  let (hit, stop) := liquidationRule mode
  let args := "(sz Int) (eqty Int) (mm Int)"
  s!"(define-fun hit ({args}) Bool {hit.render .smt})\n" ++
  s!"(define-fun stop ({args} (flag Int)) Bool {stop.render .smt})\n"

def marginSymbolic (mode : MarginMode) : String :=
  marginFunctions mode ++
  "(declare-const n Int)\n(declare-const leverage Int)\n" ++
  "(assert (and (>= n 0) (>= leverage 0)))\n" ++
  "(assert (or\n" ++
  s!"  (distinct (cap n) (ite (> n {cut}) 20 40))\n" ++
  s!"  (distinct (admit n leverage) (and (<= 1 leverage) (<= leverage 40) (or (<= leverage 20) (<= n {cut}))))\n" ++
  s!"  (distinct (charge n) (ite (<= n {cut}) n (- (* 2 n) {cut})))))\n"

def liquidationSymbolic (mode : LiquidationMode) : String :=
  liquidationFunctions mode ++
  "(declare-const lots Int)\n(declare-const equity Int)\n" ++
  "(declare-const required Int)\n(declare-const failed Int)\n" ++
  "(assert (and (>= required 0) (or (= failed 0) (= failed 1))))\n" ++
  "(define-fun gap () Int (- required equity))\n" ++
  "(assert (or\n" ++
  "  (distinct (hit lots equity required) (and (distinct lots 0) (> gap 0)))\n" ++
  "  (distinct (stop lots equity required failed) (and (distinct lots 0) (= failed 1) (> (* 3 gap) required)))))\n"

def smtCases (functions : String) (rows : List String) :=
  functions ++ "(assert (or\n  " ++ String.intercalate "\n  " rows ++ "))\n"

def marginQueries : List (String × String) :=
  let rows := marginCases.map fun (n, l) =>
    let (cap, ok, charge) := margin cut n l
    let reject := mismatch s!"(admit {n} {l})" ok
    s!"(distinct (cap {n}) {cap}) {reject} (distinct (charge {n}) {charge})"
  [("symbolic", marginSymbolic .normal), ("samples", smtCases (marginFunctions .normal) rows),
   ("boundary", marginSymbolic .boundary), ("deduction", marginSymbolic .deduction)]

def liquidationQueries : List (String × String) :=
  let rows := liquidationCases.map fun (s, e, r, f) =>
    let args := s!"{lit .smt s} {lit .smt e} {r}"
    let (hit, stop) := liquidation s e r f
    mismatch s!"(hit {args})" hit ++ " " ++ mismatch s!"(stop {args} {f})" stop
  [("symbolic", liquidationSymbolic .normal), ("samples", smtCases (liquidationFunctions .normal) rows),
   ("boundary", liquidationSymbolic .boundary), ("backstop", liquidationSymbolic .backstop)]

def marginTerm (t : Target) (limit : Int) (mode : MarginMode) : List String :=
  let (cap, admit, charge) := marginRule limit mode
  [cap.render t, admit.render t, charge.render t]

def liquidationTerm (t : Target) (mode : LiquidationMode) : List String :=
  let (hit, stop) := liquidationRule mode
  [hit.render t, stop.render t]

def generatedLean (isMargin : Bool) : String :=
  let scope := if isMargin then "MarginCode" else "LiquidationCode"
  let params := if isMargin then "x lev" else "sz eqty mm flag"
  let ty := if isMargin then "Int × Bool × Int" else "Bool × Bool"
  let terms := if isMargin then marginTerm .lean cut .normal else liquidationTerm .lean .normal
  let reference := if isMargin then "margin cut" else "liquidation"
  String.intercalate "\n" [
    "import Projects.Hyperliquid.Rules.Model",
    s!"namespace Hyperliquid.Rules.{scope}",
    s!"def generated ({params} : Int) : {ty} :=",
    "  (" ++ String.intercalate ",\n   " terms ++ ")",
    s!"theorem generated_correct ({params} : Int) :",
    s!"    generated {params} = {reference} {params} := by rfl",
    s!"end Hyperliquid.Rules.{scope}\n"]

def tlaTuple (items : List String) : String :=
  "<<" ++ String.intercalate ", " items ++ ">>"

def tlaBool (b : Bool) : String := if b then "TRUE" else "FALSE"

def tlaRows (isMargin : Bool) : List String :=
  if isMargin then
    marginCases.map fun (n, l) =>
      let (cap, ok, charge) := margin cut n l
      tlaTuple [tlaTuple [lit .tla (n - cut), lit .tla l],
                tlaTuple [lit .tla cap, tlaBool ok, lit .tla (charge - cut)]]
  else
    liquidationCases.map fun (s, e, r, f) =>
      let (hit, stop) := liquidation s e r f
      tlaTuple [tlaTuple ([s, e, r, f].map (lit .tla)), tlaTuple [tlaBool hit, tlaBool stop]]

def generatedTla (isMargin : Bool) : String :=
  let terms := if isMargin then marginTerm .tla 0 .normal else liquidationTerm .tla .normal
  let mutant := if isMargin then marginTerm .tla 0 .boundary else liquidationTerm .tla .backstop
  let vars := if isMargin then "x, lev" else "sz, eqty, mm, flag"
  let args := if isMargin then "a[1], a[2]" else "a[1], a[2], a[3], a[4]"
  String.intercalate "\n" [
    "---- MODULE Rules ----",
    "EXTENDS Integers, Sequences",
    "CONSTANT Fault",
    "VARIABLE idx, args, observed",
    s!"Run({vars}) == IF Fault THEN {tlaTuple mutant} ELSE {tlaTuple terms}",
    s!"Evaluate(a) == Run({args})",
    "Samples == <<\n  " ++ String.intercalate ",\n  " (tlaRows isMargin) ++ ">>",
    "Init == /\\ idx = 1",
    "        /\\ args = Samples[1][1]",
    "        /\\ observed = Evaluate(args)",
    "Next == /\\ idx' = IF idx = Len(Samples) THEN 1 ELSE idx + 1",
    "        /\\ args' = Samples[idx'][1]",
    "        /\\ observed' = Evaluate(args')",
    "Consistent == observed = Samples[idx][2]",
    "Spec == Init /\\ [][Next]_<<idx, args, observed>>",
    "====\n"]

def emit (dir : System.FilePath) (family : String) : IO Unit := do
  IO.FS.createDirAll dir
  let isMargin := family == "margin"
  IO.FS.writeFile (dir / "Generated.lean") (generatedLean isMargin)
  IO.FS.writeFile (dir / "Rules.tla") (generatedTla isMargin)
  for (name, fault) in [("normal", "FALSE"), ("mutant", "TRUE")] do
    IO.FS.writeFile (dir / (name ++ ".cfg"))
      s!"SPECIFICATION Spec\nCONSTANT Fault = {fault}\nINVARIANT Consistent\n"
  for (name, query) in if family = "margin" then marginQueries else liquidationQueries do
    IO.FS.writeFile (dir / (name ++ ".smt2")) ("(set-logic QF_LIA)\n" ++ query)

end Hyperliquid.Rules

def main (args : List String) : IO Unit := do
  let [dir, family] := args | throw (IO.userError "expected output directory and rule family")
  unless family = "margin" ∨ family = "liquidation" do
    throw (IO.userError "unknown rule family")
  Hyperliquid.Rules.emit dir family
