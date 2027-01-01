import Projects.Hyperliquid.Semantics.Model

/-! Render the funding expression and emit common differential tests. -/
namespace Hyperliquid.Semantics
open Funding

def Expr.lean : Expr → String
  | .gross => "gross"
  | .neg x => s!"(-{x.lean})"
  | .truncate places x => s!"(Int.tdiv {x.lean} ((10 : Int) ^ {places}))"

def Smt.render : Smt → String
  | .input => "gross"
  | .neg x => s!"(- {x.render})"
  | .div x d => s!"(div {x.render} {d})"
  | .negative x yes no => s!"(ite (< {x.render} 0) {yes.render} {no.render})"
  | .adjust x d =>
    s!"(let ((n {x.render})) (ite (and (< n 0) (distinct (mod n {d}) 0)) " ++
      s!"(+ (div n {d}) 1) (div n {d})))"

def Tla.render : Tla → String
  | .input => "gross"
  | .flip x => s!"Flip({x.render})"
  | .drop k x => s!"Drop({x.render}, {k})"

def samples : List (Int × Int) :=
  let d := denominator
  let large : Int := 2 ^ 256
  let whole : Int := 10 ^ 60 * d
  let amounts := [1, d / 2, d - 1, d, d + 1, 2*d - 1, 2*d, 2*d + 1,
    100_000 * 80_000_000_000 * 12_500_000_000_000, large - 1, large, large + 1,
    whole - 1, whole, whole + 1]
  (0 :: amounts.flatMap (fun x => [x, -x])).map fun g => (g, payment .towardZero g 1 1)

def generatedLean : String :=
  let cases := samples.map fun (g, p) => s!"({g}, {p})"
  String.intercalate "\n" [
    "import Projects.Hyperliquid.Semantics.Model",
    "namespace Hyperliquid.Semantics",
    s!"def generated (gross : Int) : Int := {rule.lean}",
    "theorem generated_correct (gross : Int) : generated gross = rule.eval gross := by rfl",
    "theorem generated_payment (pos : Int) (oracle : Nat) (rate : Int) :",
    "    generated (pos * oracle * rate) = Funding.payment .towardZero pos oracle rate :=",
    "  (generated_correct _).trans (funding_payment _ _ _)",
    "theorem generated_samples :",
    "    ([" ++ String.intercalate ",\n      " cases ++ "] : List (Int × Int)).all",
    "      (fun (g, p) => generated g == p) = true := by decide +kernel",
    "end Hyperliquid.Semantics\n"]

def smtInt (x : Int) : String := if x < 0 then s!"(- {x.natAbs})" else toString x

def smtQueries : List (String × String) :=
  let preamble := "(set-logic QF_LIA)\n" ++
    s!"(define-fun actual ((gross Int)) Int {(rule.lowerSmt false).render})\n"
  let reference := rule.lowerSmt true
  let defineRef := fun (r : Smt) => s!"(define-fun reference ((gross Int)) Int {r.render})\n"
  let query := fun r guard => preamble ++ defineRef r ++ "(declare-const gross Int)\n" ++ guard ++
    "(assert (distinct (actual gross) (reference gross)))\n"
  let cases := samples.map fun (g, p) =>
    s!"(distinct (actual {smtInt g}) {smtInt p}) (distinct (reference {smtInt g}) {smtInt p})"
  -- Drop the remainder adjustment, or reverse the cash-flow direction.
  let floor := match reference with | .adjust x d => Smt.div x d | r => r
  [("symbolic", query reference ""),
   ("samples", preamble ++ defineRef reference ++
     "(assert (or\n  " ++ String.intercalate "\n  " cases ++ "))\n"),
   ("floor", query floor s!"(assert (and (> gross 0) (< gross {denominator})))\n"),
   ("direction", query (.neg reference)
      s!"(assert (and (> gross {(2 : Nat)^256}) (= (mod gross {denominator}) 0)))\n")]

def tlaInt (x : Int) : String :=
  let s := encode x
  let ds := s.ds.map fun d => toString d.val
  "<<" ++ (if s.negative then "TRUE" else "FALSE") ++ ", <<" ++ String.intercalate ", " ds ++ ">>>>"

def generatedTla : String :=
  let cases := samples.map fun (g, p) => s!"<<{tlaInt g}, {tlaInt p}>>"
  String.intercalate "\n" [
    "---- MODULE Funding ----",
    "EXTENDS Naturals, Sequences",
    "CONSTANT Fault",
    "VARIABLE idx, amount, paid",
    "Flip(x) == <<~x[1], x[2]>>",
    "Drop(x, n) == <<x[1], IF Len(x[2]) <= n THEN <<>> ELSE SubSeq(x[2], n+1, Len(x[2]))>>",
    "Canon(x) == IF Len(x[2]) = 0 THEN <<FALSE, <<>>>> ELSE x",
    s!"Cash(gross) == Canon(IF Fault THEN {(Tla.flip rule.lowerTla).render} ELSE {rule.lowerTla.render})",
    "Samples == <<\n  " ++ String.intercalate ",\n  " cases ++ ">>",
    "Init == /\\ idx = 1",
    "        /\\ amount = Samples[1][1]",
    "        /\\ paid = Cash(amount)",
    "Next == /\\ idx' = IF idx = Len(Samples) THEN 1 ELSE idx + 1",
    "        /\\ amount' = Samples[idx'][1]",
    "        /\\ paid' = Cash(amount')",
    "Consistent == paid = Samples[idx][2]",
    "Spec == Init /\\ [][Next]_<<idx, amount, paid>>",
    "====\n"]

def emit (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "Generated.lean") generatedLean
  IO.FS.writeFile (dir / "Funding.tla") generatedTla
  IO.FS.writeFile (dir / "samples.tsv") <| String.join <|
    samples.map fun (g, p) => s!"{g}\t{p}\n"
  IO.FS.writeFile (dir / "denominator") s!"{denominator}\n"
  for (name, query) in smtQueries do
    IO.FS.writeFile (dir / (name ++ ".smt2")) query
  for (name, fault) in [("normal", "FALSE"), ("mutant", "TRUE")] do
    IO.FS.writeFile (dir / (name ++ ".cfg"))
      s!"SPECIFICATION Spec\nCONSTANT Fault = {fault}\nINVARIANT Consistent\n"

end Hyperliquid.Semantics

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  Hyperliquid.Semantics.emit dir
