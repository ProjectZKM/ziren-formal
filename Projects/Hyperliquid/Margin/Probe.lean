import Projects.Hyperliquid.Margin.Model

/-! Integer wire format for exact differential checks. Positive denominators
distinguish all accepted amounts, including zero, from rejection. -/
open Hyperliquid.Margin

private def row (q p l : Nat) : List Int :=
  let n := notional q p
  let m := maintenance q p
  [Int.ofNat n, Int.ofNat (maxLeverage n), m.num, Int.ofNat m.den] ++
    match initial q p l with
    | none => []
    | some a => [a.num, a.den]

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.trimAscii.toString.splitOn "\n" do
    let some [q, p, l] := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "expected absolute size, mark and leverage as three natural numbers")
    IO.println (row q p l)
