import Projects.Ziren.ZkmRecursionGnark.Spec.Wrap

/-! Run the models of the outer circuit on all its operations. The files are written by
`Projects/Ziren/ZkmRecursionGnark/circuit.py`.

`emit` takes the operations, the opcodes of the pinned backend and its allocator. It requires that
every operation is regular, and that the backend model returns these opcodes and this allocator.

`carries` takes the operations, numbers of operations and their images in the recursion compiler.
It decides `Carries` of `Spec/Recursion.lean` for each image from the last assignment of every name.

`parts` takes the operations and the names and positions of the parts. It decides the conditions of
`Layout.Fits` of `Spec/Wrap.lean` that do not mention the certificate.

This file is interpreted and is not checked by the kernel. -/
open zkm_recursion_gnark

inductive Item where
  | n (x : Nat)
  | g (xs : Array Nat)

/-- Numbers and groups in brackets after the name of the operation. -/
def items (line : String) : String × List Item := Id.run do
  let mut name := ""
  let mut out : Array Item := #[]
  let mut group : Option (Array Nat) := none
  let mut number : Option Nat := none
  let mut word := true
  for c in line.toList ++ [' '] do
    if c.isDigit && !word then
      number := some ((number.getD 0) * 10 + (c.toNat - 48))
    else
      if let some x := number then
        match group with
        | some xs => group := some (xs.push x)
        | none => out := out.push (.n x)
        number := none
      if c = ' ' then word := false
      else if c = '[' || c = '⟨' then group := some #[]
      else if c = ']' || c = '⟩' then
        out := out.push (.g (group.getD #[]))
        group := none
      else if word && c != '.' then name := name.push c
  return (name, out.toList)

def ext (c : Array Nat) : Option Ext := if c.size = 5 then some ⟨c[0]!, c[1]!, c[2]!, c[3]!, c[4]!⟩ else none

def parse (line : String) : Option Ir :=
  match items line with
  | ("ImmV", [.n a, .n c]) => some (.ImmV a c)
  | ("ImmF", [.n a, .n c]) => some (.ImmF a c)
  | ("ImmE", [.n a, .g c]) => (ext c).map (.ImmE a)
  | ("AddV", [.n a, .n b, .n c]) => some (.AddV a b c)
  | ("AddVI", [.n a, .n b, .n c]) => some (.AddVI a b c)
  | ("AddF", [.n a, .n b, .n c]) => some (.AddF a b c)
  | ("AddFI", [.n a, .n b, .n c]) => some (.AddFI a b c)
  | ("AddE", [.n a, .n b, .n c]) => some (.AddE a b c)
  | ("AddEF", [.n a, .n b, .n c]) => some (.AddEF a b c)
  | ("AddEFI", [.n a, .n b, .n c]) => some (.AddEFI a b c)
  | ("AddEI", [.n a, .n b, .g c]) => (ext c).map (.AddEI a b)
  | ("AddEFFI", [.n a, .n b, .g c]) => (ext c).map (.AddEFFI a b)
  | ("SubV", [.n a, .n b, .n c]) => some (.SubV a b c)
  | ("SubF", [.n a, .n b, .n c]) => some (.SubF a b c)
  | ("SubFI", [.n a, .n b, .n c]) => some (.SubFI a b c)
  | ("SubFIN", [.n a, .n b, .n c]) => some (.SubFIN a b c)
  | ("SubE", [.n a, .n b, .n c]) => some (.SubE a b c)
  | ("SubEF", [.n a, .n b, .n c]) => some (.SubEF a b c)
  | ("SubEI", [.n a, .n b, .g c]) => (ext c).map (.SubEI a b)
  | ("SubEIN", [.n a, .g b, .n c]) => (ext b).map (.SubEIN a · c)
  | ("MulV", [.n a, .n b, .n c]) => some (.MulV a b c)
  | ("MulVI", [.n a, .n b, .n c]) => some (.MulVI a b c)
  | ("MulF", [.n a, .n b, .n c]) => some (.MulF a b c)
  | ("MulFI", [.n a, .n b, .n c]) => some (.MulFI a b c)
  | ("MulE", [.n a, .n b, .n c]) => some (.MulE a b c)
  | ("MulEI", [.n a, .n b, .g c]) => (ext c).map (.MulEI a b)
  | ("MulEF", [.n a, .n b, .n c]) => some (.MulEF a b c)
  | ("DivFIN", [.n a, .n b, .n c]) => some (.DivFIN a b c)
  | ("DivF", [.n a, .n b, .n c]) => some (.DivF a b c)
  | ("DivEF", [.n a, .n b, .n c]) => some (.DivEF a b c)
  | ("DivE", [.n a, .n b, .n c]) => some (.DivE a b c)
  | ("DivEIN", [.n a, .g b, .n c]) => (ext b).map (.DivEIN a · c)
  | ("NegE", [.n a, .n b]) => some (.NegE a b)
  | ("CircuitNum2BitsV", [.n x, .n n, .g out]) => some (.CircuitNum2BitsV x n out.toList)
  | ("CircuitNum2BitsF", [.n x, .g out]) => some (.CircuitNum2BitsF x out.toList)
  | ("CircuitPoseidon2Permute", [.n a, .n b, .n c]) => some (.CircuitPoseidon2Permute a b c)
  | ("CircuitPoseidon2PermuteKoalaBear", [.g s]) => some (.CircuitPoseidon2PermuteKoalaBear s.toList)
  | ("CircuitSelectV", [.n b, .n x, .n y, .n o]) => some (.CircuitSelectV b x y o)
  | ("CircuitSelectF", [.n b, .n x, .n y, .n o]) => some (.CircuitSelectF b x y o)
  | ("CircuitSelectE", [.n b, .n x, .n y, .n o]) => some (.CircuitSelectE b x y o)
  | ("CircuitExt2Felt", [.n a, .n b, .n c, .n d, .n e, .n x]) => some (.CircuitExt2Felt a b c d e x)
  | ("AssertEqV", [.n a, .n b]) => some (.AssertEqV a b)
  | ("AssertEqVI", [.n a, .n b]) => some (.AssertEqVI a b)
  | ("AssertEqF", [.n a, .n b]) => some (.AssertEqF a b)
  | ("AssertEqFI", [.n a, .n b]) => some (.AssertEqFI a b)
  | ("AssertEqE", [.n a, .n b]) => some (.AssertEqE a b)
  | ("AssertNeF", [.n a, .n b]) => some (.AssertNeF a b)
  | ("AssertNeFI", [.n a, .n b]) => some (.AssertNeFI a b)
  | ("AssertNeE", [.n a, .n b]) => some (.AssertNeE a b)
  | ("AssertNeEI", [.n a, .g b]) => (ext b).map (.AssertNeEI a)
  | ("AssertEqEI", [.n a, .g b]) => (ext b).map (.AssertEqEI a)
  | ("PrintV", [.n a]) => some (.PrintV a)
  | ("PrintF", [.n a]) => some (.PrintF a)
  | ("PrintE", [.n a]) => some (.PrintE a)
  | ("WitnessVar", [.n a, .n i]) => some (.WitnessVar a i)
  | ("WitnessFelt", [.n a, .n i]) => some (.WitnessFelt a i)
  | ("WitnessExt", [.n a, .n i]) => some (.WitnessExt a i)
  | ("CircuitCommitVkeyHash", [.n a]) => some (.CircuitCommitVkeyHash a)
  | ("CircuitCommitCommittedValuesDigest", [.n a]) => some (.CircuitCommitCommittedValuesDigest a)
  | ("CircuitCommitVkRoot", [.n a]) => some (.CircuitCommitVkRoot a)
  | ("CircuitFelts2Ext", [.n a, .n b, .n c, .n d, .n e, .n x]) => some (.CircuitFelts2Ext a b c d e x)
  | ("CycleTrackerV2Enter", []) => some .CycleTrackerV2Enter
  | ("CycleTrackerV2Exit", []) => some .CycleTrackerV2Exit
  | ("ReduceE", [.n a]) => some (.ReduceE a)
  | ("CircuitFelt2Var", [.n a, .n b]) => some (.CircuitFelt2Var a b)
  | ("CircuitVar2FieldOrderLimbs", [.n a, .g limbs]) => some (.CircuitVar2FieldOrderLimbs a limbs.toList)
  | _ => none

def printArg : Arg → String
  | .ref (.var i) => s!"v {i}"
  | .ref (.felt i) => s!"f {i}"
  | .ref (.ext i) => s!"e {i}"
  | .ref (.backend i) => s!"t {i}"
  | .num n => s!".num {n}"

/-- A constraint in the form in which the probe prints it. -/
def printConstraint (c : Constraint) : String :=
  let args := c.args.map fun a => s!"[{String.intercalate ", " (a.map printArg)}]"
  let name := (((repr c.opcode).pretty.splitOn ".").getLast?).getD ""
  s!"⟨.{name}, [{String.intercalate ", " args}]⟩"

/-- An image in the form of the operations. -/
def printImage : zkm_recursion_core.compiler.Ir → Option String :=
  let e (c : zkm_recursion_core.compiler.Ext) := s!"⟨{c.c0}, {c.c1}, {c.c2}, {c.c3}, {c.c4}⟩"
  fun
  | .ImmF a c => s!".ImmF {a} {c}"
  | .ImmE a c => s!".ImmE {a} {e c}"
  | .AddF a b c => s!".AddF {a} {b} {c}"
  | .AddFI a b c => s!".AddFI {a} {b} {c}"
  | .AddE a b c => s!".AddE {a} {b} {c}"
  | .AddEF a b c => s!".AddEF {a} {b} {c}"
  | .AddEFI a b c => s!".AddEFI {a} {b} {c}"
  | .AddEI a b c => s!".AddEI {a} {b} {e c}"
  | .AddEFFI a b c => s!".AddEFFI {a} {b} {e c}"
  | .SubF a b c => s!".SubF {a} {b} {c}"
  | .SubFI a b c => s!".SubFI {a} {b} {c}"
  | .SubFIN a b c => s!".SubFIN {a} {b} {c}"
  | .SubE a b c => s!".SubE {a} {b} {c}"
  | .SubEF a b c => s!".SubEF {a} {b} {c}"
  | .SubEI a b c => s!".SubEI {a} {b} {e c}"
  | .SubEIN a b c => s!".SubEIN {a} {e b} {c}"
  | .MulF a b c => s!".MulF {a} {b} {c}"
  | .MulFI a b c => s!".MulFI {a} {b} {c}"
  | .MulE a b c => s!".MulE {a} {b} {c}"
  | .MulEI a b c => s!".MulEI {a} {b} {e c}"
  | .MulEF a b c => s!".MulEF {a} {b} {c}"
  | .DivE a b c => s!".DivE {a} {b} {c}"
  | .DivEIN a b c => s!".DivEIN {a} {e b} {c}"
  | .NegE a b => s!".NegE {a} {b}"
  | .CircuitV2Ext2Felt f x => s!".CircuitV2Ext2Felt ![{f 0}, {f 1}, {f 2}, {f 3}, {f 4}] {x}"
  | .AssertEqF a b => s!".AssertEqF {a} {b}"
  | .AssertEqFI a b => s!".AssertEqFI {a} {b}"
  | .AssertEqE a b => s!".AssertEqE {a} {b}"
  | .AssertEqEI a b => s!".AssertEqEI {a} {e b}"
  | .AssertNeE a b => s!".AssertNeE {a} {b}"
  | .AssertNeEI a b => s!".AssertNeEI {a} {e b}"
  | _ => none

def lines (path : String) : IO (Array String) := do
  return ((← IO.FS.readFile path).splitOn "\n").toArray.filter (!·.isEmpty)

def fail {α : Type} (message : String) : IO α := throw (IO.userError message)

def program (path : String) : IO (Array Ir) := do
  (← lines path).mapM fun line => match parse line with
    | some ir => return ir
    | none => fail s!"operation outside the model: {line}"

def runEmit (ops : Array Ir) (expected : Array String) (next : Nat) : IO Unit := do
  let mut k := 0
  let mut at' := 0
  for ir in ops do
    unless decide ir.Regular do fail s!"an irregular operation: {repr ir}"
    let (k', cs) := emit.one k ir
    for c in cs do
      unless expected[at']? = some (printConstraint c) do
        fail s!"opcode {at'}: the model emits {printConstraint c} and the backend {expected[at']?}"
      at' := at' + 1
    k := k'
  unless at' = expected.size && k = next do fail "the model emits fewer opcodes or constants"
  IO.println s!"PASS the backend model returns the {at'} opcodes of the whole circuit, and its {ops.size} operations are regular"

/-- The position of the last assignment of every name. -/
structure Last where
  felts : Std.HashMap Nat Nat := {}
  exts : Std.HashMap Nat Nat := {}
  vars : Std.HashMap Nat Nat := {}

def last (ops : Array Ir) : Last := Id.run do
  let mut m : Last := {}
  for (ir, i) in ops.zipIdx do
    for a in ir.writes.felts do m := { m with felts := m.felts.insert a i }
    for a in ir.writes.exts do m := { m with exts := m.exts.insert a i }
    for a in ir.writes.vars do m := { m with vars := m.vars.insert a i }
  return m

/-- No operation from the position `i` on assigns the name. -/
def before (m : Std.HashMap Nat Nat) (i a : Nat) : Bool := match m[a]? with
  | some j => decide (j < i)
  | none => true

/-- Why operation `i` is not one that the program carries with this image, or nothing. -/
def problem (ops : Array Ir) (m : Last) (i : Nat) (image : String) : Option String := Id.run do
  let some ir := ops[i]? | return some "no operation"
  unless (ir.core.bind printImage) = some image do return some "another image"
  unless ir.reads.typed m.exts.contains && ir.writes.typed m.exts.contains do return some "a name of two kinds"
  unless decide ir.writes.felts.Nodup do return some "a name that it assigns twice"
  unless ir.reads.felts.all (before m.felts i) && ir.reads.exts.all (before m.exts i) do
    return some "a name that it reads and that is assigned later"
  unless ir.writes.felts.all (m.felts[·]? = some i) && ir.writes.exts.all (m.exts[·]? = some i) do
    return some "a name that it assigns and that is assigned later"
  return none

def runCarries (ops : Array Ir) (numbers : Array String) (images : Array String) : IO Unit := do
  let m := last ops
  unless numbers.size = images.size do fail "other numbers of images"
  for (number, image) in numbers.zip images do
    let some i := number.toNat? | fail number
    if let some reason := problem ops m i image then fail s!"operation {i} for {image}: {reason}"
  IO.println s!"PASS the whole circuit carries the {images.size} operations of the certificate"

open zkm_recursion_gnark.circuit in
def runParts (ops : Array Ir) (layout : Array String) : IO Unit := do
  let rows ← layout.mapM fun line => (line.splitOn " ").mapM fun x => match x.toNat? with
    | some n => return n
    | none => fail s!"a number: {line}"
  let [c0, c1, c2, c3, c4, r0, r1, r2, r3, e0, e1, e2, e3, e4, e5, e6, e7] := rows[0]! | fail "a layout"
  let [key, commitment, ends, height] := rows[1]! | fail "the positions"
  let heights ← (rows.toList.drop 2).mapM fun
    | sum :: bits :: total :: h :: degree => return ((⟨degree, sum, bits, total⟩ : HeightNames), h)
    | _ => fail "a height"
  let x : Layout := ⟨c0, c1, c2, c3, c4, r0, r1, r2, r3, heights, e0, e1, e2, e3, e4, e5, e6, e7⟩
  let m := last ops
  let placed (name : String) (keep : Names) (at' : Nat) (part : List Ir) : IO Unit := do
    for (ir, i) in part.zipIdx do
      unless ops[at' + i]? = some ir do fail s!"{name}: operation {at' + i} is not {repr ir}"
    let stop := at' + part.length
    unless keep.felts.all (before m.felts stop) && keep.exts.all (before m.exts stop) &&
        keep.vars.all (before m.vars stop) do fail s!"{name}: a name is assigned later"
    IO.println s!"PASS the circuit has the {part.length} operations of the {name}"
  placed "template key" ⟨[x.start], [], [x.commitment]⟩ key x.keyPart
  placed "main commitment" ⟨List.range' x.observed 8, [], [x.root, x.preprocessed, x.commitment]⟩ commitment x.commitmentPart
  placed "public values and public inputs" ⟨x.publics, [], []⟩ ends x.endPart
  unless x.commitment ≠ x.constant && x.root < x.bits && x.observed + 8 ≤ x.bits && x.publics.all (· < x.state) &&
      x.digest + 8 ≤ x.state do fail "the names of the parts clash"
  unless height < 30 do fail "the row cube"
  let mut index : Std.HashMap String (Array Nat) := {}
  for (ir, i) in ops.zipIdx do
    if let some image := ir.core.bind printImage then
      index := index.insert image ((index[image]?.getD #[]).push i)
  for (names, h) in heights do
    unless names.degree.length = height + 1 && h < 2 ^ (height + 1) do fail "the length of a degree"
    for op in heightOps names h do
      let some image := printImage op | fail "an image"
      unless (index[image]?.getD #[]).any fun i => (problem ops m i image).isNone do
        fail s!"heights: the circuit does not carry {image}"
  IO.println s!"PASS the circuit compares the degrees of {heights.length} chips with constant heights"

def main (args : List String) : IO Unit := do
  match args with
  | ["emit", ops, constraints, next] =>
    let some n := (← IO.FS.readFile next).trimAscii.toString.toNat? | fail "a number"
    runEmit (← program ops) (← lines constraints) n
  | ["carries", ops, numbers, images] => runCarries (← program ops) (← lines numbers) (← lines images)
  | ["parts", ops, layout] => runParts (← program ops) (← lines layout)
  | _ => fail "expected emit, carries or parts with their files"
