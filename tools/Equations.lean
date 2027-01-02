import Projects.Ziren.ZkmRecursionCore.Model.Equations.Shard

/-! Find the equations of the shard verifier in an extracted program and write the certificate.

The arguments are the folder that the probe `extractor/equations.rs` fills, the name of a shard
proof, the prefix of its chips and the module to write. The run fails if the program lacks an
operation or an assertion of the equations. The certificate is checked by the kernel, so nothing
here is trusted: a wrong entry makes that check fail. This file is interpreted. -/
open zkm_recursion_core.equations zkm_recursion_core.fraction Spec.Ziren

namespace Certify

def p : Nat := 2130706433

abbrev Node := Nat × Nat × Nat

structure Gen where
  consts : Array Nat := #[]
  constIndex : Std.HashMap Nat Nat := {}
  nodes : Array Node := #[]
  index : Std.HashMap Node Nat := {}
  /-- Operands, node, rule, and the word of `regs`. -/
  ops : Array (Nat × Nat × Nat × Nat × Nat) := #[]
  regs : Std.HashMap Nat Nat := {}
  imms : Std.HashMap (Nat × Nat) Nat := {}
  facts : Std.HashMap Node Nat := {}
  /-- The entry of the first coordinate of a node. -/
  limbs : Std.HashMap Nat Nat := {}
  /-- An operation that reads the entry. -/
  readers : Std.HashMap Nat Nat := {}
  /-- The last assertion of equality in the extension by the node of its right operand. -/
  asserted : Std.HashMap Nat Nat := {}
  /-- The additions in the base field by the entries of their operands. -/
  sums : Std.HashMap (Nat × Nat) Nat := {}
  /-- Entries of the assertions, quotients and readers that the equations use. -/
  used : Std.HashSet Nat := {}
  /-- The entry of each operation. -/
  places : Array Nat := #[]
  hints : Array Nat := #[]

abbrev M := StateT Gen (Except String)

-- The state is changed in place. A copy of it that is still in use would copy the arrays.
def const (c : Nat) : M Node := modifyGet fun s =>
  match s.constIndex[c]? with
  | some i => ((0, i, 0), s)
  | none =>
    let i := s.consts.size
    ((0, i, 0), { s with consts := s.consts.push c, constIndex := s.constIndex.insert c i })

def val (n : Nat) : M (Option Nat) := modifyGet fun s =>
  let (o, x, _) := s.nodes[n]!
  (if o = 0 then some s.consts[x]! else none, s)

/-- Equal for both orders of a sum or product, and for a constant added or subtracted. -/
def key (n : Node) : M Node := do
  let (o, x, y) := n
  let shift (x c : Nat) : M Node := do
    let (_, i, _) ← const c
    return (6, x, i)
  match o with
  | 2 => match ← val x, ← val y with
    | some c, _ => shift y c
    | _, some c => shift x c
    | _, _ => return (2, min x y, max x y)
  | 3 => match ← val y with
    | some c => shift x ((p - c) % p)
    | none => return n
  | 4 => return (4, min x y, max x y)
  | _ => return n

def put (n : Node) : M Nat := do
  let k ← key n
  modifyGet fun s =>
    match s.index[k]? with
    | some i => (i, s)
    | none =>
      let i := s.nodes.size
      (i, { s with nodes := s.nodes.push n, index := s.index.insert k i })

def putConst (c : Nat) : M Nat := do put (← const c)

def compute (o a b : Nat) : Nat :=
  match o with
  | 2 => (a + b) % p
  | 3 => (a + p - b) % p
  | 4 => a * b % p
  | _ => (p - a) % p

/-- The node of an operation after the simplifications that `rule` accepts. -/
def apply (o x y : Nat) : M Nat := do
  let a ← val x
  let b ← val y
  if let (some a, some b) := (a, b) then return ← putConst (compute o a b)
  let negated (i : Nat) : M (Option Nat) := do
    let (c, z, _) := (← get).nodes[i]!
    return if c = 5 then some z else none
  match o with
  | 2 =>
    if b = some 0 then return x
    if a = some 0 then return y
    match ← negated y, ← negated x with
    | some z, _ => put (3, x, z)
    | _, some z => put (3, y, z)
    | _, _ => put (2, x, y)
  | 3 =>
    if b = some 0 then return x
    if a = some 0 then return ← put (5, y, 0)
    put (3, x, y)
  | 4 =>
    if a = some 0 || b = some 0 then return ← putConst 0
    if b = some 1 then return x
    if a = some 1 then return y
    put (4, x, y)
  | _ => put (5, x, 0)

/-- The rule by which the node `c` is the operation on `x` and `y`. -/
def rule (o x y c : Nat) : M Nat := do
  let a ← val x
  let b ← val y
  let d ← val c
  let n := (← get).nodes[c]!
  let negation (i : Nat) : M Node := return (← get).nodes[i]!
  if d.isSome && a.isSome && (o = 5 || b.isSome) then return 15
  if o = 5 then return 0
  let unit := some (if o = 4 then 1 else 0)
  let commutes := o = 2 || o = 4
  let opposite (e : Option Nat) (i : Nat) : M Bool := do
    match e, ← val i with
    | some e, some f => return (e + f) % p = 0
    | _, _ => return false
  let (k, z, w) := n
  if n = (o, x, y) then return 0
  if commutes && n = (o, y, x) then return 1
  if o = 4 && a = some 0 && d = some 0 then return 4
  if o = 4 && b = some 0 && d = some 0 then return 5
  if b = unit && c = x then return 2
  if commutes && a = unit && c = y then return 3
  if o = 3 && a = some 0 && k = 5 && z = y then return 3
  if o = 3 && k = 2 && z = x then if ← opposite b w then return 4
  if o = 2 && k = 3 && z = x then if ← opposite b w then return 4
  if o = 2 && k = 3 && z = y then if ← opposite a w then return 5
  if o = 2 && k = 3 && z = x && (← negation y) = (5, w, 0) then return 6
  if o = 2 && k = 3 && z = y && (← negation x) = (5, w, 0) then return 7
  throw s!"no rule for {o} on {x} and {y} at {c}"

/-! The trace -/

def push (x y node rule word : Nat) : M Nat := modifyGet fun s =>
  let i := s.ops.size
  (i, { s with ops := s.ops.push (x, y, node, rule, word) })

/-- The entry of a register, an input if no operation before defines it. -/
def register (r : Nat) : M Nat := do
  match (← get).regs[r]? with
  | some i => return i
  | none =>
    let n ← put (1, r, 0)
    let i ← push 0 0 n 0 (64 * r)
    modify fun s => { s with regs := s.regs.insert r i }
    return i

/-- The entry of a constant of the base field (form 1) or of the extension (form 2). -/
def immediate (form c : Nat) : M Nat := do
  match (← get).imms[(form, c)]? with
  | some i => return i
  | none =>
    let n ← putConst c
    let (_, at', _) ← const c
    let i ← push 0 0 n 0 (64 * at' + form)
    modify fun s => { s with imms := s.imms.insert (form, c) i }
    return i

/-- An operation as its number, its destination and its operands, which are registers or constants. -/
structure Op where
  form : Nat
  dst : Option Nat
  left : Nat ⊕ (Nat × Nat)
  right : Nat ⊕ (Nat × Nat)

def Op.reads (o : Op) : List Nat :=
  [o.left, o.right].filterMap fun | .inl r => some r | .inr _ => none

def code (form : Nat) : Nat := ((shape form).map Shape.code).getD 0

def record (o : Op) : M Unit := do
  let entry : Nat ⊕ (Nat × Nat) → M Nat := fun
    | .inl r => register r
    | .inr (f, c) => immediate f c
  let x ← entry o.left
  let y ← entry o.right
  let nx := (← get).ops[x]!.2.2.1
  let ny := (← get).ops[y]!.2.2.1
  let c := code o.form
  let word := 64 * o.dst.getD 0 + o.form
  let at' := (← get).ops.size
  let (left, right) := Trace.reader o.form
  if left then modify fun s => { s with readers := s.readers.insertIfNew x at' }
  if right then modify fun s => { s with readers := s.readers.insertIfNew y at' }
  let define (i : Nat) : M Unit := do
    let some d := o.dst | throw "an operation without a destination"
    if (← get).regs.contains d then throw s!"the register {d} is assigned twice or after a use"
    modify fun s => { s with regs := s.regs.insert d i }
  match c with
  | 1 => define (← push x y nx 0 word)
  | 6 => do
    let n ← put (1, o.dst.getD 0, 0)
    let i ← push x y n 0 word
    define i
    modify fun s => { s with facts := s.facts.insertIfNew (6, nx, ny) i }
  | 9 => do
    let n ← put (1, o.dst.getD 0, 0)
    let i ← push x y n 0 word
    define i
    modify fun s => { s with limbs := s.limbs.insert nx i }
  | 10 => do
    let n ← put (1, o.dst.getD 0, 0)
    define (← push x y n 0 word)
  | 7 | 8 => do
    let i ← push x y 0 0 word
    modify fun s => { s with facts := s.facts.insertIfNew (c, nx, ny) i }
    -- The last assertion, for a value that the program splits more than once.
    if o.form = 29 then modify fun s => { s with asserted := s.asserted.insert ny i }
  | _ => do
    let n ← apply c nx ny
    let r ← rule c nx ny n
    let i ← push x y n r word
    define i
    if o.form = 5 then modify fun s => { s with sums := s.sums.insertIfNew (x, y) i }

/-! The reader that leaves hints -/

def hint (h : Nat) : M Unit := modify fun s => { s with hints := s.hints.push h }

def show' (n : Nat) : M String := do
  let s ← get
  let rec go : Nat → Nat → String
    | 0, _ => "…"
    | d + 1, n =>
      let (o, x, y) := s.nodes[n]!
      match o with
      | 0 => toString s.consts[x]!
      | 1 => s!"r{x}"
      | 2 => s!"({go d x} + {go d y})"
      | 3 => s!"({go d x} - {go d y})"
      | 4 => s!"({go d x} * {go d y})"
      | _ => s!"(-{go d x})"
  return go 4 n

def use (i : Nat) : M Unit := do
  hint i
  modify fun s => { s with used := s.used.insert i }

instance : Arith M where
  op o x y := do
    let c ← apply o x y
    hint (16 * c + (← rule o x y c))
    return c
  con k := do
    let c ← putConst k
    hint c
    return c
  eq x y := do
    if x = y then hint 0
    else match (← get).facts[(7, x, y)]? <|> (← get).facts[(7, y, x)]? with
      | some i => use i
      | none => throw s!"the program does not assert {← show' x} = {← show' y}"
  ne x y := do
    match (← get).facts[(8, x, y)]? with
    | some i => use i
    | none => throw s!"the program does not assert {← show' x} ≠ {← show' y}"
  quot x y := do
    match (← get).facts[(6, x, y)]? with
    | some i =>
      let some j := (← get).readers[i]? | throw s!"no operation reads the quotient of {← show' x} by {← show' y}"
      use i
      use j
      return (← get).ops[i]!.2.2.1
    | none => throw s!"the program does not divide {← show' x} by {← show' y}"
  limb x := do
    match (← get).limbs[x]? with
    | some i =>
      use i
      return (← get).ops[i]!.2.2.1
    | none =>
      -- Without the coordinate instruction: the assertion that `x` is the sum of its coordinates
      -- times base field values, and the additions that read these values in the base field.
      let err := s!"the program does not split {← show' x}"
      let s ← get
      let some q := s.asserted[x]? | throw err
      let form (i : Nat) := s.ops[i]!.2.2.2.2 % 64
      let left (i : Nat) := s.ops[i]!.1
      let right (i : Nat) := s.ops[i]!.2.1
      let skip (i : Nat) : Nat := Id.run do
        let mut i := i
        for _ in [0:8] do
          if form i = 8 then i := left i
        return i
      let mut a := skip (left q)
      let mut adds := #[]
      let mut ms := #[]
      for _ in [0:5] do
        unless form a = 7 do throw err
        adds := adds.push a
        ms := ms.push (right a)
        a := skip (left a)
      let sums' := adds.reverse.toList
      let products := ms.reverse.toList
      let ks := (products.drop 1).map left
      -- The first product is with one and the others with the coordinates in order.
      unless (← val s.ops[left products[0]!]!.2.2.1) == some 1 do throw err
      for (k, i) in ks.zipIdx do
        unless form k = 37 && (← val s.ops[left k]!.2.2.1) == some (i + 1) do throw err
      let felts := (products.map right).toArray
      let pairs := [(felts[0]!, felts[1]!), (felts[2]!, felts[3]!), (felts[4]!, felts[4]!)]
      let mut ss := #[]
      for pair in pairs do
        match s.sums[pair]? with
        | some i => ss := ss.push i
        | none => throw err
      use q
      for i in sums' ++ products ++ ks do hint i
      for i in ss do use i
      return s.ops[felts[0]!]!.2.2.1
  guard b := unless b do throw "a shape of the proof does not fit"

def reading (x : M α) : M (α × Array Nat) := do
  modify fun s => { s with hints := #[] }
  let a ← x
  return (a, (← get).hints)

/-! Files -/

def words (line : String) : List String := (line.splitOn " ").filter (!·.isEmpty)

def nat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"not a number: {s}"

/-- Read one operation. An operation that the equations do not use, and one with a constant
outside the base field, gives nothing. -/
def parse (line : String) : Except String (Option Op) := do
  if line.startsWith ".CircuitV2Ext2Felt" then
    let parts := (line.splitOn "]").map fun s => words (s.map fun c => if c.isDigit then c else ' ')
    let [_ :: _ :: outs, [x]] := parts | throw s!"cannot read {line}"
    let ds ← outs.mapM nat
    let d :: _ := ds | throw s!"cannot read {line}"
    unless ds == (List.range 5).map (d + ·) do throw s!"coordinates in other registers: {line}"
    return some ⟨36, some d, .inl (← nat x), .inl (← nat x)⟩
  -- A coordinate of the extension after the first.
  if line.startsWith ".ImmE " then
    let clean := line.map fun c => if c = '⟨' || c = '⟩' || c = ',' then ' ' else c
    if let [_, d, "0", a, b, c, f] := words clean then
      let cs := [a, b, c, f]
      if cs.count "1" == 1 && cs.count "0" == 3 then
        return some ⟨37, some (← nat d), .inr (1, cs.idxOf "1" + 1), .inr (1, cs.idxOf "1" + 1)⟩
  let clean := line.map fun c => if c = '⟨' || c = '⟩' || c = ',' then ' ' else c
  match words clean with
  | [] => return none
  | name :: args =>
    let form := match name with
      | ".ImmF" => 3 | ".ImmE" => 4 | ".AddF" => 5 | ".AddFI" => 6 | ".AddE" => 7 | ".AddEI" => 8
      | ".AddEF" => 9 | ".AddEFI" => 10 | ".AddEFFI" => 11 | ".SubF" => 12 | ".SubFI" => 13
      | ".SubFIN" => 14 | ".SubE" => 15 | ".SubEI" => 16 | ".SubEIN" => 17 | ".SubEF" => 18
      | ".SubEFI" => 19 | ".MulF" => 20 | ".MulFI" => 21 | ".MulE" => 22 | ".MulEI" => 23
      | ".MulEF" => 24 | ".MulEFI" => 25 | ".NegF" => 26 | ".NegE" => 27 | ".DivE" => 28
      | ".AssertEqE" => 29 | ".AssertEqEI" => 30 | ".AssertNeE" => 31 | ".AssertNeEI" => 32
      | ".DivEIN" => 33 | ".AssertEqF" => 34 | ".AssertEqFI" => 35 | _ => 0
    let some s := shape form | return none
    let mut rest ← args.mapM nat
    let mut dst := none
    if s.kind = .reg then
      dst := rest.head?
      rest := rest.tail
    let mut operands := #[]
    let kinds := if form ≤ 4 || s.code = 5 then [s.left] else [s.left, s.right]
    for k in kinds do
      match k, rest with
      | .reg, r :: t => operands := operands.push (Sum.inl r); rest := t
      | .base, c :: t => operands := operands.push (Sum.inr (1, c)); rest := t
      | .ext, c :: 0 :: 0 :: 0 :: 0 :: t => operands := operands.push (Sum.inr (2, c)); rest := t
      | .ext, _ => return none
      | _, _ => throw s!"cannot read {line}"
    unless rest.isEmpty do throw s!"cannot read {line}"
    let left := operands[0]!
    return some ⟨form, dst, left, operands.getD 1 left⟩

/-- The operations on which those with the positions `roots` depend, and these. The data of the
proof is cut: an operation that computes it, such as the one that assembles a sample, is not part
of the trace. -/
def slice (data : Std.HashSet Nat) (roots : Nat → Bool) (ops : Array Op) : Array Op := Id.run do
  let mut needed : Std.HashSet Nat := {}
  let mut out := #[]
  for (o, i) in ops.zipIdx.reverse do
    let keep := roots i || match o.dst with
      | none => false
      | some d => needed.contains d && !data.contains d
    if keep then
      out := out.push o
      for r in o.reads do needed := needed.insert r
  return out.reverse

/-! Records -/

structure Chip where
  name : String
  sends : Nat
  receives : Nat
  openings : Openings Nat

/-- The registers of the jagged reduction, with the position of each chip whose columns it opens. -/
def parseReduction (lines : List (String × List String)) (samples : List Nat) (openings : List (Openings Nat)) :
    Except String (List (Jagged.Columns Nat) × Jagged.Reduction Nat × List (Bool × Nat)) := do
  let all (tag : String) : Except String (List (List Nat)) :=
    (lines.filter fun l => l.1 == tag).mapM fun l => l.2.mapM nat
  let cells ← all "cells"
  let flat := cells.flatten
  let mut columns := #[]
  let mut start := 0
  for round in ← all "columns" do
    let [stop, pad] := round | throw "a round of columns"
    columns := columns.push (⟨(flat.drop start).take (stop - start), pad⟩ : Jagged.Columns Nat)
    start := stop
  unless start = flat.length do throw "columns outside the rounds"
  let [cols] ← all "cols" | throw "the column point"
  let [c₁, c₂] ← all "claim" | throw "the claims of the reduction"
  let [p₁, p₂] ← all "point" | throw "the points of the reduction"
  let [v₁, v₂] ← all "value" | throw "the values of the reduction"
  let [[expected]] ← all "expected" | throw "the opening"
  let polys ← all "poly"
  let rest := samples.drop cols.length
  unless samples.take cols.length == cols do throw "another column point"
  if rest.length < polys.length then throw "too few samples in the reduction"
  let rounds := List.zipWith (fun c a => (⟨c, a⟩ : Round Nat)) polys rest
  let order ← cells.mapM fun xs => do
    match openings.findIdx? (·.main == xs), openings.findIdx? (·.prep == xs) with
    | some i, _ => pure (false, i)
    | _, some i => pure (true, i)
    | _, _ => throw "columns that no chip opens"
  let outer : Jagged.Sum Nat := ⟨c₁.headD 0, v₁.headD 0, p₁, rounds.take p₁.length⟩
  let inner : Jagged.Sum Nat := ⟨c₂.headD 0, v₂.headD 0, p₂, rounds.drop p₁.length⟩
  return (columns.toList, ⟨cols, outer, inner, expected⟩, order)

/-- The registers of the data of a shard proof. -/
def parseRoles (lines : List (String × List String)) :
    Except String (Data Nat × List Chip × List (Bool × Nat) × List (List Nat)) := do
  let cut := lines.takeWhile fun l => l.1 != "zerocheck"
  let rest := lines.dropWhile fun l => l.1 != "zerocheck"
  let last := rest.dropWhile fun l => l.1 != "reduction"
  let late ← (last.filter (·.1 == "sample")).mapM fun l => match l.2 with
    | [x] => nat x
    | _ => throw "a sample"
  let rest := rest.takeWhile fun l => l.1 != "reduction"
  let all (ls : List (String × List String)) (tag : String) : Except String (List (List Nat)) :=
    (ls.filter fun l => l.1 == tag).mapM fun l => l.2.mapM nat
  let one (ls : List (String × List String)) (tag : String) : Except String (List Nat) := do
    match ← all ls tag with
    | [x] => return x
    | _ => throw s!"expected one record {tag}"
  let single (ls : List (String × List String)) (tag : String) : Except String Nat := do
    match ← one ls tag with
    | [x] => return x
    | _ => throw s!"expected one value in {tag}"
  let height ← single cut "rows"
  let interactions ← single cut "interactions"
  let seedCount ← single cut "seeds"
  let mut samples ← (← all cut "sample").mapM fun | [x] => pure x | _ => throw "a sample"
  let take (n : Nat) (xs : List Nat) : Except String (List Nat × List Nat) :=
    if xs.length < n then throw "too few samples" else return (xs.take n, xs.drop n)
  let (first, s) ← take (1 + seedCount) samples
  let (point, s) ← take (interactions + 1) s
  samples := s
  -- The messages of the layers come in order: a claim, the polynomials, the point, the value and the ends.
  let messages := cut.filter fun l => ["claim", "poly", "point", "value", "layer"].contains l.1
  let mut layers := #[]
  let mut polys : Array (List Nat) := #[]
  let mut claim := 0
  let mut pt := []
  let mut value := 0
  for (tag, xs) in messages do
    let xs ← xs.mapM nat
    match tag with
    | "claim" => claim := xs.headD 0; polys := #[]
    | "poly" => polys := polys.push xs
    | "point" => pt := xs
    | "value" => value := xs.headD 0
    | _ =>
      let (mix, s) ← take 1 samples
      let (alphas, s) ← take polys.size s
      let (last, s) ← take 1 s
      samples := s
      let [n₀, n₁, d₀, d₁] := xs | throw "a layer"
      let rounds := List.zipWith (fun c a => (⟨c, a⟩ : Round Nat)) polys.toList alphas
      layers := layers.push
        (⟨mix.headD 0, claim, rounds, pt, value, n₀, n₁, d₀, d₁, last.headD 0⟩ : Logup.Layer Nat)
  unless samples.isEmpty do throw "too many samples in LogUp"
  let names := (cut.filter (·.1 == "chip")).map fun l => l.2.headD ""
  unless names == (rest.filter (·.1 == "chip")).map (fun l => l.2.headD "") do throw "other chips in the zerocheck"
  let numbers (tag : String) : Except String (List Nat) := do
    (← all cut tag).mapM fun | [x] => pure x | _ => throw tag
  let sends ← numbers "sends"
  let receives ← numbers "receives"
  let degree ← all cut "degree"
  unless degree == (← all rest "degree") do throw "other heights in the zerocheck"
  let fullPrep ← all cut "prepFull"
  let fullMain ← all cut "mainFull"
  unless fullPrep == (← all rest "prepFull") && fullMain == (← all rest "mainFull") do
    throw "other LogUp openings in the zerocheck"
  let prep ← all rest "prep"
  let main ← all rest "main"
  let row ← one cut "row"
  unless row == (← one rest "row") do throw "another LogUp point in the zerocheck"
  let heights ← (← all cut "height").mapM fun | [x] => pure x | _ => throw "a height"
  let bits ← all cut "bits"
  let n := names.length
  unless [sends.length, receives.length, degree.length, fullPrep.length, fullMain.length, prep.length,
      main.length, heights.length, bits.length].all (· == n) do throw "a chip without a record"
  let chips := (List.range n).map fun i =>
    (⟨names[i]!, sends[i]!, receives[i]!,
      ⟨degree[i]!, prep[i]!, main[i]!, fullPrep[i]!, fullMain[i]!⟩⟩ : Chip)
  let after ← (← all rest "sample").mapM fun | [x] => pure x | _ => throw "a sample"
  let coeffs ← all rest "poly"
  let (three, s) ← take 3 after
  let (alphas, s) ← take coeffs.length s
  -- The column point is sampled before the reduction is recorded.
  let (columns, reduction, order) ← parseReduction last (s ++ late) (chips.map Chip.openings)
  let rounds := List.zipWith (fun c a => (⟨c, a⟩ : Round Nat)) coeffs alphas
  let some r := rounds.head? | throw "no zerocheck message"
  let [folding, batch, mix] := three | throw "no zerocheck samples"
  let proof : Zero.Proof Nat := ⟨← one rest "point", ← single rest "claim", ← single rest "value", r,
    rounds.tail, batch, mix, none⟩
  let data : Data Nat := ⟨height, interactions, first.headD 0, first.tail, ← one cut "numerator",
    ← one cut "denominator", point, layers.toList, row, folding, ← one rest "publics",
    chips.map Chip.openings, proof, columns, reduction, heights⟩
  return (data, chips, order, bits)

/-- The fields of an exported folder. -/
def fields (text : String) : Std.HashMap String String :=
  let parts := (text.splitOn " := ").toArray
  (List.range (parts.size - 1)).foldl (fun m i =>
    let name := ((parts[i]!.splitOn " ").getLastD "").trimAscii.toString
    let value := String.intercalate "\n" ((parts[i + 1]!.splitOn "\n").dropLast)
    m.insert name (if value.isEmpty then parts[i + 1]! else value)) {}

def hex (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

/-- The leaves of a tree in order. -/
def treeLeaves (s : String) : Array Nat :=
  ((s.splitOn ".leaf ").tail.map fun part =>
    let digits := (part.takeWhile fun c => c != ')').toString
    if digits.startsWith "0x" then hex (digits.drop 2).toString else digits.toNat?.getD 0).toArray

/-- Word `i` of a table as its code, its rule and its fields. -/
def readWord (bits count : Nat) (leaves : Array Nat) (i : Nat) : Nat × List Nat :=
  let width := 8 + bits * count
  let w := (leaves.getD (i / 256) 0 >>> (width * (i % 256))) % 2 ^ width
  (w % 16, (List.range count).map fun j => (w >>> (8 + bits * j)) % 2 ^ bits)

def header (s : String) : Nat × Nat :=
  let parts := ((s.replace "⟨" "").splitOn ", ").map fun x => x.trimAscii.toString.toNat?.getD 0
  (parts.getD 0 0, parts.getD 1 0)

/-- The nodes of the entries of a table, with their rules, and the node of its result. -/
def fold (f : Std.HashMap String String) (table size out : String) (slot : Nat → Nat → Option Nat) :
    M (Array (Nat × Nat) × Nat) := do
  let get (k : String) : M String := match f[k]? with
    | some v => return v
    | none => throw s!"no field {k}"
  let number (k : String) : M Nat := return (← get k).trimAscii.toString.toNat?.getD 0
  let text ← get table
  let (size', count) := header text
  let leaves := treeLeaves text
  let consts := treeLeaves (← get "consts")
  let mut map : Array (Nat × Nat) := #[]
  for i in List.range (← number size) do
    let (code, args) := readWord size' count leaves i
    let x := args.getD 0 0
    let y := args.getD 1 0
    let entry ← match code with
      | 0 => do
        let c := (consts.getD (x / 256) 0 >>> (32 * (x % 256))) % 2 ^ 32
        pure (0, ← putConst c)
      | 1 => match slot y x with
        | some c => pure (0, c)
        | none => throw s!"an input {y} {x} outside the openings"
      | _ => do
        let a := map[x]!.2
        let b := if code = 5 then a else map[y]!.2
        let c ← apply code a b
        pure (← rule code a b c, c)
    map := map.push entry
  return (map, map[← number out]!.2)

/-! Output -/

def width (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

def tree (word : Nat) (xs : Array Nat) : String := Id.run do
  let count := max 1 ((xs.size + 255) / 256)
  let depth := width (count - 1)
  let mut level := #[]
  for j in List.range (2 ^ depth) do
    let mut w := 0
    for i in (List.range (min 256 (xs.size - 256 * j))).reverse do
      w := (w <<< word) + xs[256 * j + i]!
    level := level.push s!"(.leaf 0x{String.ofList (Nat.toDigits 16 w)})"
  -- Bit `k + 8` of an index chooses at depth `k`, the highest first.
  for _ in List.range depth do
    level := (Array.range (level.size / 2)).map fun i => s!"(.node {level[2 * i]!}\n{level[2 * i + 1]!})"
  return s!"{depth}, {level[0]!}"

def pack (bits : Nat) (code rule : Nat) (fields : List Nat) : Nat :=
  code + 16 * rule + 256 * (fields.foldr (fun x n => x + n * 2 ^ bits) 0)

def table (bits count : Nat) (rows : Array (Nat × Nat × List Nat)) : String :=
  s!"⟨{bits}, {count}, {tree (8 + bits * count) (rows.map fun (c, r, xs) => pack bits c r xs)}⟩"

def consts (xs : Array Nat) : String := s!"⟨{tree 32 xs}⟩"

def printForm (f : Form Col) : String :=
  let term : Col × Nat → String := fun
    | (.prep i, w) => s!"(.prep {i}, {w})"
    | (.main i, w) => s!"(.main {i}, {w})"
  s!"⟨{f.const}, [{String.intercalate ", " (f.terms.map term)}]⟩"

def printLookup (x : Lookup Col) : String :=
  s!"⟨{x.send}, {x.kind}, {printForm x.mult}, [{String.intercalate ", " (x.values.map printForm)}]⟩"

def printRound (r : Round Nat) : String := s!"⟨{r.coeffs}, {r.alpha}⟩"

def printLayer (l : Logup.Layer Nat) : String :=
  s!"⟨{l.mix}, {l.claim}, [{String.intercalate ", " (l.rounds.map printRound)}],\n    {l.point}, {l.value}, {l.n₀}, {l.n₁}, {l.d₀}, {l.d₁}, {l.t}⟩"

def printSum (s : Jagged.Sum Nat) : String :=
  s!"⟨{s.claim}, {s.value}, {s.point},\n    [{String.intercalate ",\n    " (s.rounds.map printRound)}]⟩"

def printOpenings (o : Openings Nat) : String :=
  s!"⟨{o.degree},\n    {o.prep},\n    {o.main},\n    {o.fullPrep},\n    {o.fullMain}⟩"

def printData (d : Data Nat) (openings : List String) : String :=
  let q := d.proof
  s!"\{
  height := {d.height}
  interactions := {d.interactions}
  α := {d.α}
  seeds := {d.seeds}
  nums := {d.nums}
  dens := {d.dens}
  point := {d.point}
  layers := [{String.intercalate ",\n   " (d.layers.map printLayer)}]
  row := {d.row}
  folding := {d.folding}
  publics := {d.publics}
  openings := [{String.intercalate ", " openings}]
  columns := [{String.intercalate ",\n   " (d.columns.map fun c => s!"⟨{c.cells}, {c.pad}⟩")}]
  reduction := ⟨{d.reduction.cols}, {printSum d.reduction.outer}, {printSum d.reduction.inner}, {d.reduction.expected}⟩
  heights := {d.heights}
  proof := ⟨{q.point}, {q.claim}, {q.value}, {printRound q.first},
    [{String.intercalate ",\n    " (q.rounds.map printRound)}], {q.batch}, {q.mix}, none⟩ }"

def parseLookup (line : String) : Except String (Lookup Col) := do
  let some (send :: kind :: count :: rest) := (words line).mapM String.toNat? | throw "a lookup"
  let mut rest := rest
  let mut forms : Array (Form Col) := #[]
  for _ in List.range (count + 1) do
    let c :: n :: t := rest | throw "a lookup"
    rest := t
    let mut terms := #[]
    for _ in List.range n do
      let side :: i :: w :: t := rest | throw "a lookup"
      rest := t
      terms := terms.push ((if side = 0 then Col.prep i else Col.main i), w)
    forms := forms.push ⟨c, terms.toList⟩
  unless rest.isEmpty do throw "a lookup"
  let some mult := forms[0]? | throw "a lookup"
  return ⟨send = 1, kind, mult, forms.toList.tail⟩

def read (path : System.FilePath) : IO String := IO.FS.readFile path

def lines (text : String) : List String := (text.splitOn "\n").filter (!·.isEmpty)

structure Input where
  program : List String
  roles : List String
  publics : List (Lookup Col)
  /-- Tables and lookups by chip. -/
  folder : String → String
  lookups : String → List (Lookup Col)

/-- The text of the certificate and the operations of its trace. -/
def certify (input : Input) (full : Bool) : Except String String := do
  let roles := input.roles.map fun l => match words l with
    | tag :: xs => (tag, xs)
    | [] => ("", [])
  let (registers, chips, order, digits) ← parseRoles roles
  let ops := ((← input.program.mapM parse).filterMap id).toArray
  -- An observed height is computed by the program, so it is no input.
  let inputs := { registers with heights := [] }
  let data := Std.HashSet.ofList (inputs.items ++ digits.flatten)
  let split := ops.any fun o => o.form = 36 || o.form = 37
  let registers := if split then registers else { registers with heights := [] }
  let job (ops : Array Op) (full : Bool) : M String := do
    let _ ← putConst 0
    let _ ← putConst 1
    for r in inputs.items ++ digits.flatten do let _ ← register r
    for o in ops do
      record o
      modify fun s => { s with places := s.places.push (s.ops.size - 1) }
    let s ← get
    let node (r : Nat) : Nat := s.ops[s.regs[r]!]!.2.2.1
    for r in registers.heights do
      match s.regs[r]? with
      | some i => modify fun s => { s with used := s.used.insert i }
      | none => throw "the program does not compute an observed height"
    let d := registers.map node
    let bs := digits.map (·.map node)
    let mut entries : Array (Entry × String) := #[]
    for (c, o) in chips.zip d.openings do
      let text := input.folder c.name
      let f := fields text
      let (opened, air) ← fold f "opened" "openedSize" "openedOut" (Fold.slot d.folding o.prep o.main d.publics)
      let (padded, padding) ← fold f "padded" "paddedSize" "paddedOut" (Fold.slot d.folding [] [] d.publics)
      let lookups := input.lookups c.name
      unless lookups.length = c.sends + c.receives do throw s!"other lookups of {c.name}"
      let bits := width ((← get).nodes.size)
      let show' (m : Array (Nat × Nat)) := table bits 1 (m.map fun (r, n) => (0, r, [n]))
      let blank : Lib.StraightLine.Table := ⟨0, 0, 0, .leaf 0⟩
      let size (k : String) := ((f[k]?.getD "").trimAscii.toString.toNat?).getD 0
      let none : zkm_recursion_core.Folder := {
        prepWidth := size "prepWidth", mainWidth := size "mainWidth",
        consts := ⟨0, .leaf 0⟩, native := blank, size := 0, reps := none, count := 0, steps := blank,
        alpha := 0, start := 0, opened := blank, openedSize := 0, openedOut := 0, zero := blank,
        zeroMap := blank, zeroSteps := blank, zeroAlpha := 0, zeroStart := 0, padded := blank,
        paddedSize := 0, paddedOut := 0 }
      entries := entries.push (⟨⟨none, blank, blank⟩, lookups, air, padding⟩,
        s!"⟨⟨tables.{c.name},\n  {show' opened},\n  {show' padded}⟩,\n  lookups.{c.name}, {air}, {padding}⟩")
    let es := entries.toList.map Prod.fst
    let cs := List.zipWith Certificate.chip es d.openings
    let sources := List.zipWith (fun (e : Entry) (o : Openings Nat) =>
      (⟨o.degree, o.fullPrep, o.fullMain, e.lookups⟩ : Source)) es d.openings
    let (_, zeroHints) ← reading (zerocheck (Certificate.domain Certificate.generator Certificate.sixteenth)
      d.height d.row cs d.proof)
    -- The digest is read without its last test, which compares it with the result itself.
    let (digest, _) ← reading (do
      let nul ← Arith.con (m := M) 0
      let one ← Arith.con (m := M) 1
      let βs ← zkm_recursion_core.equations.table [one] d.seeds
      publics d.α βs nul (Source.read nul ⟨[], [], d.publics, []⟩) nul input.publics)
    let (_, digestHints) ← reading (zkm_recursion_core.equations.digest (m := M) d.α d.seeds d.publics input.publics digest)
    let count := (sources.map fun s => s.lookups.length).sum
    let (_, logupHints) ← reading (logup (m := M) d.interactions d.height d.α d.seeds
      ⟨d.nums, d.dens, List.replicate count false, false, digest, d.point⟩ d.layers d.row sources)
    let (_, reductionHints) ← reading (reduction (m := M) d.columns d.reduction)
    -- Only a program with the coordinate instruction has heights to read.
    let (_, heightHints) ← reading (if split then heights (m := M) d.openings bs d.heights else pure ())
    let s ← get
    let bits := width (max s.nodes.size (max s.ops.size (s.nodes.foldl (fun n (o, x, _) =>
      if o = 1 then max n x else n) s.consts.size)))
    let opBits := width (max s.nodes.size s.ops.size)
    let nodes := table bits 2 (s.nodes.map fun (o, x, y) => (o, 0, [x, y]))
    let rows := table opBits 3 (s.ops.map fun (x, y, n, r, _) => (0, r, [x, y, n]))
    let regs := consts (s.ops.map fun (_, _, _, _, w) => w)
    let head := s!"-- {s.ops.size} entries, {s.nodes.size} nodes, {zeroHints.size + digestHints.size + logupHints.size + reductionHints.size + heightHints.size} steps\n"
    if !full then return head
    let names := List.range entries.size
    let list (f : Nat → String) := String.intercalate ", " (names.map f)
    let tables := chips.map fun c =>
      let body := String.intercalate "\n" ((input.folder c.name).splitOn "\n").tail
      s!"def {c.name} : Folder where\n{body}\n"
    let printLookups (name : String) (xs : List (Lookup Col)) :=
      s!"def {name} : List (fraction.Lookup Col) := [{String.intercalate ",\n  " (xs.map printLookup)}]\n\n"
    return head ++ s!"namespace tables
{String.join tables}end tables

namespace lookups
{printLookups "publics" input.publics}{String.join (chips.map fun c => printLookups c.name (input.lookups c.name))}end lookups

def trace : Trace where
  consts := {consts s.consts}
  nodes := {nodes}
  size := {s.ops.size}
  ops := {rows}
  regs := {regs}

def zeroHints : Consts := {consts zeroHints}

def digestHints : Consts := {consts digestHints}

def logupHints : Consts := {consts logupHints}

def reductionHints : Consts := {consts reductionHints}

def heightHints : Consts := {consts heightHints}

{String.join (d.openings.zipIdx.map fun (o, i) => s!"def opening{i} : Openings Nat := {printOpenings o}\n\n")}def data : Data Nat :=
  {printData d (names.map fun i => s!"opening{i}")}

{String.join (entries.toList.zipIdx.map fun (e, i) => s!"def entry{i} : Entry := {e.2}\n\n")}def certificate : Certificate where
  trace := trace
  zeroHints := zeroHints
  digestHints := digestHints
  logupHints := logupHints
  reductionHints := reductionHints
  heightHints := heightHints
  order := {order}
  data := data
  bits := {bs}
  observed := {registers.heights.map fun r => s.regs[r]!}
  digest := {digest}
  entries := [{list fun i => s!"entry{i}"}]
  publics := lookups.publics

theorem trace_checked : trace.Checked := by unfold Trace.Checked; kernel_below

{String.join (names.map fun i => s!"theorem fold{i} : Fold.Checked trace data.folding data.publics entry{i}.fold
    (Certificate.chip entry{i} opening{i}) := by fold_checked

")}theorem checked : certificate.Checked where
  trace := trace_checked
  inputs := by decide +kernel
  observed := by decide +kernel
  count := by decide +kernel
  folds := {String.join (names.map fun i => s!"forall_zip fold{i} (")}forall_zip_nil{String.join (names.map fun _ => ")")}
  zero := by decide +kernel
  digest := by decide +kernel
  logup := by decide +kernel
  columns := by decide +kernel
  reduction := by decide +kernel
"  ++ (if !split then "" else s!"
theorem heights : certificate.Heights where
  heights := by decide +kernel
  cube := by decide +kernel
") ++ s!"
{String.join ((chips.zip names).map fun (c, i) => s!"theorem tables{i} : tables.{c.name}.Checked := by folder_checked

")}theorem conforms : ∀ m ∈ certificate.members, m.tables.Checked :=
  {String.join (names.map fun i => s!"forall_member tables{i} (")}forall_member_nil{String.join (names.map fun _ => ")")}

/-- On registers on which the operations of the trace hold, the shard proof passes the native check. -/
theorem native \{perm : (Fin 16 → Spec.Ziren.Machine.Base) → Fin 16 → Spec.Ziren.Machine.Base}
    \{pv : Fin 8 → Spec.Ziren.Machine.Base} \{ρ : Nat → Spec.Ziren.Machine.Block Spec.Ziren.Machine.Base}
    \{live : zkm_recursion_core.compiler.Arg → Prop} (holds : Runs certificate.trace perm pv ρ live)
    (read : ∀ i j, certificate.trace.reads i j = true → live (.reg (certificate.trace.reg i))) :
    Native omega certificate.members certificate.publics certificate.order
      (certificate.registers.map fun r => Spec.Ziren.Machine.element (ρ r)) :=
  certificate_native checked conforms holds read
"
  -- The data is cut already here, so that a quotient or a reader is not one of its registers.
  let all := ops.filter fun o => match o.dst with
    | some d => !data.contains d
    | none => true
  let (_, s) ← (job all false).run {}
  let roots := Std.HashSet.ofList ((List.range s.places.size).filter fun i => s.used.contains s.places[i]!)
  let (text, _) ← (job (slice data roots.contains all) full).run {}
  return text

end Certify

open Certify in
def main (args : List String) : IO UInt32 := do
  let dir :: name :: machine :: output := args | throw (IO.userError "expected a folder, a proof and a machine")
  let dir : System.FilePath := dir
  let roles := lines (← read (dir / s!"{name}.roles"))
  let chips := (roles.filter (·.startsWith "chip ")).map fun l => (l.drop 5).toString
  let mut folders : Std.HashMap String String := {}
  let mut lookups : Std.HashMap String (List (Lookup Col)) := {}
  let parse (path : System.FilePath) : IO (List (Lookup Col)) := do
    IO.ofExcept ((lines (← read path)).mapM parseLookup)
  for c in chips do
    unless folders.contains c do
      folders := folders.insert c (← read (dir / s!"{machine}.{c}.folder"))
      lookups := lookups.insert c (← parse (dir / s!"{machine}.{c}.lookups"))
  let publics ← if machine = "core" then parse (dir / "public.lookups") else pure []
  let input : Input := ⟨(← ["start", "logup", "zero", "jagged"].mapM fun part => return lines (← read (dir / s!"{name}.{part}"))).flatten, roles,
    publics, fun c => folders[c]?.getD "", fun c => lookups[c]?.getD []⟩
  match certify input !output.isEmpty with
  | .error e =>
    IO.eprintln s!"{name}: {e}"
    return 1
  | .ok text =>
    match output with
    | [] => IO.print text
    | path :: _ => IO.FS.writeFile path text
    return 0
