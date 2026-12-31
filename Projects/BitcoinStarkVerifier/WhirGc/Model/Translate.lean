import Projects.BitcoinStarkVerifier.WhirGc.Model.Library
import Projects.BitcoinStarkVerifier.WhirGc.Spec.Program

/-! The translation of a tape into a circuit. The definitions follow
binary_tape.rs and issue the same gates in the same order. -/
open whir_gc.binary_tape
open Plonky3Lean.Spec.KoalaBear

namespace BitcoinTape

/-! ### Liveness -/

/-- Operations without a condition. -/
def TOp.isPure : TOp → Bool
  | .input _ | .add .. | .mul .. | .square _ | .toBytes _ | .transpose _ => true
  | _ => false

/-- Mark the variables among some operands. Bit `v` stands for variable `v`. -/
def mark (needed : Nat) : List Opd → Nat
  | [] => needed
  | .var v :: rest => mark (needed ||| 1 <<< v) rest
  | .const _ :: rest => mark needed rest

/-- The backward pass of `live_ops`. It returns the live operations and the
variables they read. `base` counts the variables defined before. -/
def liveFrom (base : Nat) : List TOp → List Bool × Nat
  | [] => ([], 0)
  | op :: ops =>
    let (live, needed) := liveFrom (base + op.defines) ops
    let here := !op.isPure || (List.range op.defines).any fun i => needed.testBit (base + i)
    (here :: live, if here then mark needed op.operands else needed)

/-! ### Input widths -/

/-- Set the bit of a variable. -/
def force (forced : Nat) : Opd → Nat
  | .var v => forced ||| 1 <<< v
  | .const _ => forced

def isByte (forced wired : Nat) : Opd → Bool
  | .var v => forced.testBit v || wired.testBit v
  | .const c => c.toNat < 256

/-- One backward pass of the byte inference in `input_widths`. `wired` marks the
outputs that hold a byte by construction. -/
def forcePass (wired : Nat) (base : Nat) (forced : Nat) : List TOp → Nat
  | [] => forced
  | op :: ops =>
    let forced := forcePass wired (base + op.defines) forced ops
    match op with
    | .fromBytes xs | .blake3 xs => xs.foldl force forced
    | .byteBits x => force forced x
    | .select _ x y => if forced.testBit base then force (force forced x) y else forced
    | .assertEq x y =>
      let forced := if isByte forced wired y then force forced x else forced
      if isByte forced wired x then force forced y else forced
    | _ => forced

/-- Repeat the pass until nothing changes. Every other pass adds a variable. -/
def forceLoop (wired : Nat) (ops : List TOp) : Nat → Nat → Nat
  | 0, forced => forced
  | fuel+1, forced =>
    let next := forcePass wired 0 forced ops
    if next = forced then forced else forceLoop wired ops fuel next

def wiredFrom (base : Nat) : List TOp → Nat
  | [] => 0
  | op :: ops =>
    let rest := wiredFrom (base + op.defines) ops
    match op with
    | .toBytes _ | .byteBits _ | .blake3 _ => rest ||| (2^op.defines - 1) <<< base
    | _ => rest

def defined (ops : List TOp) : Nat := (ops.map TOp.defines).sum

def forcedVars (ops : List TOp) : Nat := forceLoop (wiredFrom 0 ops) ops (defined ops + 1) 0

/-- Variables read by a KoalaBear operation. -/
def kbVars (ops : List TOp) : Nat :=
  ops.foldl (fun m op => match op with | .kb .. => mark m op.operands | _ => m) 0

/-- Variables that live operations read as a selector, and those read otherwise. -/
def selectorVars (ops : List TOp) (live : List Bool) : Nat × Nat :=
  (ops.zip live).foldl (fun (sel, rest) (op, here) =>
    if here then match op with
      | .select s x y => (mark sel [s], mark rest [x, y])
      | .merkleNode s a b c d => (mark sel [s], mark rest [a, b, c, d])
      | op => (sel, mark rest op.operands)
    else (sel, rest)) (0, 0)

/-- The variables that hold input `n`. -/
def inputVars (base : Nat) (n : Nat) : List TOp → List Nat
  | [] => []
  | op :: ops =>
    let rest := inputVars (base + op.defines) n ops
    match op with
    | .input k => if k = n then base :: rest else rest
    | _ => rest

/-- The number of circuit inputs for each proof input. If an input has several
variables, the last one decides unless every use is a selector. -/
def inputWidth (ops : List TOp) (n : Nat) : Nat :=
  let (live, _) := liveFrom 0 ops
  let (sel, rest) := selectorVars ops live
  let vars := inputVars 0 n ops
  match vars.getLast? with
  | none => 128
  | some v =>
    if (forcedVars ops).testBit v then 8
    else if (kbVars ops).testBit v then 31
    else if vars.any sel.testBit && vars.all fun v => !rest.testBit v then 1
    else 128

/-! ### Gates -/

/-- Extend a word to 128 wires with the zero wire. -/
def pad (ws : List Nat) : List Nat := ws ++ List.replicate (128 - ws.length) 0

/-- A check that the given wires carry zero. The translator omits it if all of
them are the zero wire. -/
def zeroCheck (ws : List Nat) : M (List Nat) :=
  if ws.any (· != 0) then do
    let c ← isZero ws
    pure [c]
  else pure []

def zeroChecks (n : Nat) : List (List Nat) → M (List Nat)
  | [] => pure []
  | w :: ws => do
    let c ← zeroCheck (w.drop n)
    let cs ← zeroChecks n ws
    pure (c ++ cs)

/-- The checks and the low wires of a KoalaBear operand. -/
def kbOperand (L : Library) (known : Bool) (w : List Nat) : M (List Nat) := do
  let high ← zeroCheck (w.drop 31)
  if known then pure high
  else do
    let low ← L.canonical (w.take 31)
    pure (high ++ [low])

/-- `right = cur + sib + left`, wire by wire. -/
def xorThree : List Nat → List Nat → List Nat → M (List Nat)
  | x :: xs, y :: ys, z :: zs => do
    let t ← request .xor x y
    let w ← request .xor t z
    let ws ← xorThree xs ys zs
    pure (w :: ws)
  | _, _, _ => pure []

def halves (L : Library) (msg : List Nat) : M (List (List Nat)) := do
  let digest ← L.hash msg
  pure [digest.flatten.take 128, digest.flatten.drop 128]

/-- The gates of one operation. The result lists the wires of its checks and of
the variables it defines. `known` marks operands that are canonical by
construction. -/
def TOp.emit (L : Library) : TOp → List (List Nat) → List Bool → M (List Nat × List (List Nat))
  | .add _ _, [x, y], _ => do
    let w ← xorWords x y
    pure ([], [w])
  | .mul _ _, [x, y], _ => do
    let w ← L.product x y
    pure ([], [w])
  | .square _, [x], _ => do
    let w ← L.square x
    pure ([], [w])
  | .inv _, [x], _ => do
    let z ← isZero x
    let c ← notWire z
    let w ← L.inverse x
    pure ([c], [w])
  | .assertEq _ _, [x, y], _ => do
    let d ← xorWords x y
    let c ← isZero d
    pure ([c], [])
  | .assertNonZero _, [x], _ => do
    let z ← isZero x
    let c ← notWire z
    pure ([c], [])
  | .toBytes _, [x], _ => pure ([], (List.range 16).map fun i => pad ((x.drop (8*i)).take 8))
  | .fromBytes _, xs, _ => do
    let cs ← zeroChecks 8 xs
    pure (cs, [pad (xs.flatMap (·.take 8))])
  | .byteBits _, [x], _ => do
    let cs ← zeroCheck (x.drop 8)
    pure (cs, (List.range 8).map fun i => pad ((x.drop i).take 1))
  | .blake3 _, xs, _ => do
    let cs ← zeroChecks 8 xs
    let digest ← L.hash (xs.flatMap (·.take 8))
    pure (cs, (List.range 32).map fun i => pad ((digest.flatten.drop (8*i)).take 8))
  | .transpose _, rows, _ =>
    pure ([], (List.range 128).map fun v => pad (rows.map (·.getD v 0)))
  | .select _ _ _, [s, x, y], _ => do
    let cs ← zeroCheck (s.drop 1)
    let w ← muxWords (s.headD 0) x y
    pure (cs, [w])
  | .blake3Slots _ len, xs, _ => do
    let cs ← zeroCheck ((xs.flatten.drop (8*len)).filter (· != 0))
    let out ← halves L (xs.flatten.take (8*len))
    pure (cs, out)
  | .merkleNode .., [s, a, b, c, d], _ => do
    let cs ← zeroCheck (s.drop 1)
    let left ← muxWords (s.headD 0) (a ++ b) (c ++ d)
    let right ← xorThree (a ++ b) (c ++ d) left
    let out ← halves L (left ++ right)
    pure (cs, out)
  | .kb op _ _, [x, y], [kx, ky] => do
    let cx ← kbOperand L kx x
    let cy ← kbOperand L ky y
    let w ← L.arith op (x.take 31) (y.take 31)
    pure (cx ++ cy, [pad w])
  | _, _, _ => pure ([], [])

/-! ### The tape -/

/-- The wires of every variable, the variables that are canonical by
construction and the output wire. -/
structure Env where
  vars : List (List Nat)
  known : List Bool
  ok : Nat

def Opd.wires (vars : List (List Nat)) : Opd → List Nat
  | .var v => vars.getD v []
  | .const c => constant c

/-- The translator asserts that a literal KoalaBear operand is canonical. -/
def Opd.known (known : List Bool) : Opd → Bool
  | .var v => known.getD v false
  | .const c => c.toNat < KoalaBear.fieldSize

/-- Input wires for the given bits. -/
def freshWires : List Bool → M (List Nat)
  | [] => pure []
  | b :: bs => do
    let w ← fresh b
    let ws ← freshWires bs
    pure (w :: ws)

def TOp.isKb : TOp → Bool
  | .kb .. => true
  | _ => false

/-- A live operation other than an input. Its checks extend the output wire. -/
def TOp.gates (L : Library) (op : TOp) (e : Env) : M Env := do
  let r ← op.emit L (op.operands.map (·.wires e.vars)) (op.operands.map (·.known e.known))
  let ok ← conjoin e.ok r.1
  pure ⟨e.vars ++ r.2, e.known ++ List.replicate op.defines op.isKb, ok⟩

/-- One operation. A dead operation emits nothing, and its variables are never
read. An input receives as many wires as its width. -/
def TOp.step (L : Library) (inputs : Nat → Elt) (width : Nat → Nat) (op : TOp) (live : Bool) (e : Env) :
    M Env :=
  if live then
    match op with
    | .input n => do
      let w ← freshWires ((bitsOf (inputs n)).take (width n))
      pure ⟨e.vars ++ [pad w], e.known ++ [false], e.ok⟩
    | op => op.gates L e
  else pure ⟨e.vars ++ List.replicate op.defines (pad []), e.known ++ List.replicate op.defines false, e.ok⟩

def translateFrom (L : Library) (inputs : Nat → Elt) (width : Nat → Nat) :
    List TOp → List Bool → Env → M Env
  | op :: ops, live :: rest, e => do
    let e ← op.step L inputs width live e
    translateFrom L inputs width ops rest e
  | _, _, e => pure e

/-- The circuit of a tape. The result is the output wire. -/
def translate (L : Library) (tape : List TOp) (inputs : Nat → Elt) : M Nat := do
  let e ← translateFrom L inputs (inputWidth tape) tape (liveFrom 0 tape).1 ⟨[], [], 1⟩
  pure e.ok

end BitcoinTape
