module

public import Lib.StraightLine
public import Projects.Ziren.ZkmRecursionCore.Model.Compiler
public import Projects.Ziren.ZkmRecursionCore.Model.Folder
public import Projects.Ziren.ZkmRecursionCore.Model.Equations.Verifier

@[expose] public noncomputable section

/-!
A check that the operations of a program contain the equations of the shard verifier.

A `Trace` holds arithmetic operations and assertions of a builder program, which `Trace.irs`
lists, and a table `nodes` in which equal values have one entry. `Trace.Checked` tests that each operation computes its entry from
the entries of its operands. `Look` is the instance of `Arith` that accepts an operation only if
the table has its result and an assertion only if the program makes it. Every step reads a hint
that says where. A wrong hint makes the check fail.
-/
namespace zkm_recursion_core.equations
open Lib.StraightLine compiler Spec.Ziren

/-- Kinds of the entries of a trace: a register, a constant of the base field, a constant of the
extension field, and an assertion, which has no value. -/
inductive Kind where
  | reg | base | ext | none
  deriving DecidableEq

/-- What an operation does: its code, the kinds of its operands and the operation itself at
given registers and constants. Code 1 copies the first operand, 6 is a quotient, 7 and 8 are
assertions of equality and inequality, 9 is the first of the coordinates that are written to
consecutive registers, and 10 is a coordinate of the extension. -/
structure Shape where
  kind : Kind
  code : Nat
  left : Kind
  right : Kind
  ir : Nat → Nat → Nat → Ir

/-- An extension constant in the base field. -/
def scalar (c : Nat) : Ext := ⟨c, 0, 0, 0, 0⟩

/-- The extension constant with a one in coordinate `k`. -/
def basis (k : Nat) : Ext :=
  ⟨if k = 0 then 1 else 0, if k = 1 then 1 else 0, if k = 2 then 1 else 0, if k = 3 then 1 else 0,
    if k = 4 then 1 else 0⟩

/-- The operations by number. The numbers 0 to 2 are entries without an operation: a register
from outside the trace and constants. -/
def shape : Nat → Option Shape
  | 3 => some ⟨.reg, 1, .base, .base, fun d x _ => .ImmF d x⟩
  | 4 => some ⟨.reg, 1, .ext, .ext, fun d x _ => .ImmE d (scalar x)⟩
  | 5 => some ⟨.reg, 2, .reg, .reg, .AddF⟩
  | 6 => some ⟨.reg, 2, .reg, .base, .AddFI⟩
  | 7 => some ⟨.reg, 2, .reg, .reg, .AddE⟩
  | 8 => some ⟨.reg, 2, .reg, .ext, fun d x y => .AddEI d x (scalar y)⟩
  | 9 => some ⟨.reg, 2, .reg, .reg, .AddEF⟩
  | 10 => some ⟨.reg, 2, .reg, .base, .AddEFI⟩
  | 11 => some ⟨.reg, 2, .reg, .ext, fun d x y => .AddEFFI d x (scalar y)⟩
  | 12 => some ⟨.reg, 3, .reg, .reg, .SubF⟩
  | 13 => some ⟨.reg, 3, .reg, .base, .SubFI⟩
  | 14 => some ⟨.reg, 3, .base, .reg, .SubFIN⟩
  | 15 => some ⟨.reg, 3, .reg, .reg, .SubE⟩
  | 16 => some ⟨.reg, 3, .reg, .ext, fun d x y => .SubEI d x (scalar y)⟩
  | 17 => some ⟨.reg, 3, .ext, .reg, fun d x y => .SubEIN d (scalar x) y⟩
  | 18 => some ⟨.reg, 3, .reg, .reg, .SubEF⟩
  | 19 => some ⟨.reg, 3, .reg, .base, .SubEFI⟩
  | 20 => some ⟨.reg, 4, .reg, .reg, .MulF⟩
  | 21 => some ⟨.reg, 4, .reg, .base, .MulFI⟩
  | 22 => some ⟨.reg, 4, .reg, .reg, .MulE⟩
  | 23 => some ⟨.reg, 4, .reg, .ext, fun d x y => .MulEI d x (scalar y)⟩
  | 24 => some ⟨.reg, 4, .reg, .reg, .MulEF⟩
  | 25 => some ⟨.reg, 4, .reg, .base, .MulEFI⟩
  | 26 => some ⟨.reg, 5, .reg, .reg, fun d x _ => .NegF d x⟩
  | 27 => some ⟨.reg, 5, .reg, .reg, fun d x _ => .NegE d x⟩
  | 28 => some ⟨.reg, 6, .reg, .reg, .DivE⟩
  | 29 => some ⟨.none, 7, .reg, .reg, fun _ x y => .AssertEqE x y⟩
  | 30 => some ⟨.none, 7, .reg, .ext, fun _ x y => .AssertEqEI x (scalar y)⟩
  | 31 => some ⟨.none, 8, .reg, .reg, fun _ x y => .AssertNeE x y⟩
  | 32 => some ⟨.none, 8, .reg, .ext, fun _ x y => .AssertNeEI x (scalar y)⟩
  | 33 => some ⟨.reg, 6, .ext, .reg, fun d x y => .DivEIN d (scalar x) y⟩
  | 34 => some ⟨.none, 7, .reg, .reg, fun _ x y => .AssertEqF x y⟩
  | 35 => some ⟨.none, 7, .reg, .base, fun _ x y => .AssertEqFI x y⟩
  | 36 => some ⟨.reg, 9, .reg, .reg, fun d x _ => .CircuitV2Ext2Felt (fun i => d + i) x⟩
  | 37 => some ⟨.reg, 10, .base, .base, fun d k _ => .ImmE d (basis k)⟩
  | _ => none

/-- The arithmetic of a range of a program. A word of `ops` has the operands, as earlier
entries, and the entry of `nodes` with the value. A word of `regs` has the number of the
operation in its six low bits and then the register of the entry or the index of its constant. -/
structure Trace where
  consts : Consts
  nodes : Table
  size : Nat
  ops : Table
  regs : Consts

namespace Trace
variable (t : Trace)

def form (i : Nat) : Nat := Nat.mod (t.regs.get i) 64

/-- The register of an entry, or the constant. -/
def reg (i : Nat) : Nat :=
  force (Nat.div (t.regs.get i) 64) fun x =>
    match t.form i with
    | 1 | 2 => t.consts.get x
    | _ => x

def left (i : Nat) : Nat := t.ops.field (t.ops.word i) 0
def right (i : Nat) : Nat := t.ops.field (t.ops.word i) 1

/-- The entry of `nodes` with the value of entry `i`. -/
def node (i : Nat) : Nat := t.ops.field (t.ops.word i) 2

def kind (i : Nat) : Kind :=
  match t.form i with
  | 0 => .reg
  | 1 => .base
  | 2 => .ext
  | n => match shape n with
    | some s => s.kind
    | none => .none

/-- The operation of entry `i`, if it has one. -/
def ir (i : Nat) : Option Ir :=
  (shape (t.form i)).map fun s => s.ir (t.reg i) (t.reg (t.left i)) (t.reg (t.right i))

/-- The operations and assertions of the trace, in the order of the program. -/
def irs : List Ir := (List.range t.size).filterMap t.ir

/-- The value of entry `i` is that of its node, given this for the earlier ones. -/
def step (i : Nat) : Bool :=
  force (t.form i) fun n =>
    match n with
    | 0 => exactInput t.nodes (t.reg i) 0 (t.node i)
    | 1 | 2 => isConst t.nodes t.consts (t.reg i) (t.node i)
    | n => match shape n with
      | none => false
      | some s =>
        force (t.left i) fun x => force (t.right i) fun y => force (t.node i) fun c =>
          Nat.blt x i && Nat.blt y i && decide (t.kind x = s.left) && decide (t.kind y = s.right) &&
            match s.code with
            | 1 => Nat.beq c (t.node x)
            | 6 | 9 | 10 => exactInput t.nodes (t.reg i) 0 c
            | 7 | 8 => true
            | o => rule t.nodes t.consts Folder.modulus (choice (t.ops.word i)) o (t.node x) (t.node y) c

def Checked : Prop := below t.size t.step = true

/-- Entry `i` is an operation of code `o` on the nodes `x` and `y`. -/
def fact (o x y i : Nat) : Bool :=
  Nat.blt i t.size &&
    match shape (t.form i) with
    | none => false
    | some s => Nat.beq s.code o && Nat.beq (t.node (t.left i)) x && Nat.beq (t.node (t.right i)) y

/-- The entries of a split without the coordinate instruction: an assertion `q` that a value is
the sum, from zero, of the products `m0` to `m4` of the five coordinates of the extension with
registers, the entries `a0` to `a4` of these sums, the entries `k1` to `k4` of the coordinates
after the first, and additions `s0` to `s2` in the base field that read the registers in pairs. -/
structure Split where
  q : Nat
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat
  k1 : Nat
  k2 : Nat
  k3 : Nat
  k4 : Nat
  s0 : Nat
  s1 : Nat
  s2 : Nat

/-- The register that a product multiplies with its coordinate. -/
def felt (m : Nat) : Nat := t.reg (t.right m)

/-- Product `m` multiplies a register with the coordinate `k`: the one for the first, and the
entry `e` of the constant otherwise. -/
def product (m k e : Nat) : Bool :=
  Nat.blt m t.size && Nat.beq (t.form m) 24 && Nat.blt (t.right m) t.size &&
    decide (t.kind (t.right m) = .reg) &&
    if k = 0 then isConst t.nodes t.consts 1 (t.node (t.left m))
    else Nat.beq (t.left m) e && Nat.blt e t.size && Nat.beq (t.form e) 37 && Nat.beq (t.reg (t.left e)) k

/-- An addition in the base field of the registers `l` and `r`. -/
def adds (s l r : Nat) : Bool :=
  Nat.blt s t.size && Nat.beq (t.form s) 5 && Nat.beq (t.reg (t.left s)) l && Nat.beq (t.reg (t.right s)) r

/-- The entries `p` split `x`. -/
def splits (x : Nat) (p : Split) : Bool :=
  t.fact 7 (t.node p.a4) x p.q && isConst t.nodes t.consts 0 (t.node (t.left p.a0)) &&
    t.fact 2 (t.node (t.left p.a0)) (t.node p.m0) p.a0 && t.fact 2 (t.node p.a0) (t.node p.m1) p.a1 &&
    t.fact 2 (t.node p.a1) (t.node p.m2) p.a2 && t.fact 2 (t.node p.a2) (t.node p.m3) p.a3 &&
    t.fact 2 (t.node p.a3) (t.node p.m4) p.a4 &&
    t.fact 4 (t.node (t.left p.m0)) (t.node (t.right p.m0)) p.m0 &&
    t.fact 4 (t.node (t.left p.m1)) (t.node (t.right p.m1)) p.m1 &&
    t.fact 4 (t.node (t.left p.m2)) (t.node (t.right p.m2)) p.m2 &&
    t.fact 4 (t.node (t.left p.m3)) (t.node (t.right p.m3)) p.m3 &&
    t.fact 4 (t.node (t.left p.m4)) (t.node (t.right p.m4)) p.m4 &&
    t.product p.m0 0 0 && t.product p.m1 1 p.k1 && t.product p.m2 2 p.k2 && t.product p.m3 3 p.k3 &&
    t.product p.m4 4 p.k4 && t.adds p.s0 (t.felt p.m0) (t.felt p.m1) &&
    t.adds p.s1 (t.felt p.m2) (t.felt p.m3) && t.adds p.s2 (t.felt p.m4) (t.felt p.m4)

/-- The node of the first coordinate of a split. -/
def splitOut (p : Split) : Nat := t.node (t.right p.m0)

/-- Whether an operation reads its left and its right operand as an extension element. -/
def reader : Nat → Bool × Bool
  | 7 | 15 | 22 => (true, true)
  | 8 | 9 | 10 | 16 | 18 | 19 | 23 | 24 | 25 | 27 => (true, false)
  | 17 => (false, true)
  | _ => (false, false)

/-- Entry `j` is an operation that reads the register of entry `i`. The machine constrains a
quotient only if an instruction reads it. -/
def reads (i j : Nat) : Bool :=
  Nat.blt j t.size && ((reader (t.form j)).1 && Nat.beq (t.left j) i || (reader (t.form j)).2 && Nat.beq (t.right j) i)

end Trace

/-- A trace with the hints of a reader. -/
structure Env where
  trace : Trace
  hints : Consts

/-- A computation that reads the hints from a position. -/
def Look (_ : Env) (α : Type) : Type := Nat → Option (α × Nat)

namespace Look
variable {e : Env} {α β : Type}

def pure (a : α) : Look e α := fun s => some (a, s)

def bind (x : Look e α) (f : α → Look e β) : Look e β := fun s =>
  match x s with
  | none => none
  | some (a, s) => f a s

/-- Continue with the next hint. -/
def next (f : Nat → Option α) : Look e α := fun s =>
  force s fun s => force (e.hints.get s) fun h =>
    match f h with
    | none => none
    | some a => some (a, Nat.succ s)

/-- A hint for an operation is the entry of the result and the rule. -/
def op (o x y : Nat) : Look e Nat := next fun h =>
  force (Nat.div h 16) fun c =>
    match rule e.trace.nodes e.trace.consts Folder.modulus (Nat.mod h 16) o x y c with
    | true => some c
    | false => none

def con (k : Nat) : Look e Nat := next fun c =>
  match isConst e.trace.nodes e.trace.consts k c with
  | true => some c
  | false => none

/-- An equation is an assertion of the trace, in one of the two orders, or trivial. -/
def eq (x y : Nat) : Look e Unit := next fun h =>
  match Nat.beq x y || e.trace.fact 7 x y h || e.trace.fact 7 y x h with
  | true => some ()
  | false => none

def ne (x y : Nat) : Look e Unit := next fun h =>
  match e.trace.fact 8 x y h with
  | true => some ()
  | false => none

/-- The hints for a quotient are its entry and that of an operation that reads it. -/
def quot (x y : Nat) : Look e Nat :=
  bind (next fun h => if e.trace.fact 6 x y h then some h else none) fun h => next fun j =>
    match e.trace.reads h j with
    | true => force (e.trace.node h) fun c => some c
    | false => none

/-- The assertion `q` of a split and the other entries, from the next 17 hints. -/
def splitHints (q : Nat) : Look e Trace.Split := fun s =>
  let g (k : Nat) := e.hints.get (s + k)
  some (⟨q, g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10, g 11, g 12, g 13, g 14, g 15, g 16⟩, s + 17)

/-- The hint is the coordinate instruction, or the assertion of a split whose other entries follow. -/
def limb (x : Nat) : Look e Nat := bind (next some) fun h =>
  match e.trace.fact 9 x x h with
  | true => force (e.trace.node h) fun c => pure c
  | false => bind (splitHints h) fun p =>
    match e.trace.splits x p with
    | true => pure (e.trace.splitOut p)
    | false => fun _ => none

def guard (b : Bool) : Look e Unit := fun s =>
  match b with
  | true => some ((), s)
  | false => none

instance : Arith (Look e) where
  pure := pure
  bind := bind
  op := op
  con := con
  eq := eq
  ne := ne
  quot := quot
  limb := limb
  guard := guard

/-- The computation succeeds. -/
def passes (x : Look e Unit) : Bool := (x 0).isSome

end Look

/-! Constraint evaluations -/

/-- By the rule `r i`, the entry `i` of `s` has the value of the entry `f i` of `t`, when the
inputs of `s` have the values of the entries that `slot` gives for a kind and an index. -/
def within (s : Table) (sc : Consts) (t : Table) (tc : Consts) (p : Nat)
    (slot : Nat → Nat → Option Nat) (f r : Nat → Nat) (i : Nat) : Bool :=
  force (s.word i) fun w =>
    match code w with
    | 0 => isConst t tc (sc.get (s.field w 0)) (f i)
    | 1 => match slot (s.field w 1) (s.field w 0) with
      | some c => Nat.beq (f i) c
      | none => false
    | 5 => Nat.blt (s.field w 0) i && force (f (s.field w 0)) fun x => rule t tc p (r i) 5 x x (f i)
    | o => Nat.blt (s.field w 0) i && Nat.blt (s.field w 1) i &&
        force (f (s.field w 0)) fun x => force (f (s.field w 1)) fun y =>
          force (f i) fun c => rule t tc p (r i) o x y c

/-- The tables of a chip and the nodes of its two evaluations. A word of `opened` and of `padded`
has a rule and the node with the value of the entry. -/
structure Fold where
  tables : Folder
  opened : Table
  padded : Table

namespace Fold

def node (m : Table) (i : Nat) : Nat := m.field (m.word i) 0
def rules (m : Table) (i : Nat) : Nat := choice (m.word i)

/-- Nodes of the inputs on an opened row: the challenge, the columns and the public values. -/
def slot (α : Nat) (prep main publics : List Nat) : Nat → Nat → Option Nat
  | 0, 0 => some α
  | 1, i => prep[i]?
  | 2, i => main[i]?
  | 3, i => publics[i]?
  | _, _ => none

/-- The program folds the constraints of the chip at the openings and on the zero row. -/
structure Checked (t : Trace) (α : Nat) (publics : List Nat) (f : Fold) (c : Zero.Chip Nat) : Prop where
  prepWidth : Nat.beq c.prepWidth f.tables.prepWidth = true
  mainWidth : Nat.beq c.mainWidth f.tables.mainWidth = true
  openedOut : Nat.blt f.tables.openedOut f.tables.openedSize = true
  air : Nat.beq c.air (node f.opened f.tables.openedOut) = true
  opened : below f.tables.openedSize (within f.tables.opened f.tables.consts t.nodes t.consts
    Folder.modulus (slot α c.prep c.main publics) (node f.opened) (rules f.opened)) = true
  paddedOut : Nat.blt f.tables.paddedOut f.tables.paddedSize = true
  padding : Nat.beq c.padding (node f.padded f.tables.paddedOut) = true
  padded : below f.tables.paddedSize (within f.tables.padded f.tables.consts t.nodes t.consts
    Folder.modulus (slot α [] [] publics) (node f.padded) (rules f.padded)) = true

end Fold

/-- Evaluate every part in the kernel. -/
macro "fold_checked" : tactic => `(tactic| exact
  { prepWidth := by decide +kernel
    mainWidth := by decide +kernel
    openedOut := by decide +kernel
    air := by decide +kernel
    opened := by kernel_below
    paddedOut := by decide +kernel
    padding := by decide +kernel
    padded := by kernel_below })

end zkm_recursion_core.equations
