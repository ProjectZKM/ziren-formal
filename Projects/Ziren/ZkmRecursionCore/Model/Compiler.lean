module

public import Projects.Ziren.ZkmRecursionCore.Spec.Machine

@[expose] public section

/-! The backend of the recursion compiler, `AsmCompiler` in
`crates/recursion/compiler/src/circuit/compiler.rs`. It maps registers to
addresses, shares one address per constant, counts every read and writes the
counts into the instructions that own the addresses. -/
namespace zkm_recursion_core.compiler
open Spec.Ziren.Machine

/-- Coordinates of an extension constant. -/
structure Ext where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  deriving DecidableEq, Repr

/-- A constant with its type. Equal values of different types have different addresses. -/
inductive Imm where
  | f (c : Nat)
  | e (c : Ext)
  deriving DecidableEq, Repr

def Imm.block : Imm → Block Nat
  | .f c => ![c, 0, 0, 0, 0]
  | .e c => ![c.c0, c.c1, c.c2, c.c3, c.c4]

/-- An operand, a register or a constant. -/
inductive Arg where
  | reg (i : Nat)
  | const (c : Imm)
  deriving DecidableEq, Repr

/-- One bit of a prefix-sum check: the bit, the coordinate of the point and the
two accumulators it writes. -/
structure Bit (A : Type) where
  x : A
  y : A
  acc : A
  felt : A

def Bit.map {A B : Type} (f : A → B) (b : Bit A) : Bit B := ⟨f b.x, f b.y, f b.acc, f b.felt⟩

/-- The operations after the case distinction of `compile_one`, over operands `A`.
An assertion carries the constant it divides by or divides. -/
inductive Dsl (A : Type) where
  | imm (dst k : A)
  | base (o : Arith) (dst l r : A)
  | ext (o : Arith) (dst l r : A)
  | select (bit d1 d2 l r : A)
  | assertEq (e : Bool) (l r zero : A)
  | assertZero (e : Bool) (l zero : A)
  | assertNe (e : Bool) (l r one : A)
  | permute (dst src : Fin 16 → A)
  | hint (out unread : List A)
  | limbs (out : Fin 5 → A) (x : A)
  | prefixSum (z u : A) (rows : List (Bit A))
  | commit (digest : Fin 8 → A) (all : List A)

variable {A B : Type}

def Dsl.map (f : A → B) : Dsl A → Dsl B
  | .imm d k => .imm (f d) (f k)
  | .base o d l r => .base o (f d) (f l) (f r)
  | .ext o d l r => .ext o (f d) (f l) (f r)
  | .select b d1 d2 l r => .select (f b) (f d1) (f d2) (f l) (f r)
  | .assertEq e l r z => .assertEq e (f l) (f r) (f z)
  | .assertZero e l z => .assertZero e (f l) (f z)
  | .assertNe e l r o => .assertNe e (f l) (f r) (f o)
  | .permute dst src => .permute (fun i => f (dst i)) (fun i => f (src i))
  | .hint out g => .hint (out.map f) (g.map f)
  | .limbs out x => .limbs (fun i => f (out i)) (f x)
  | .prefixSum z u rows => .prefixSum (f z) (f u) (rows.map (Bit.map f))
  | .commit digest all => .commit (fun i => f (digest i)) (all.map f)

/-- Compiler state: the next address, the addresses of registers and constants,
and one entry per counted read. The count of an address in `log` is its
entry of `addr_to_mult`. -/
structure State where
  next : Nat
  regs : List (Nat × Nat)
  consts : List (Imm × Nat)
  log : List Nat

def State.res (s : State) : Arg → Nat
  | .reg i => (s.regs.lookup i).getD 0
  | .const c => (s.consts.lookup c).getD 0

def State.has (s : State) : Arg → Prop
  | .reg i => (s.regs.lookup i).isSome
  | .const c => (s.consts.lookup c).isSome

/-- Field characteristic. Allocation fails when the next address would wrap to zero. -/
abbrev size : Nat := KoalaBear.fieldSize

/-- `const_addr`: the address of a constant, allocated on first use. -/
def constAddr (c : Imm) (s : State) : Option (Nat × State) :=
  match s.consts.lookup c with
  | some a => some (a, s)
  | none => if s.next + 1 = size then none
    else some (s.next, { s with next := s.next + 1, consts := (c, s.next) :: s.consts })

/-- The calls a `compile_one` arm makes on the compiler state, in order. -/
inductive Act where
  | write (x : Arg)
  | read (x : Arg)
  | ghost (x : Arg)
  | alias (x k : Arg)

/-- One call. Writing a constant or an assigned register, and reading an
unassigned register, panic in the compiler. -/
def Act.run : Act → State → Option State
  | .write (.reg i), s =>
    match s.regs.lookup i with
    | some _ => none
    | none => if s.next + 1 = size then none
      else some { s with next := s.next + 1, regs := (i, s.next) :: s.regs }
  | .write (.const _), _ => none
  | .read (.reg i), s => (s.regs.lookup i).map fun a => { s with log := a :: s.log }
  | .read (.const c), s => (constAddr c s).map fun r => { r.2 with log := r.1 :: r.2.log }
  | .ghost (.reg i), s => (s.regs.lookup i).map fun _ => s
  | .ghost (.const c), s => (constAddr c s).map (·.2)
  | .alias (.reg i) (.const c), s => (constAddr c s).bind fun r =>
    match r.2.regs.lookup i with
    | some _ => none
    | none => some { r.2 with regs := (i, r.1) :: r.2.regs }
  | .alias _ _, _ => none

def run : List Act → State → Option State
  | [], s => some s
  | a :: as, s => (a.run s).bind (run as)

/-- Allocate one address without a register for each entry and read it that many times. -/
def temps : List Nat → State → Option (List Nat × State)
  | [], s => some ([], s)
  | n :: ns, s => if s.next + 1 = size then none
    else (temps ns { s with next := s.next + 1, log := List.replicate n s.next ++ s.log }).map
      fun r => (s.next :: r.1, r.2)

/-- Read counts of the addresses an assertion allocates before its calls: the
difference, read by the division, and the unread quotient. -/
def Dsl.temps : Dsl A → List Nat
  | .assertEq .. | .assertNe .. => [1, 0]
  | .assertZero .. => [0]
  | _ => []

/-- Calls of each arm. The destination of an arithmetic instruction is written
before its operands are read, and the permutation reads before it writes. -/
def Dsl.acts : Dsl Arg → List Act
  | .imm d k => [.alias d k]
  | .base _ d l r | .ext _ d l r => [.write d, .read l, .read r]
  | .select b d1 d2 l r => [.read b, .write d1, .write d2, .read l, .read r]
  | .assertEq _ l r z => [.read l, .read r, .read z]
  | .assertZero _ l z => [.read l, .read z]
  | .assertNe _ l r o => [.read l, .read r, .read o]
  | .permute dst src => (List.ofFn src).map .read ++ (List.ofFn dst).map .write
  | .hint out g => out.map .write ++ g.map .ghost
  | .limbs out x => (List.ofFn out).map .write ++ [.read x]
  | .prefixSum z u rows =>
    rows.map (.write ·.acc) ++ rows.map (.write ·.felt) ++ rows.dropLast.map (.read ·.acc) ++
      rows.dropLast.map (.read ·.felt) ++ [.read z, .read u] ++ rows.map (.read ·.x) ++
      rows.map (.read ·.y)
  | .commit digest all => (List.ofFn digest).map .read ++ all.map .ghost

/-- A prefix-sum check needs one bit: its first row reads the two initial accumulators. -/
def Dsl.ok : Dsl A → Bool
  | .prefixSum _ _ rows => !rows.isEmpty
  | _ => true

/-- One row per bit. Each reads the accumulators of the previous one. -/
def bitRows (acc felt : Nat) : List (Bit Nat) → List (Op Nat)
  | [] => []
  | b :: rest => .prefix b.x b.y acc b.acc 0 felt b.felt 0 :: bitRows b.acc b.felt rest

def arith (e : Bool) (o : Arith) (out in1 in2 : Nat) : Op Nat :=
  if e then .ext o out in1 in2 0 else .base o out in1 in2 0

/-- Instructions of one arm at resolved addresses, with temporaries `t`.
Multiplicities are zero until the backfill. -/
def Dsl.emit (t : List Nat) : Dsl Nat → List (Op Nat)
  | .imm _ _ => []
  | .base o d l r => [.base o d l r 0]
  | .ext o d l r => [.ext o d l r 0]
  | .select b d1 d2 l r => [.select b d1 d2 l r 0 0]
  | .assertEq e l r z => [arith e .sub (t.getD 0 0) l r, arith e .assert (t.getD 1 0) (t.getD 0 0) z]
  | .assertZero e l z => [arith e .assert (t.getD 0 0) l z]
  | .assertNe e l r o => [arith e .sub (t.getD 0 0) l r, arith e .assert (t.getD 1 0) o (t.getD 0 0)]
  | .permute dst src => [.permute src fun i => (dst i, 0)]
  | .hint out _ => out.map (.hint · 0)
  | .limbs out x => [.limbs x fun i => (out i, 0)]
  | .prefixSum z u rows => bitRows u z rows
  | .commit digest _ => List.ofFn fun i => .commit i (digest i)

/-- One operation: its calls, then its instructions at the addresses of the new state. -/
def step (d : Dsl Arg) (s : State) : Option (List (Op Nat) × State) :=
  if d.ok then (temps d.temps s).bind fun r =>
    (run d.acts r.2).map fun s' => ((d.map s'.res).emit r.1, s')
  else none

def body : List (Dsl Arg) → State → Option (List (Op Nat) × State)
  | [], s => some ([], s)
  | d :: ds, s => (step d s).bind fun r => (body ds r.2).map fun q => (r.1 ++ q.1, q.2)

/-- The constants in address order, written before the first instruction. -/
def prologue (s : State) : List (Op Nat) := s.consts.reverse.map fun p => .write p.2 p.1.block 0

/-- The backfill stores the read count of every written address. -/
def fill (m : Nat → Nat) : Op Nat → Op Nat
  | .base o out a b _ => .base o out a b (m out)
  | .ext o out a b _ => .ext o out a b (m out)
  | .select bit o1 o2 a b _ _ => .select bit o1 o2 a b (m o1) (m o2)
  | .write addr val _ => .write addr val (m addr)
  | .read addr val mult => .read addr val mult
  | .hint addr _ => .hint addr (m addr)
  | .limbs x out => .limbs x fun i => ((out i).1, m (out i).1)
  | .prefix x y acc next _ felt fn _ => .prefix x y acc next (m next) felt fn (m fn)
  | .commit i a => .commit i a
  | .permute input out => .permute input fun i => ((out i).1, m (out i).1)

/-- The operations of `DslIr` that `compile_one` accepts, for a configuration whose
variables are field elements. Registers are numbered by their index. -/
inductive Ir where
  | ImmV (d c : Nat) | ImmF (d c : Nat) | ImmE (d : Nat) (c : Ext)
  | AddV (d l r : Nat) | AddVI (d l c : Nat) | AddF (d l r : Nat) | AddFI (d l c : Nat)
  | AddE (d l r : Nat) | AddEI (d l : Nat) (c : Ext) | AddEF (d l r : Nat) | AddEFI (d l c : Nat)
  | AddEFFI (d l : Nat) (c : Ext)
  | SubV (d l r : Nat) | SubVI (d l c : Nat) | SubVIN (d c r : Nat)
  | SubF (d l r : Nat) | SubFI (d l c : Nat) | SubFIN (d c r : Nat)
  | SubE (d l r : Nat) | SubEI (d l : Nat) (c : Ext) | SubEIN (d : Nat) (c : Ext) (r : Nat)
  | SubEFI (d l c : Nat) | SubEF (d l r : Nat)
  | MulV (d l r : Nat) | MulVI (d l c : Nat) | MulF (d l r : Nat) | MulFI (d l c : Nat)
  | MulE (d l r : Nat) | MulEI (d l : Nat) (c : Ext) | MulEFI (d l c : Nat) | MulEF (d l r : Nat)
  | DivF (d l r : Nat) | DivFI (d l c : Nat) | DivFIN (d c r : Nat)
  | DivE (d l r : Nat) | DivEI (d l : Nat) (c : Ext) | DivEIN (d : Nat) (c : Ext) (r : Nat)
  | DivEFI (d l c : Nat) | DivEFIN (d c r : Nat) | DivEF (d l r : Nat)
  | NegV (d x : Nat) | NegF (d x : Nat) | NegE (d x : Nat)
  | InvV (d x : Nat) | InvF (d x : Nat) | InvE (d x : Nat)
  | Select (bit d1 d2 l r : Nat)
  | AssertEqV (l r : Nat) | AssertEqF (l r : Nat) | AssertEqE (l r : Nat)
  | AssertEqVI (l c : Nat) | AssertEqFI (l c : Nat) | AssertEqEI (l : Nat) (c : Ext)
  | AssertNeV (l r : Nat) | AssertNeF (l r : Nat) | AssertNeE (l r : Nat)
  | AssertNeVI (l c : Nat) | AssertNeFI (l c : Nat) | AssertNeEI (l : Nat) (c : Ext)
  | CircuitV2Poseidon2PermuteKoalaBear (dst src : Fin 16 → Nat)
  | CircuitV2HintBitsF (out : List Nat) (x : Nat)
  | CircuitV2CommitPublicValues (all : List Nat)
  | PrintV (x : Nat) | PrintF (x : Nat) | PrintE (x : Nat)
  | CircuitV2HintFelts (out : List Nat) | CircuitV2HintExts (out : List Nat)
  | CircuitExt2Felt (out : Fin 5 → Nat) (x : Nat)
  | CircuitV2Ext2Felt (out : Fin 5 → Nat) (x : Nat)
  | CircuitV2PrefixSumChecks (z u : Nat) (accs fields x1 x2 : List Nat)
  | CycleTrackerV2Enter | CycleTrackerV2Exit | ReduceE (x : Nat)

/-- The arms of `compile_one`. -/
def Ir.norm : Ir → Dsl Arg :=
  let R := Arg.reg
  let F := fun c => Arg.const (.f c)
  let E := fun c => Arg.const (.e c)
  let zero : Ext := ⟨0, 0, 0, 0, 0⟩
  let one : Ext := ⟨1, 0, 0, 0, 0⟩
  fun
  | .ImmV d c | .ImmF d c => .imm (R d) (F c)
  | .ImmE d c => .imm (R d) (E c)
  | .AddV d l r | .AddF d l r => .base .add (R d) (R l) (R r)
  | .AddVI d l c | .AddFI d l c => .base .add (R d) (R l) (F c)
  | .AddE d l r | .AddEF d l r => .ext .add (R d) (R l) (R r)
  | .AddEI d l c | .AddEFFI d l c => .ext .add (R d) (R l) (E c)
  | .AddEFI d l c => .ext .add (R d) (R l) (F c)
  | .SubV d l r | .SubF d l r => .base .sub (R d) (R l) (R r)
  | .SubVI d l c | .SubFI d l c => .base .sub (R d) (R l) (F c)
  | .SubVIN d c r | .SubFIN d c r => .base .sub (R d) (F c) (R r)
  | .SubE d l r | .SubEF d l r => .ext .sub (R d) (R l) (R r)
  | .SubEI d l c => .ext .sub (R d) (R l) (E c)
  | .SubEIN d c r => .ext .sub (R d) (E c) (R r)
  | .SubEFI d l c => .ext .sub (R d) (R l) (F c)
  | .MulV d l r | .MulF d l r => .base .mul (R d) (R l) (R r)
  | .MulVI d l c | .MulFI d l c => .base .mul (R d) (R l) (F c)
  | .MulE d l r | .MulEF d l r => .ext .mul (R d) (R l) (R r)
  | .MulEI d l c => .ext .mul (R d) (R l) (E c)
  | .MulEFI d l c => .ext .mul (R d) (R l) (F c)
  | .DivF d l r => .base .div (R d) (R l) (R r)
  | .DivFI d l c => .base .div (R d) (R l) (F c)
  | .DivFIN d c r => .base .div (R d) (F c) (R r)
  | .DivE d l r | .DivEF d l r => .ext .div (R d) (R l) (R r)
  | .DivEI d l c => .ext .div (R d) (R l) (E c)
  | .DivEIN d c r => .ext .div (R d) (E c) (R r)
  | .DivEFI d l c => .ext .div (R d) (R l) (F c)
  | .DivEFIN d c r => .ext .div (R d) (F c) (R r)
  | .NegV d x | .NegF d x => .base .sub (R d) (F 0) (R x)
  | .NegE d x => .ext .sub (R d) (E zero) (R x)
  | .InvV d x | .InvF d x => .base .div (R d) (F 1) (R x)
  | .InvE d x => .ext .div (R d) (F 1) (R x)
  | .Select bit d1 d2 l r => .select (R bit) (R d1) (R d2) (R l) (R r)
  | .AssertEqV l r | .AssertEqF l r => .assertEq false (R l) (R r) (F 0)
  | .AssertEqE l r => .assertEq true (R l) (R r) (E zero)
  | .AssertEqVI l c | .AssertEqFI l c =>
    if c = 0 then .assertZero false (R l) (F 0) else .assertEq false (R l) (F c) (F 0)
  | .AssertEqEI l c =>
    if c = zero then .assertZero true (R l) (E zero) else .assertEq true (R l) (E c) (E zero)
  | .AssertNeV l r | .AssertNeF l r => .assertNe false (R l) (R r) (F 1)
  | .AssertNeE l r => .assertNe true (R l) (R r) (E one)
  | .AssertNeVI l c | .AssertNeFI l c => .assertNe false (R l) (F c) (F 1)
  | .AssertNeEI l c => .assertNe true (R l) (E c) (E one)
  | .CircuitV2Poseidon2PermuteKoalaBear dst src => .permute (fun i => R (dst i)) (fun i => R (src i))
  | .CircuitV2HintBitsF out x => .hint (out.map R) [R x]
  | .CircuitV2CommitPublicValues all =>
    .commit (fun i => R (all.getD (encodingDigest + i) 0)) (all.map R)
  | .PrintV x | .PrintF x | .PrintE x => .hint [] [R x]
  | .CircuitV2HintFelts out | .CircuitV2HintExts out => .hint (out.map R) []
  | .CircuitExt2Felt out x => .hint ((List.ofFn out).map R) [R x]
  | .CircuitV2Ext2Felt out x => .limbs (fun i => R (out i)) (R x)
  | .CircuitV2PrefixSumChecks z u accs fields x1 x2 =>
    .prefixSum (R z) (R u) ((x1.zip (x2.zip (accs.zip fields))).map fun p =>
      ⟨R p.1, R p.2.1, R p.2.2.1, R p.2.2.2⟩)
  | .CycleTrackerV2Enter | .CycleTrackerV2Exit | .ReduceE _ => .hint [] []
where
  /-- First digest slot of the public values. -/
  encodingDigest : Nat := 240

/-- The prefix-sum chip indexes its four lists by the bit number. -/
def Ir.ok : Ir → Bool
  | .CircuitV2PrefixSumChecks _ _ accs fields x1 x2 =>
    fields.length == accs.length && x1.length == accs.length && x2.length == accs.length
  | _ => true

structure Output where
  ops : List (Op Nat)
  state : State

/-- `compile`: the constants, then the instructions, with backfilled read counts. -/
def compile (prog : List Ir) : Option Output :=
  if prog.all Ir.ok then (body (prog.map Ir.norm) ⟨0, [], [], []⟩).map fun r =>
    ⟨(prologue r.2 ++ r.1).map (fill (r.2.log.count ·)), r.2⟩
  else none

/-- The address type of the machine. -/
def lift : Op Nat → Op Base
  | .base o out a b m => .base o out a b m
  | .ext o out a b m => .ext o out a b m
  | .select bit o1 o2 a b m1 m2 => .select bit o1 o2 a b m1 m2
  | .write addr val m => .write addr (fun i => val i) m
  | .read addr val m => .read addr (fun i => val i) m
  | .hint addr m => .hint addr m
  | .limbs x out => .limbs x fun i => ((out i).1, (out i).2)
  | .prefix x y acc next nm felt fn fm => .prefix x y acc next nm felt fn fm
  | .commit i a => .commit i a
  | .permute input out => .permute (fun i => input i) fun i => ((out i).1, (out i).2)

/-- The compiled program over the field. -/
def Output.program (o : Output) : List (Op Base) := o.ops.map lift

end zkm_recursion_core.compiler
