module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The backend of the recursion compiler for the outer circuit,
`ConstraintCompiler::emit` in `crates/recursion/compiler/src/constraints/mod.rs`.
It turns each builder operation into one gnark opcode with its operand names,
after an `Imm` opcode for a fresh name when the operation carries a constant. -/
namespace zkm_recursion_gnark

/-- Coordinates of an extension constant, low coefficient first. -/
structure Ext where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  deriving DecidableEq, Repr

/-- The builder operations that `emit` accepts, without `Parallel`, whose blocks
are emitted in order. An operand is the index of a variable of the native field
(`var{i}`), of a base field element (`felt{i}`) or of an extension element
(`ext{i}`). Constants are canonical representatives. -/
inductive Ir where
  | ImmV (a c : Nat)
  | ImmF (a c : Nat)
  | ImmE (a : Nat) (c : Ext)
  | AddV (a b c : Nat)
  | AddVI (a b c : Nat)
  | AddF (a b c : Nat)
  | AddFI (a b c : Nat)
  | AddE (a b c : Nat)
  | AddEF (a b c : Nat)
  | AddEFI (a b c : Nat)
  | AddEI (a b : Nat) (c : Ext)
  | AddEFFI (a b : Nat) (c : Ext)
  | SubV (a b c : Nat)
  | SubF (a b c : Nat)
  | SubFI (a b c : Nat)
  | SubFIN (a b c : Nat)
  | SubE (a b c : Nat)
  | SubEF (a b c : Nat)
  | SubEI (a b : Nat) (c : Ext)
  | SubEIN (a : Nat) (b : Ext) (c : Nat)
  | MulV (a b c : Nat)
  | MulVI (a b c : Nat)
  | MulF (a b c : Nat)
  | MulFI (a b c : Nat)
  | MulE (a b c : Nat)
  | MulEI (a b : Nat) (c : Ext)
  | MulEF (a b c : Nat)
  | DivFIN (a b c : Nat)
  | DivF (a b c : Nat)
  | DivEF (a b c : Nat)
  | DivE (a b c : Nat)
  | DivEIN (a : Nat) (b : Ext) (c : Nat)
  | NegE (a b : Nat)
  | CircuitNum2BitsV (value bits : Nat) (output : List Nat)
  | CircuitNum2BitsF (value : Nat) (output : List Nat)
  | CircuitPoseidon2Permute (s0 s1 s2 : Nat)
  | CircuitPoseidon2PermuteKoalaBear (state : List Nat)
  | CircuitSelectV (cond a b out : Nat)
  | CircuitSelectF (cond a b out : Nat)
  | CircuitSelectE (cond a b out : Nat)
  | CircuitExt2Felt (f0 f1 f2 f3 f4 e : Nat)
  | AssertEqV (a b : Nat)
  | AssertEqVI (a b : Nat)
  | AssertEqF (a b : Nat)
  | AssertEqFI (a b : Nat)
  | AssertEqE (a b : Nat)
  | AssertNeF (a b : Nat)
  | AssertNeFI (a b : Nat)
  | AssertNeE (a b : Nat)
  | AssertNeEI (a : Nat) (b : Ext)
  | AssertEqEI (a : Nat) (b : Ext)
  | PrintV (a : Nat)
  | PrintF (a : Nat)
  | PrintE (a : Nat)
  | WitnessVar (a i : Nat)
  | WitnessFelt (a i : Nat)
  | WitnessExt (a i : Nat)
  | CircuitCommitVkeyHash (a : Nat)
  | CircuitCommitCommittedValuesDigest (a : Nat)
  | CircuitCommitVkRoot (a : Nat)
  | CircuitFelts2Ext (f0 f1 f2 f3 f4 e : Nat)
  | CycleTracker
  | CycleTrackerV2Enter
  | CycleTrackerV2Exit
  | ReduceE (a : Nat)
  | CircuitFelt2Var (a b : Nat)
  | CircuitVar2FieldOrderLimbs (a : Nat) (limbs : List Nat)
  | CircuitV2CommitPublicValues
  deriving DecidableEq, Repr

/-- The opcodes that `emit` produces. `ConstraintOpcode` has nine more, which no
arm of `emit` uses. -/
inductive Opcode where
  | ImmV | ImmF | ImmE
  | AddV | AddF | AddE | AddEF
  | SubV | SubF | SubE | SubEF
  | MulV | MulF | MulE | MulEF
  | DivF | DivE | DivEF
  | NegE
  | AssertEqV | AssertEqF | AssertEqE | AssertNeF | AssertNeE
  | Permute | PermuteKoalaBear
  | Num2BitsV | Num2BitsF
  | SelectV | SelectF | SelectE
  | Ext2Felt
  | PrintV | PrintF | PrintE
  | WitnessV | WitnessF | WitnessE
  | CommitVkeyHash | CommitCommittedValuesDigest | CommitVkRoot
  | CircuitFelts2Ext | CircuitFelt2Var | CircuitVar2FieldOrderLimbs
  | ReduceE
  deriving DecidableEq, Repr

/-- A name in the constraint list: `var{i}`, `felt{i}`, `ext{i}` of the builder,
or `backend{i}` allocated by the backend. -/
inductive Ref where
  | var (i : Nat)
  | felt (i : Nat)
  | ext (i : Nat)
  | backend (i : Nat)
  deriving DecidableEq, Repr

/-- One string of a constraint: a name or a decimal number. -/
inductive Arg where
  | ref (r : Ref)
  | num (n : Nat)
  deriving DecidableEq, Repr

/-- `Constraint` of the Rust source and of the JSON file that the Go circuit reads. -/
structure Constraint where
  opcode : Opcode
  args : List (List Arg)
  deriving DecidableEq, Repr

namespace emit

abbrev v (i : Nat) : Arg := .ref (.var i)
abbrev f (i : Nat) : Arg := .ref (.felt i)
abbrev e (i : Nat) : Arg := .ref (.ext i)
abbrev t (i : Nat) : Arg := .ref (.backend i)

def coeffs (c : Ext) : List Arg := [.num c.c0, .num c.c1, .num c.c2, .num c.c3, .num c.c4]

/-- An operation on three names. -/
def op3 (o : Opcode) (a b c : Arg) : Constraint := ⟨o, [[a], [b], [c]]⟩

def op2 (o : Opcode) (a b : Arg) : Constraint := ⟨o, [[a], [b]]⟩

/-- `alloc_v` and `alloc_f`: the constant under the fresh name `backend{k}`. -/
def imm (o : Opcode) (k c : Nat) : Constraint := ⟨o, [[t k], [.num c]]⟩

/-- `alloc_e`. -/
def immE (k : Nat) (c : Ext) : Constraint := ⟨.ImmE, [[t k], coeffs c]⟩

/-- The constraints of one operation and the next free backend name. -/
def one (k : Nat) : Ir → Nat × List Constraint
  | .ImmV a c => (k, [⟨.ImmV, [[v a], [.num c]]⟩])
  | .ImmF a c => (k, [⟨.ImmF, [[f a], [.num c]]⟩])
  | .ImmE a c => (k, [⟨.ImmE, [[e a], coeffs c]⟩])
  | .AddV a b c => (k, [op3 .AddV (v a) (v b) (v c)])
  | .AddVI a b c => (k + 1, [imm .ImmV k c, op3 .AddV (v a) (v b) (t k)])
  | .AddF a b c => (k, [op3 .AddF (f a) (f b) (f c)])
  | .AddFI a b c => (k + 1, [imm .ImmF k c, op3 .AddF (f a) (f b) (t k)])
  | .AddE a b c => (k, [op3 .AddE (e a) (e b) (e c)])
  | .AddEF a b c => (k, [op3 .AddEF (e a) (e b) (f c)])
  | .AddEFI a b c => (k + 1, [imm .ImmF k c, op3 .AddEF (e a) (e b) (t k)])
  | .AddEI a b c => (k + 1, [immE k c, op3 .AddE (e a) (e b) (t k)])
  | .AddEFFI a b c => (k + 1, [immE k c, op3 .AddEF (e a) (t k) (f b)])
  | .SubV a b c => (k, [op3 .SubV (v a) (v b) (v c)])
  | .SubF a b c => (k, [op3 .SubF (f a) (f b) (f c)])
  | .SubFI a b c => (k + 1, [imm .ImmF k c, op3 .SubF (f a) (f b) (t k)])
  | .SubFIN a b c => (k + 1, [imm .ImmF k b, op3 .SubF (f a) (t k) (f c)])
  | .SubE a b c => (k, [op3 .SubE (e a) (e b) (e c)])
  | .SubEF a b c => (k, [op3 .SubEF (e a) (e b) (f c)])
  | .SubEI a b c => (k + 1, [immE k c, op3 .SubE (e a) (e b) (t k)])
  | .SubEIN a b c => (k + 1, [immE k b, op3 .SubE (e a) (t k) (e c)])
  | .MulV a b c => (k, [op3 .MulV (v a) (v b) (v c)])
  | .MulVI a b c => (k + 1, [imm .ImmV k c, op3 .MulV (v a) (v b) (t k)])
  | .MulF a b c => (k, [op3 .MulF (f a) (f b) (f c)])
  | .MulFI a b c => (k + 1, [imm .ImmF k c, op3 .MulF (f a) (f b) (t k)])
  | .MulE a b c => (k, [op3 .MulE (e a) (e b) (e c)])
  | .MulEI a b c => (k + 1, [immE k c, op3 .MulE (e a) (e b) (t k)])
  | .MulEF a b c => (k, [op3 .MulEF (e a) (e b) (f c)])
  | .DivFIN a b c => (k + 1, [imm .ImmF k b, op3 .DivF (f a) (t k) (f c)])
  | .DivF a b c => (k, [op3 .DivF (f a) (f b) (f c)])
  | .DivEF a b c => (k, [op3 .DivEF (e a) (e b) (f c)])
  | .DivE a b c => (k, [op3 .DivE (e a) (e b) (e c)])
  | .DivEIN a b c => (k + 1, [immE k b, op3 .DivE (e a) (t k) (e c)])
  | .NegE a b => (k, [op2 .NegE (e a) (e b)])
  | .CircuitNum2BitsV value bits output =>
    (k, [⟨.Num2BitsV, [output.map v, [v value], [.num bits]]⟩])
  | .CircuitNum2BitsF value output => (k, [⟨.Num2BitsF, [output.map v, [f value]]⟩])
  | .CircuitPoseidon2Permute s0 s1 s2 => (k, [⟨.Permute, [[v s0], [v s1], [v s2]]⟩])
  | .CircuitPoseidon2PermuteKoalaBear state =>
    (k, [⟨.PermuteKoalaBear, state.map fun x => [f x]⟩])
  | .CircuitSelectV cond a b out => (k, [⟨.SelectV, [[v out], [v cond], [v a], [v b]]⟩])
  | .CircuitSelectF cond a b out => (k, [⟨.SelectF, [[f out], [v cond], [f a], [f b]]⟩])
  | .CircuitSelectE cond a b out => (k, [⟨.SelectE, [[e out], [v cond], [e a], [e b]]⟩])
  | .CircuitExt2Felt f0 f1 f2 f3 f4 x =>
    (k, [⟨.Ext2Felt, [[f f0], [f f1], [f f2], [f f3], [f f4], [e x]]⟩])
  | .AssertEqV a b => (k, [op2 .AssertEqV (v a) (v b)])
  | .AssertEqVI a b => (k + 1, [imm .ImmV k b, op2 .AssertEqV (v a) (t k)])
  | .AssertEqF a b => (k, [op2 .AssertEqF (f a) (f b)])
  | .AssertEqFI a b => (k + 1, [imm .ImmF k b, op2 .AssertEqF (f a) (t k)])
  | .AssertEqE a b => (k, [op2 .AssertEqE (e a) (e b)])
  | .AssertNeF a b => (k, [op2 .AssertNeF (f a) (f b)])
  | .AssertNeFI a b => (k + 1, [imm .ImmF k b, op2 .AssertNeF (f a) (t k)])
  | .AssertNeE a b => (k, [op2 .AssertNeE (e a) (e b)])
  | .AssertNeEI a b => (k + 1, [immE k b, op2 .AssertNeE (e a) (t k)])
  | .AssertEqEI a b => (k + 1, [immE k b, op2 .AssertEqE (e a) (t k)])
  | .PrintV a => (k, [⟨.PrintV, [[v a]]⟩])
  | .PrintF a => (k, [⟨.PrintF, [[f a]]⟩])
  | .PrintE a => (k, [⟨.PrintE, [[e a]]⟩])
  | .WitnessVar a i => (k, [⟨.WitnessV, [[v a], [.num i]]⟩])
  | .WitnessFelt a i => (k, [⟨.WitnessF, [[f a], [.num i]]⟩])
  | .WitnessExt a i => (k, [⟨.WitnessE, [[e a], [.num i]]⟩])
  | .CircuitCommitVkeyHash a => (k, [⟨.CommitVkeyHash, [[v a]]⟩])
  | .CircuitCommitCommittedValuesDigest a => (k, [⟨.CommitCommittedValuesDigest, [[v a]]⟩])
  | .CircuitCommitVkRoot a => (k, [⟨.CommitVkRoot, [[v a]]⟩])
  | .CircuitFelts2Ext f0 f1 f2 f3 f4 x =>
    (k, [⟨.CircuitFelts2Ext, [[e x], [f f0], [f f1], [f f2], [f f3], [f f4]]⟩])
  | .CycleTracker | .CycleTrackerV2Enter | .CycleTrackerV2Exit => (k, [])
  | .ReduceE a => (k, [⟨.ReduceE, [[e a]]⟩])
  | .CircuitFelt2Var a b => (k, [op2 .CircuitFelt2Var (v b) (f a)])
  | .CircuitVar2FieldOrderLimbs a limbs =>
    (k, [⟨.CircuitVar2FieldOrderLimbs, [limbs.map f, [v a]]⟩])
  | .CircuitV2CommitPublicValues => (k, [])

/-- `emit` on a list of operations, from the allocator state `k`. -/
def run (k : Nat) : List Ir → Nat × List Constraint
  | [] => (k, [])
  | ir :: rest => ((run (one k ir).1 rest).1, (one k ir).2 ++ (run (one k ir).1 rest).2)

end emit

end zkm_recursion_gnark
