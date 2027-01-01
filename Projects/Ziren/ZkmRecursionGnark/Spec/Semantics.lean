module

public import Projects.Ziren.ZkmRecursionGnark.Model.Constraints
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! Meaning of the builder operations of the outer circuit and of the gnark
opcodes, as steps on an assignment of names to values.

The native field is `ZMod r`, the base field `ZMod p` and the extension a
commutative algebra `E` over it. Both relations describe field values. How the
Go circuit represents a base field value inside the native field is the subject
of `Spec/Chip.lean`.

`Ir.step` is written from the documentation of `DslIr` in
`crates/recursion/compiler/src/ir/instructions.rs`. `Constraint.step` is a hand
model of the opcode switch of `Circuit.Define` in
`crates/recursion/gnark-ffi/go/zkm/zkm.go`, lines 145 to 294. -/
namespace zkm_recursion_gnark

/-- Values of the three kinds of names. The Go circuit keeps one map for each kind. -/
@[ext] structure Env (K : Type) (r p : Nat) (E : Type) where
  vars : K → ZMod r
  felts : K → ZMod p
  exts : K → E

/-- What a circuit is compiled against: the extension with its basis, the two
permutations, the witness and the three public inputs. -/
structure Ctx (r p : Nat) (E : Type) where
  ext : (Fin 5 → ZMod p) → E
  coords : E → Fin 5 → ZMod p
  perm3 : List (ZMod r) → List (ZMod r)
  perm16 : List (ZMod p) → List (ZMod p)
  witnessVars : List (ZMod r)
  witnessFelts : List (ZMod p)
  witnessExts : List E
  vkeyHash : ZMod r
  digest : ZMod r
  vkRoot : ZMod r

/-- Assignments in order. A later one of the same name replaces an earlier one. -/
def assign {K V : Type} [DecidableEq K] (m : K → V) : List K → List V → K → V
  | k :: ks, x :: xs => assign (Function.update m k x) ks xs
  | _, _ => m

/-- The `n` low binary digits of `x`, least significant first. -/
def bits (x n : Nat) : List Nat := (List.range n).map fun i => x / 2 ^ i % 2

/-- The `n` low digits of `x` in base `p`, least significant first. -/
def limbsOf (p x n : Nat) : List Nat := (List.range n).map fun i => x / p ^ i % p

def Ext.vec (p : Nat) (c : Ext) : Fin 5 → ZMod p := ![c.c0, c.c1, c.c2, c.c3, c.c4]

variable {K : Type} [DecidableEq K] {r p : Nat} {E : Type}

namespace Env

def setV (σ : Env K r p E) (a : K) (x : ZMod r) : Env K r p E :=
  { σ with vars := Function.update σ.vars a x }

def setF (σ : Env K r p E) (a : K) (x : ZMod p) : Env K r p E :=
  { σ with felts := Function.update σ.felts a x }

def setE (σ : Env K r p E) (a : K) (x : E) : Env K r p E :=
  { σ with exts := Function.update σ.exts a x }

def setVs (σ : Env K r p E) (as : List K) (xs : List (ZMod r)) : Env K r p E :=
  { σ with vars := assign σ.vars as xs }

def setFs (σ : Env K r p E) (as : List K) (xs : List (ZMod p)) : Env K r p E :=
  { σ with felts := assign σ.felts as xs }

/-- The values of the builder's names. -/
def restrict (σ : Env Ref r p E) : Env Nat r p E :=
  ⟨fun i => σ.vars (.var i), fun i => σ.felts (.felt i), fun i => σ.exts (.ext i)⟩

end Env

variable [NeZero r] [NeZero p] [CommRing E] [Algebra (ZMod p) E]

/-- One builder operation takes the values `τ` to `τ'`.

A quotient needs an inverse of the divisor. A selection is stated for a
condition that is zero or one and leaves the result free otherwise. The bits of
a native value are those of some integer below `2 ^ bits` in its residue class,
which is the value itself when `2 ^ bits ≤ r`. An inequality of extension
elements is an inverse of the difference. Printing, cycle tracking, `ReduceE`
and `CircuitV2CommitPublicValues` change nothing. -/
def Ir.step (ctx : Ctx r p E) (τ τ' : Env Nat r p E) : Ir → Prop
  | .ImmV a c => τ' = τ.setV a c
  | .ImmF a c => τ' = τ.setF a c
  | .ImmE a c => τ' = τ.setE a (ctx.ext (c.vec p))
  | .AddV a b c => τ' = τ.setV a (τ.vars b + τ.vars c)
  | .AddVI a b c => τ' = τ.setV a (τ.vars b + c)
  | .AddF a b c => τ' = τ.setF a (τ.felts b + τ.felts c)
  | .AddFI a b c => τ' = τ.setF a (τ.felts b + c)
  | .AddE a b c => τ' = τ.setE a (τ.exts b + τ.exts c)
  | .AddEF a b c => τ' = τ.setE a (τ.exts b + algebraMap (ZMod p) E (τ.felts c))
  | .AddEFI a b c => τ' = τ.setE a (τ.exts b + algebraMap (ZMod p) E c)
  | .AddEI a b c => τ' = τ.setE a (τ.exts b + ctx.ext (c.vec p))
  | .AddEFFI a b c => τ' = τ.setE a (ctx.ext (c.vec p) + algebraMap (ZMod p) E (τ.felts b))
  | .SubV a b c => τ' = τ.setV a (τ.vars b - τ.vars c)
  | .SubF a b c => τ' = τ.setF a (τ.felts b - τ.felts c)
  | .SubFI a b c => τ' = τ.setF a (τ.felts b - c)
  | .SubFIN a b c => τ' = τ.setF a (b - τ.felts c)
  | .SubE a b c => τ' = τ.setE a (τ.exts b - τ.exts c)
  | .SubEF a b c => τ' = τ.setE a (τ.exts b - algebraMap (ZMod p) E (τ.felts c))
  | .SubEI a b c => τ' = τ.setE a (τ.exts b - ctx.ext (c.vec p))
  | .SubEIN a b c => τ' = τ.setE a (ctx.ext (b.vec p) - τ.exts c)
  | .MulV a b c => τ' = τ.setV a (τ.vars b * τ.vars c)
  | .MulVI a b c => τ' = τ.setV a (τ.vars b * c)
  | .MulF a b c => τ' = τ.setF a (τ.felts b * τ.felts c)
  | .MulFI a b c => τ' = τ.setF a (τ.felts b * c)
  | .MulE a b c => τ' = τ.setE a (τ.exts b * τ.exts c)
  | .MulEI a b c => τ' = τ.setE a (τ.exts b * ctx.ext (c.vec p))
  | .MulEF a b c => τ' = τ.setE a (τ.exts b * algebraMap (ZMod p) E (τ.felts c))
  | .DivFIN a b c => ∃ i, τ.felts c * i = 1 ∧ τ' = τ.setF a (b * i)
  | .DivF a b c => ∃ i, τ.felts c * i = 1 ∧ τ' = τ.setF a (τ.felts b * i)
  | .DivEF a b c => ∃ i, τ.felts c * i = 1 ∧ τ' = τ.setE a (τ.exts b * algebraMap (ZMod p) E i)
  | .DivE a b c => ∃ i, τ.exts c * i = 1 ∧ τ' = τ.setE a (τ.exts b * i)
  | .DivEIN a b c => ∃ i, τ.exts c * i = 1 ∧ τ' = τ.setE a (ctx.ext (b.vec p) * i)
  | .NegE a b => τ' = τ.setE a (-τ.exts b)
  | .CircuitNum2BitsV value n output => ∃ m : Nat, output.length ≤ n ∧ m < 2 ^ n ∧
      (m : ZMod r) = τ.vars value ∧ τ' = τ.setVs output ((bits m output.length).map Nat.cast)
  | .CircuitNum2BitsF value output => output.length ≤ 31 ∧
      τ' = τ.setVs output ((bits (τ.felts value).val output.length).map Nat.cast)
  | .CircuitPoseidon2Permute s0 s1 s2 =>
      τ' = τ.setVs [s0, s1, s2] (ctx.perm3 [τ.vars s0, τ.vars s1, τ.vars s2])
  | .CircuitPoseidon2PermuteKoalaBear state => state.length = 16 ∧
      τ' = τ.setFs state (ctx.perm16 (state.map τ.felts))
  | .CircuitSelectV cond a b out => ∃ x, (τ.vars cond = 1 → x = τ.vars a) ∧
      (τ.vars cond = 0 → x = τ.vars b) ∧ τ' = τ.setV out x
  | .CircuitSelectF cond a b out => ∃ x, (τ.vars cond = 1 → x = τ.felts a) ∧
      (τ.vars cond = 0 → x = τ.felts b) ∧ τ' = τ.setF out x
  | .CircuitSelectE cond a b out => ∃ x, (τ.vars cond = 1 → x = τ.exts a) ∧
      (τ.vars cond = 0 → x = τ.exts b) ∧ τ' = τ.setE out x
  | .CircuitExt2Felt f0 f1 f2 f3 f4 e =>
      τ' = τ.setFs [f0, f1, f2, f3, f4] (List.ofFn (ctx.coords (τ.exts e)))
  | .AssertEqV a b => τ' = τ ∧ τ.vars a = τ.vars b
  | .AssertEqVI a b => τ' = τ ∧ τ.vars a = b
  | .AssertEqF a b => τ' = τ ∧ τ.felts a = τ.felts b
  | .AssertEqFI a b => τ' = τ ∧ τ.felts a = b
  | .AssertEqE a b => τ' = τ ∧ τ.exts a = τ.exts b
  | .AssertNeF a b => τ' = τ ∧ τ.felts a ≠ τ.felts b
  | .AssertNeFI a b => τ' = τ ∧ τ.felts a ≠ b
  | .AssertNeE a b => τ' = τ ∧ ∃ i, (τ.exts a - τ.exts b) * i = 1
  | .AssertNeEI a b => τ' = τ ∧ ∃ i, (τ.exts a - ctx.ext (b.vec p)) * i = 1
  | .AssertEqEI a b => τ' = τ ∧ τ.exts a = ctx.ext (b.vec p)
  | .PrintV _ | .PrintF _ | .PrintE _ => τ' = τ
  | .WitnessVar a i => ∃ x, ctx.witnessVars[i]? = some x ∧ τ' = τ.setV a x
  | .WitnessFelt a i => ∃ x, ctx.witnessFelts[i]? = some x ∧ τ' = τ.setF a x
  | .WitnessExt a i => ∃ x, ctx.witnessExts[i]? = some x ∧ τ' = τ.setE a x
  | .CircuitCommitVkeyHash a => τ' = τ ∧ τ.vars a = ctx.vkeyHash
  | .CircuitCommitCommittedValuesDigest a => τ' = τ ∧ τ.vars a = ctx.digest
  | .CircuitCommitVkRoot a => τ' = τ ∧ τ.vars a = ctx.vkRoot
  | .CircuitFelts2Ext f0 f1 f2 f3 f4 e =>
      τ' = τ.setE e (ctx.ext ![τ.felts f0, τ.felts f1, τ.felts f2, τ.felts f3, τ.felts f4])
  | .CycleTracker | .CycleTrackerV2Enter | .CycleTrackerV2Exit => τ' = τ
  | .ReduceE _ => τ' = τ
  | .CircuitFelt2Var a b => τ' = τ.setV b ((τ.felts a).val : ZMod r)
  | .CircuitVar2FieldOrderLimbs a limbs =>
      τ' = τ.setFs limbs ((limbsOf p (τ.vars a).val limbs.length).map Nat.cast)
  | .CircuitV2CommitPublicValues => τ' = τ

/-- The operations in order. -/
def Ir.Run (ctx : Ctx r p E) : Env Nat r p E → List Ir → Env Nat r p E → Prop
  | τ, [], τ' => τ' = τ
  | τ, ir :: rest, τ' => ∃ ρ, ir.step ctx τ ρ ∧ Ir.Run ctx ρ rest τ'

/-- One opcode of the Go circuit takes the values `σ` to `σ'`. An opcode whose
arguments do not have the shape the circuit reads has no step. -/
def Constraint.step (ctx : Ctx r p E) (σ σ' : Env Ref r p E) (c : Constraint) : Prop :=
  match c.opcode with
  | .ImmV => ∃ a k, c.args = [[.ref a], [.num k]] ∧ σ' = σ.setV a k
  | .ImmF => ∃ a k, c.args = [[.ref a], [.num k]] ∧ σ' = σ.setF a k
  | .ImmE => ∃ a c0 c1 c2 c3 c4,
      c.args = [[.ref a], [.num c0, .num c1, .num c2, .num c3, .num c4]] ∧
      σ' = σ.setE a (ctx.ext ![c0, c1, c2, c3, c4])
  | .AddV => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setV a (σ.vars x + σ.vars y)
  | .AddF => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setF a (σ.felts x + σ.felts y)
  | .AddE => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setE a (σ.exts x + σ.exts y)
  | .AddEF => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setE a (σ.exts x + algebraMap (ZMod p) E (σ.felts y))
  | .SubV => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setV a (σ.vars x - σ.vars y)
  | .SubF => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setF a (σ.felts x - σ.felts y)
  | .SubE => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setE a (σ.exts x - σ.exts y)
  | .SubEF => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setE a (σ.exts x - algebraMap (ZMod p) E (σ.felts y))
  | .MulV => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setV a (σ.vars x * σ.vars y)
  | .MulF => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setF a (σ.felts x * σ.felts y)
  | .MulE => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setE a (σ.exts x * σ.exts y)
  | .MulEF => ∃ a x y, c.args = [[.ref a], [.ref x], [.ref y]] ∧
      σ' = σ.setE a (σ.exts x * algebraMap (ZMod p) E (σ.felts y))
  | .DivF => ∃ a x y i, c.args = [[.ref a], [.ref x], [.ref y]] ∧ σ.felts y * i = 1 ∧
      σ' = σ.setF a (σ.felts x * i)
  | .DivE => ∃ a x y i, c.args = [[.ref a], [.ref x], [.ref y]] ∧ σ.exts y * i = 1 ∧
      σ' = σ.setE a (σ.exts x * i)
  | .DivEF => ∃ a x y i, c.args = [[.ref a], [.ref x], [.ref y]] ∧ σ.felts y * i = 1 ∧
      σ' = σ.setE a (σ.exts x * algebraMap (ZMod p) E i)
  | .NegE => ∃ a x, c.args = [[.ref a], [.ref x]] ∧ σ' = σ.setE a (-σ.exts x)
  | .AssertEqV => ∃ x y, c.args = [[.ref x], [.ref y]] ∧ σ' = σ ∧ σ.vars x = σ.vars y
  | .AssertEqF => ∃ x y, c.args = [[.ref x], [.ref y]] ∧ σ' = σ ∧ σ.felts x = σ.felts y
  | .AssertEqE => ∃ x y, c.args = [[.ref x], [.ref y]] ∧ σ' = σ ∧ σ.exts x = σ.exts y
  | .AssertNeF => ∃ x y, c.args = [[.ref x], [.ref y]] ∧ σ' = σ ∧ σ.felts x ≠ σ.felts y
  | .AssertNeE => ∃ x y, c.args = [[.ref x], [.ref y]] ∧ σ' = σ ∧
      ∃ i, (σ.exts x - σ.exts y) * i = 1
  | .Permute => ∃ a b d, c.args = [[.ref a], [.ref b], [.ref d]] ∧
      σ' = σ.setVs [a, b, d] (ctx.perm3 [σ.vars a, σ.vars b, σ.vars d])
  | .PermuteKoalaBear => ∃ s : List Ref, c.args = s.map (fun x => [.ref x]) ∧ s.length = 16 ∧
      σ' = σ.setFs s (ctx.perm16 (s.map σ.felts))
  | .Num2BitsV => ∃ (out : List Ref) (x : Ref) (n m : Nat),
      c.args = [out.map .ref, [.ref x], [.num n]] ∧ out.length ≤ n ∧ m < 2 ^ n ∧
      (m : ZMod r) = σ.vars x ∧ σ' = σ.setVs out ((bits m out.length).map Nat.cast)
  | .Num2BitsF => ∃ (out : List Ref) (x : Ref), c.args = [out.map .ref, [.ref x]] ∧
      out.length ≤ 31 ∧
      σ' = σ.setVs out ((bits (σ.felts x).val out.length).map Nat.cast)
  | .SelectV => ∃ o b x y z, c.args = [[.ref o], [.ref b], [.ref x], [.ref y]] ∧
      (σ.vars b = 1 → z = σ.vars x) ∧ (σ.vars b = 0 → z = σ.vars y) ∧ σ' = σ.setV o z
  | .SelectF => ∃ o b x y z, c.args = [[.ref o], [.ref b], [.ref x], [.ref y]] ∧
      (σ.vars b = 1 → z = σ.felts x) ∧ (σ.vars b = 0 → z = σ.felts y) ∧ σ' = σ.setF o z
  | .SelectE => ∃ o b x y z, c.args = [[.ref o], [.ref b], [.ref x], [.ref y]] ∧
      (σ.vars b = 1 → z = σ.exts x) ∧ (σ.vars b = 0 → z = σ.exts y) ∧ σ' = σ.setE o z
  | .Ext2Felt => ∃ f0 f1 f2 f3 f4 x,
      c.args = [[.ref f0], [.ref f1], [.ref f2], [.ref f3], [.ref f4], [.ref x]] ∧
      σ' = σ.setFs [f0, f1, f2, f3, f4] (List.ofFn (ctx.coords (σ.exts x)))
  | .PrintV | .PrintF | .PrintE | .ReduceE => ∃ a, c.args = [[.ref a]] ∧ σ' = σ
  | .WitnessV => ∃ a i x, c.args = [[.ref a], [.num i]] ∧ ctx.witnessVars[i]? = some x ∧
      σ' = σ.setV a x
  | .WitnessF => ∃ a i x, c.args = [[.ref a], [.num i]] ∧ ctx.witnessFelts[i]? = some x ∧
      σ' = σ.setF a x
  | .WitnessE => ∃ a i x, c.args = [[.ref a], [.num i]] ∧ ctx.witnessExts[i]? = some x ∧
      σ' = σ.setE a x
  | .CommitVkeyHash => ∃ a, c.args = [[.ref a]] ∧ σ' = σ ∧ σ.vars a = ctx.vkeyHash
  | .CommitCommittedValuesDigest => ∃ a, c.args = [[.ref a]] ∧ σ' = σ ∧ σ.vars a = ctx.digest
  | .CommitVkRoot => ∃ a, c.args = [[.ref a]] ∧ σ' = σ ∧ σ.vars a = ctx.vkRoot
  | .CircuitFelts2Ext => ∃ x f0 f1 f2 f3 f4,
      c.args = [[.ref x], [.ref f0], [.ref f1], [.ref f2], [.ref f3], [.ref f4]] ∧
      σ' = σ.setE x (ctx.ext ![σ.felts f0, σ.felts f1, σ.felts f2, σ.felts f3, σ.felts f4])
  | .CircuitFelt2Var => ∃ a x, c.args = [[.ref a], [.ref x]] ∧
      σ' = σ.setV a ((σ.felts x).val : ZMod r)
  | .CircuitVar2FieldOrderLimbs => ∃ (limbs : List Ref) (x : Ref),
      c.args = [limbs.map .ref, [.ref x]] ∧
      σ' = σ.setFs limbs ((limbsOf p (σ.vars x).val limbs.length).map Nat.cast)

/-- The opcodes in order, as the circuit defines its constraints. -/
def Run (ctx : Ctx r p E) : Env Ref r p E → List Constraint → Env Ref r p E → Prop
  | σ, [], σ' => σ' = σ
  | σ, c :: cs, σ' => ∃ ρ, c.step ctx σ ρ ∧ Run ctx ρ cs σ'

end zkm_recursion_gnark
