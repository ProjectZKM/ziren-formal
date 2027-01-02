module

public import Lib.LogUp
public import Projects.Ziren.ZkmRecursionCore.Spec.Machine

@[expose] public section

/-!
The fraction of one lookup at the leaves of the GKR circuit.

Both verifiers call
[`Lookup::eval`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/lookup/lookup.rs#L178-L204)
at every leaf
([native](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L2690-L2698),
[recursive](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/logup_gkr.rs#L410-L423)).
The native one computes with field values and the recursive one emits operations. `Lookup`
and its value are a reviewed hand model of the native computation. `Term` and `Step` are the
emitted operations as the [extractor](../extractor/lookups.rs) prints them.
-/
namespace zkm_recursion_core.fraction

/-- A constant and weighted columns. -/
structure Form (C : Type) where
  const : Nat
  terms : List (C × Nat)
  deriving DecidableEq

/-- A column of the preprocessed or of the main row. -/
inductive Col where
  | prep (i : Nat)
  | main (i : Nat)
  deriving DecidableEq

/-- A lookup of a chip. The columns are names or their values on a row. -/
structure Lookup (C : Type) where
  send : Bool
  kind : Nat
  mult : Form C
  values : List (Form C)
  deriving DecidableEq

def Form.map {C D : Type} (f : C → D) (x : Form C) : Form D :=
  ⟨x.const, x.terms.map fun t => (f t.1, t.2)⟩

/-- The lookup with the values of its columns. -/
def Lookup.map {C D : Type} (f : C → D) (x : Lookup C) : Lookup D :=
  ⟨x.send, x.kind, x.mult.map f, x.values.map (Form.map f)⟩

def Col.read {K : Type} (p m : Nat → K) : Col → K
  | .prep i => p i
  | .main i => m i

section native
variable {K : Type} [Field K]

def Form.value (x : Form K) : K := x.const + (x.terms.map fun t => t.1 * (t.2 : K)).sum

/-- The kind, then the values, then zeros. -/
def Lookup.slots (x : Lookup K) : Nat → K
  | 0 => x.kind
  | i + 1 => ((x.values.map Form.value)[i]?).getD 0

/-- The multiplicity. The sign of a received lookup is applied by the caller. -/
def Lookup.numerator (x : Lookup K) : K := x.mult.value

/-- The challenge plus the fingerprint of the slots under the seeds. -/
def Lookup.denominator (α : K) (seeds : List K) (x : Lookup K) : K :=
  α + Lib.LogUp.fingerprint seeds x.slots

end native

/-- An emitted computation: the challenge, table entry `i`, constant `i`, column `i` and the
number `i`. Constants are the kind and then, for the multiplicity and each value, its constant
and its weights. -/
inductive Term where
  | a
  | b (i : Nat)
  | k (i : Nat)
  | c (i : Nat)
  | n (i : Nat)
  | add (x y : Term)
  | mul (x y : Term)
  deriving DecidableEq

@[inherit_doc] scoped infixl:65 " ∔ " => Term.add
@[inherit_doc] scoped infixl:70 " ⬝ " => Term.mul

/-- Add the terms from the first to the last. -/
def sum : List Term → Term
  | [] => .n 0
  | t :: ts => ts.foldl .add t

/-- An operation on two numbered values. -/
inductive Step where
  | add (x y : Nat)
  | sub (x y : Nat)
  | mul (x y : Nat)
  deriving DecidableEq

section recursive
variable {K : Type} [Field K]

def Term.value (α : K) (β k c : Nat → K) : Term → K
  | .a => α
  | .b i => β i
  | .k i => k i
  | .c i => c i
  | .n i => i
  | .add x y => x.value α β k c + y.value α β k c
  | .mul x y => x.value α β k c * y.value α β k c

/-- The value of an operation on the values computed so far. -/
def Step.value (xs : List K) : Step → K
  | .add x y => xs.getD x 0 + xs.getD y 0
  | .sub x y => xs.getD x 0 - xs.getD y 0
  | .mul x y => xs.getD x 0 * xs.getD y 0

/-- Zero, one, the seeds and the results of the operations. -/
def run (seeds : List K) (steps : List Step) : List K :=
  steps.foldl (fun xs s => xs ++ [s.value xs]) (0 :: 1 :: seeds)

/-- Entry `i` of an emitted equality table. -/
def entry (seeds : List K) (table : List Step × List Nat) (i : Nat) : K :=
  (run seeds table.1).getD (table.2.getD i 0) 0

/-- Numbers of columns of the multiplicity and of each value. -/
def Lookup.shape (x : Lookup K) : List Nat :=
  x.mult.terms.length :: x.values.map fun v => v.terms.length

def Form.constants (x : Form K) : List Nat := x.const :: x.terms.map Prod.snd

def Lookup.constants (x : Lookup K) : List Nat :=
  x.kind :: (x.mult :: x.values).flatMap Form.constants

def Lookup.columns (x : Lookup K) : List K :=
  (x.mult :: x.values).flatMap fun v => v.terms.map Prod.fst

/-- The value of an emitted computation for a lookup. -/
def Lookup.emitted (α : K) (β : Nat → K) (x : Lookup K) (t : Term) : K :=
  t.value α β (fun i => (x.constants.getD i 0 : Nat)) fun i => x.columns.getD i 0

end recursive

/-! The terms that the recursive evaluation builds from the numbers of columns. -/

/-- The sum of `n` weighted columns after the constant. The first product comes first. -/
def form (o q : Nat) : Nat → Term
  | 0 => .k o
  | 1 => .c q ⬝ .k (o + 1) ∔ .k o
  | n + 2 => form o q (n + 1) ∔ .c (q + (n + 1)) ⬝ .k (o + 1 + (n + 1))

/-- `Builder::eval` adds zero to an expression that is not a constant. -/
def numerator (shape : List Nat) : Term :=
  match shape with
  | [] => .n 0
  | 0 :: _ => .k 1
  | (m + 1) :: _ => form 1 0 (m + 1) ∔ .n 0

/-- Add the values to the denominator, from constant `o`, column `q` and table entry `i`. -/
def values (o q i : Nat) (acc : Term) : List Nat → Term
  | [] => acc
  | 0 :: ns => values (o + 1) q (i + 1) (acc ∔ .b i ⬝ .k o) ns
  | (n + 1) :: ns =>
    values (o + 1 + (n + 1)) (q + (n + 1)) (i + 1) (acc ∔ form o q (n + 1) ⬝ .b i) ns

def denominator (shape : List Nat) : Term :=
  match shape with
  | [] => .n 0
  | m :: ns => values (2 + m) m 1 (.a ∔ .b 0 ⬝ .k 0) ns ∔ .n 0

/-! Symbolic values of the operations of an equality table. -/

/-- A value is a seed, zero or the weight of a word of bits. -/
inductive Weight where
  | seed (i : Nat)
  | zero
  | of (word : List Bool)
  deriving DecidableEq

/-- The result of an operation on weights. Multiplying by the next seed appends a one and
subtracting that product appends a zero. -/
def Step.weigh (xs : List Weight) : Step → Option Weight
  | .add x y =>
    match xs[x]?, xs[y]? with
    | some w, some .zero => some w
    | _, _ => none
  | .sub x y =>
    match xs[x]?, xs[y]? with
    | some (.of w), some (.of v) => if v = w ++ [true] then some (.of (w ++ [false])) else none
    | _, _ => none
  | .mul x y =>
    match xs[x]?, xs[y]? with
    | some (.of w), some (.seed i) => if i = w.length then some (.of (w ++ [true])) else none
    | some (.seed i), some (.of w) => if i = w.length then some (.of (w ++ [true])) else none
    | _, _ => none

def weigh (d : Nat) (steps : List Step) : Option (List Weight) :=
  steps.foldlM (fun xs s => (s.weigh xs).map fun w => xs ++ [w])
    (.zero :: .of [] :: (List.range d).map .seed)

/-- The word of `d` bits of `i`, lowest bit first. -/
def word : Nat → Nat → List Bool
  | 0, _ => []
  | d + 1, i => (i % 2 == 1) :: word d (i / 2)

/-- The operations compute the equality table of `d` seeds. -/
def tabulates (d : Nat) (table : List Step × List Nat) : Bool :=
  match weigh d table.1 with
  | none => false
  | some xs => table.2.length == 2 ^ d && (List.range (2 ^ d)).all fun i =>
      decide (xs[table.2.getD i 0]? = some (.of (word d i)))

end zkm_recursion_core.fraction
