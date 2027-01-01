module

public import Projects.Ziren.ZkmRecursionCore.Model.Compiler
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-! A second implementation of the compiler model for whole programs. The
tables are binary tries and the read counts are kept per address, so one
operation costs a number of steps logarithmic in the size of the state. Every
result is evaluated before it is stored. `Proofs/Fast.lean` relates it to the
model. -/
namespace zkm_recursion_core.compiler.fast
open Spec.Ziren.Machine

/-- A table from natural numbers to natural numbers. The key is consumed from its low bit. -/
inductive Trie where
  | leaf
  | node (l : Trie) (v : Option Nat) (r : Trie)

/-- Evaluate a table before it is used. -/
def Trie.seq {α : Type} (t : Trie) (k : Trie → α) : α :=
  match t with
  | .leaf => k .leaf
  | .node l v r => k (.node l v r)

/-- Evaluate a number before it is used. -/
def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def Trie.get : Trie → Nat → Option Nat
  | .leaf, _ => none
  | .node l v r, k =>
    match Nat.beq k 0 with
    | true => v
    | false =>
      match Nat.beq (k % 2) 1 with
      | true => force (k / 2) l.get
      | false => force (k / 2 - 1) r.get

/-- Store `x` at `k`, for a key with `k + 1 < 2 ^ fuel`. -/
def Trie.set : Nat → Trie → Nat → Nat → Trie
  | 0, t, _, _ => t
  | f + 1, .leaf, k, x =>
    match Nat.beq k 0 with
    | true => .node .leaf (some x) .leaf
    | false =>
      match Nat.beq (k % 2) 1 with
      | true => force (k / 2) fun j => (set f .leaf j x).seq fun l => .node l none .leaf
      | false => force (k / 2 - 1) fun j => (set f .leaf j x).seq fun r => .node .leaf none r
  | f + 1, .node l v r, k, x =>
    match Nat.beq k 0 with
    | true => .node l (some x) r
    | false =>
      match Nat.beq (k % 2) 1 with
      | true => force (k / 2) fun j => (set f l j x).seq fun l' => .node l' v r
      | false => force (k / 2 - 1) fun j => (set f r j x).seq fun r' => .node l v r'

/-- An injective code of the constants. -/
def code : Imm → Nat
  | .f c => 2 * c
  | .e c => 2 * Nat.pair (Nat.pair c.c0 c.c1) (Nat.pair (Nat.pair c.c2 c.c3) c.c4) + 1

/-- Key widths of the tables of addresses and of constants. -/
def width : Nat := 64
def wide : Nat := 300

/-- The compiler state with tables. `cnt` holds the count of each address in
the log of the model and `len` its length. -/
structure State where
  next : Nat
  regs : Trie
  cmap : Trie
  clist : List (Imm × Nat)
  cnt : Trie
  len : Nat

def State.res (s : State) : Arg → Nat
  | .reg i => (s.regs.get i).getD 0
  | .const c => (s.cmap.get (code c)).getD 0

def State.count (s : State) (a : Nat) : Nat := (s.cnt.get a).getD 0

/-- Log `n` reads of the address `a`. -/
def bump (a n : Nat) (s : State) : Option State :=
  match s with
  | ⟨next, regs, cmap, clist, cnt, len⟩ =>
    match Nat.blt a (2 ^ width) with
    | false => none
    | true =>
      force ((cnt.get a).getD 0 + n) fun m => (cnt.set (width + 1) a m).seq fun cnt' =>
        force (len + n) fun len' => some ⟨next, regs, cmap, clist, cnt', len'⟩

def constAddr (c : Imm) (s : State) : Option (Nat × State) :=
  match s with
  | ⟨next, regs, cmap, clist, cnt, len⟩ =>
    force (code c) fun key =>
      match cmap.get key with
      | some a => some (a, ⟨next, regs, cmap, clist, cnt, len⟩)
      | none =>
        match Nat.beq (next + 1) size, Nat.blt key (2 ^ wide) with
        | false, true =>
          force (next + 1) fun next' => (cmap.set (wide + 1) key next).seq fun cmap' =>
            some (next, ⟨next', regs, cmap', (c, next) :: clist, cnt, len⟩)
        | _, _ => none

/-- Bind the unassigned register `i` to the address `a`. -/
def bind (i a : Nat) (s : State) : Option State :=
  match s with
  | ⟨next, regs, cmap, clist, cnt, len⟩ =>
    match regs.get i, Nat.blt i (2 ^ width) with
    | none, true => (regs.set (width + 1) i a).seq fun regs' => some ⟨next, regs', cmap, clist, cnt, len⟩
    | _, _ => none

/-- Allocate the next address. -/
def fresh (s : State) : Option (Nat × State) :=
  match s with
  | ⟨next, regs, cmap, clist, cnt, len⟩ =>
    match Nat.beq (next + 1) size with
    | true => none
    | false => force (next + 1) fun next' => some (next, ⟨next', regs, cmap, clist, cnt, len⟩)

def act : Act → State → Option State
  | .write (.reg i), s =>
    match fresh s with
    | none => none
    | some (a, s1) => bind i a s1
  | .write (.const _), _ => none
  | .read (.reg i), s =>
    match s.regs.get i with
    | none => none
    | some a => bump a 1 s
  | .read (.const c), s =>
    match constAddr c s with
    | none => none
    | some (a, s1) => bump a 1 s1
  | .ghost (.reg i), s =>
    match s.regs.get i with
    | none => none
    | some _ => some s
  | .ghost (.const c), s =>
    match constAddr c s with
    | none => none
    | some (_, s1) => some s1
  | .alias (.reg i) (.const c), s =>
    match constAddr c s with
    | none => none
    | some (a, s1) => bind i a s1
  | .alias _ _, _ => none

def run : List Act → State → Option State
  | [], s => some s
  | a :: as, s =>
    match act a s with
    | none => none
    | some s1 => run as s1

def temps : List Nat → State → Option (List Nat × State)
  | [], s => some ([], s)
  | n :: ns, s =>
    match fresh s with
    | none => none
    | some (a, s1) =>
      match bump a n s1 with
      | none => none
      | some s2 =>
        match temps ns s2 with
        | none => none
        | some (t, s3) => some (a :: t, s3)

def step (d : Dsl Arg) (s : State) : Option (List (Op Nat) × State) :=
  match d.ok with
  | false => none
  | true =>
    match temps d.temps s with
    | none => none
    | some (t, s1) =>
      match run d.acts s1 with
      | none => none
      | some s2 => some ((d.map s2.res).emit t, s2)

/-- All operations, with the instructions of each in reverse order of emission. -/
def body : List (Dsl Arg) → State → List (List (Op Nat)) → Option (List (List (Op Nat)) × State)
  | [], s, acc => some (acc, s)
  | d :: ds, s, acc =>
    match step d s with
    | none => none
    | some (ops, s1) => body ds s1 (ops :: acc)

def prologue (s : State) : List (Op Nat) := s.clist.reverse.map fun p => .write p.2 p.1.block 0

def start : State := ⟨0, .leaf, .leaf, [], .leaf, 0⟩

/-- The instructions and the number of counted reads. -/
def compile (prog : List Ir) : Option (List (Op Nat) × Nat) :=
  match prog.all Ir.ok with
  | false => none
  | true =>
    match body (prog.map Ir.norm) start [] with
    | none => none
    | some (acc, s) => some ((prologue s ++ acc.reverse.flatten).map (fill s.count), s.len)

end zkm_recursion_core.compiler.fast
