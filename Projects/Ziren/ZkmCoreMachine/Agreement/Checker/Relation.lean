module

public import Projects.Ziren.ZkmCoreMachine.Agreement.Checker.Poly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

/-!
# An extracted relation against the exported chip

`Chip` is what the verifiers evaluate: the packed constraints of the
[folder export](../../../ZkmRecursionCore/folders.py) and the affine forms of every lookup.
`Row` states that one row satisfies them. `Relation` is the syntax of one module of the Picus
extraction, with a justification for each of its conjuncts, and `Relation.Checked` tests all
of them by computation. `Relation.sound` is the result.
-/
namespace Ziren.Agreement
open Lib.StraightLine zkm_recursion_core

/-! ### The exported chip -/

/-- A constant and the terms `(kind, column, weight)`, with the kinds of the folder export:
1 for a preprocessed and 2 for a main column. -/
structure Affine where
  const : Nat
  terms : List (Nat × Nat × Nat)

def Affine.value (a : Affine) (p m v : Nat → F) : F :=
  a.terms.foldr (fun t r => (t.2.2 : F) * inputs 0 p m v t.1 t.2.1 + r) a.const

/-- A lookup of the chip, with the number of its bus in the order of `LookupKind`. -/
structure Lookup where
  sent : Bool
  shared : Bool
  kind : Nat
  mult : Affine
  values : List Affine

/-- `folder` holds the constraints. A shared lookup crosses shards. -/
structure Chip where
  folder : Folder
  lookups : List Lookup

/-- The tuple `(operation, a1, a2, b, c)` of a Byte lookup is in the table. -/
def Member (T : Nat → Nat → Nat → Nat → Nat → Prop) : List F → Prop
  | [o, a, r, b, c] => T o.val a.val r.val b.val c.val
  | _ => False

/-- One row satisfies the exported constraints of the chip, and the tables and buses of the
shard give the facts that the extractor attaches to a lookup:

- an active Byte lookup is in the table,
- the value words that an active access of the Memory bus consumes hold bytes,
- the argument halves of an active SyscallResult message are below 2^16,
- the last three values of an active Program tuple are zero or one. -/
structure Row (T : Nat → Nat → Nat → Nat → Nat → Prop) (c : Chip) (p m v : Nat → F) : Prop where
  zero : ∀ x ∈ c.folder.constraints p m v, x = 0
  byte : ∀ l ∈ c.lookups, l.sent = true → l.shared = false → l.kind = 4 → l.mult.value p m v ≠ 0 →
    Member T (l.values.map fun a => a.value p m v)
  memory : ∀ l ∈ c.lookups, l.sent = true → l.shared = false → l.kind = 1 →
    l.mult.value p m v ≠ 0 → ∀ a ∈ l.values.drop 3, (a.value p m v).val ≤ 255
  result : ∀ l ∈ c.lookups, l.shared = false → l.kind = 8 → l.mult.value p m v ≠ 0 →
    ∀ a ∈ l.values.drop 4, (a.value p m v).val ≤ 65535
  program : ∀ l ∈ c.lookups, l.sent = true → l.shared = false → l.kind = 2 →
    l.mult.value p m v ≠ 0 → ∀ a ∈ l.values.drop 11, a.value p m v = 0 ∨ a.value p m v = 1

/-- The constraints alone. -/
def Chip.bare (c : Chip) : Chip := ⟨c.folder, []⟩

theorem Row.bare {T : Nat → Nat → Nat → Nat → Nat → Prop} {c : Chip} {p m v : Nat → F}
    (h : ∀ x ∈ c.folder.constraints p m v, x = 0) : Row T c.bare p m v :=
  ⟨h, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-! ### The extracted relation -/

/-- A conjunct of an extracted relation. -/
inductive Conjunct where
  /-- `x = 0` -/
  | zero (x : Term)
  /-- `x.val ≤ n` -/
  | le (x : Term) (n : Nat)
  /-- `x.val < n` -/
  | lt (x : Term) (n : Nat)
  /-- `x.val < y.val` -/
  | below (x y : Term)
  /-- `z = 0 ↔ x.val < y.val` -/
  | iff (z x y : Term)
  /-- Membership of `(op, a, 0, b, c)` in the Byte table. -/
  | bitwise (op : Nat) (a b c : Term)
  /-- Membership of `(ShrCarry, a, r, b, c)` in the Byte table. -/
  | shift (a r b c : Term)

/-- The value of a term of a relation. -/
abbrev Term.at (s : Nat → F) (t : Term) : F := t.value (fun _ => 0) s

def Conjunct.Holds (T : Nat → Nat → Nat → Nat → Nat → Prop) (s : Nat → F) : Conjunct → Prop
  | .zero x => x.at s = 0
  | .le x n => (x.at s).val ≤ n
  | .lt x n => (x.at s).val < n
  | .below x y => (x.at s).val < (y.at s).val
  | .iff z x y => z.at s = 0 ↔ (x.at s).val < (y.at s).val
  | .bitwise op a b c => T op (a.at s).val 0 (b.at s).val (c.at s).val
  | .shift a r b c => T 5 (a.at s).val (r.at s).val (b.at s).val (c.at s).val

/-- A variable that the extractor added. It has the value of a term in the earlier variables.
`entries` are the entries of the symbolic table that are lowered to this term. Two entries can
agree once the selector columns have their values. -/
structure Definition where
  name : Nat
  entries : List Nat
  term : Term

/-- A summand of an identity: a term that vanishes on the row, times a factor. -/
inductive Source where
  /-- The constraint with this index. -/
  | root (k : Nat)
  /-- `x (x - 1)` for a flag `x` of a Program tuple. -/
  | flag (lookup position : Nat)
  /-- `g (g - 1)` for the multiplicity of this index. -/
  | bit (k : Nat)

/-- A multiplicity that is zero or one: `gate (gate - 1)` is the sum of the products. -/
structure Gate where
  gate : Term
  parts : List (Source × Term)

/-- The reason for a conjunct. A number `l` is the index of a lookup. -/
inductive Reason where
  /-- It is the constraint with this index. -/
  | root (k : Nat)
  /-- It is the definition of a variable. -/
  | defined
  /-- It is an identity after the definitions are expanded. -/
  | identity
  /-- The value at a position of a Byte lookup is at most the bound of the operation. -/
  | bound (l op position : Nat)
  | memory (l position : Nat)
  | result (l position : Nat)
  /-- The first result of LTU or MSB is a bit. -/
  | bit (l op : Nat)
  /-- `b - 128 a < 128` for MSB. -/
  | low (l : Nat)
  /-- `a < 128` for AND with 127. -/
  | low7 (l : Nat)
  /-- `(b - a) / 128` is a bit for AND with 127. -/
  | high7 (l : Nat)
  /-- `a` is a bit for AND with 1. -/
  | low1 (l : Nat)
  /-- `(b - a) / 2 < 128` for AND with 1. -/
  | high1 (l : Nat)
  /-- LTU with result one and a constant second operand. -/
  | less (l : Nat)
  /-- LTU with result one. -/
  | below (l : Nat)
  /-- LTU with any result. -/
  | compare (l : Nat)
  /-- Membership in the table. -/
  | table (l : Nat)
  /-- A Range lookup whose width is the sum of `width * flag` over the pairs `(flag, width)`.
  The flags are gates, and the constraint `k` makes their sum one. The conjunct bounds the
  value times the flag at position `i`. -/
  | select (l k : Nat) (flags : List (Nat × Nat)) (i : Nat)

structure Relation where
  layout : Layout
  /-- The values of the selector columns. -/
  env : List (Nat × Nat)
  /-- The entries with a variable of their own, as bits. -/
  cuts : Nat
  depth : Nat
  defs : List Definition
  gates : List Gate
  /-- The conjuncts, in the parts of the extracted file. -/
  facts : List (List Conjunct)
  reasons : List (List Reason)

/-- Set one value. -/
def update (s : Nat → F) (i : Nat) (x : F) (j : Nat) : F :=
  match Nat.beq i j with
  | true => x
  | false => s j

def assign (defs : List Definition) (s : Nat → F) : Nat → F :=
  List.rec id (fun d _ r s => r (update s d.name (d.term.at s))) defs s

/-- The values of the variables of the relation on a row. -/
def Relation.values (r : Relation) (p m v : Nat → F) : Nat → F :=
  assign r.defs (r.layout.place p m v)

/-! ### The checks -/

/-- Syntactic equality of terms of the relation. -/
def alike (x : Term) : Term → Bool :=
  Term.rec (fun n t => match t with
      | .num k => Nat.beq n k
      | _ => false)
    (fun n t => match t with
      | .inv k => Nat.beq n k
      | _ => false)
    (fun i t => match t with
      | .var j => Nat.beq i j
      | _ => false)
    (fun _ _ => false)
    (fun _ _ f g t => match t with
      | .add a b => f a && g b
      | _ => false)
    (fun _ _ f g t => match t with
      | .sub a b => f a && g b
      | _ => false)
    (fun _ _ f g t => match t with
      | .mul a b => f a && g b
      | _ => false)
    (fun _ f t => match t with
      | .neg a => f a
      | _ => false) x

/-- Every variable of the term is below `n`. -/
def earlier (n : Nat) (t : Term) : Bool :=
  Term.rec (fun _ => true) (fun _ => true) (fun i => Nat.blt i n) (fun _ => false)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ a => a) t

/-- The names increase from `n`, and each term reads earlier variables. -/
def ordered (defs : List Definition) : Nat → Bool :=
  List.rec (fun _ => true) (fun d _ r n => Nat.ble n d.name && earlier d.name d.term &&
    r (Nat.succ d.name)) defs

def definition (defs : List Definition) (i : Nat) : Option Term :=
  List.rec none (fun d _ r => match Nat.beq d.name i with
    | true => some d.term
    | false => r) defs

/-- The variables of the entries. -/
def named (defs : List Definition) : List (Nat × Nat) :=
  defs.flatMap fun d => d.entries.map fun i => (d.name, i)

/-- The polynomials of the other definitions. -/
def polys (defs : List Definition) : Known → Known :=
  List.rec id (fun d _ r l => match d.entries with
    | [] => r ((d.name, expand l d.term) :: l)
    | _ :: _ => r l) defs

section
variable (c : Chip) (r : Relation)

/-- The term of the constraint `k` under the assignment. -/
def constraintTerm (k : Nat) : Term :=
  convert c.folder.native c.folder.consts r.layout r.env r.cuts r.depth (c.folder.root k)

/-- The term that the entry `i` was lowered to. -/
def entryTerm (i : Nat) : Term :=
  node c.folder.native c.folder.consts r.layout r.env
    (convert c.folder.native c.folder.consts r.layout r.env r.cuts r.depth) i

/-- Each term of a named entry comes from it, with the names of the earlier ones. -/
def entriesCheck (defs : List Definition) : List (Nat × Nat) → Bool :=
  List.rec (fun _ => true) (fun d _ rest l =>
    (d.entries.all fun i => same l (entryTerm c r i) d.term) &&
      rest ((d.entries.map fun i => (d.name, i)) ++ l)) defs

/-- An affine form under the assignment. -/
def affineTerm (a : Affine) : Option Term :=
  List.rec (some (.num a.const)) (fun t _ rest => match r.layout.source r.env t.1 t.2.1, rest with
    | some x, some y => some (plus (scale x t.2.2) y)
    | _, _ => none) a.terms

/-- The term equals the form. -/
def isForm (known : Known) (x : Term) (a : Affine) : Bool :=
  match affineTerm r a with
  | some y => equal known x y
  | none => false

def isConst (known : Known) (a : Affine) (n : Nat) : Bool := isForm r known (.num n) a

def sourceTerm : Source → Option Term
  | .root k => match Nat.blt k c.folder.count with
    | true => some (constraintTerm c r k)
    | false => none
  | .flag l j => match c.lookups[l]? with
    | some x => match x.sent, x.shared, Nat.beq x.kind 2, isConst r [] x.mult 1, (x.values.drop 11)[j]? with
      | true, false, true, true, some a => (affineTerm r a).map fun t => .mul t (.sub t (.num 1))
      | _, _, _, _, _ => none
    | none => none
  | .bit _ => none

/-- The terms of the gates before the current one are in `gates`. -/
def partTerm (gates : List Term) (s : Source) : Option Term :=
  match s with
  | .bit k => gates[k]?.map fun t => .mul t (.sub t (.num 1))
  | s => sourceTerm c r s

def partsTerm (gates : List Term) (parts : List (Source × Term)) : Option Term :=
  List.rec (some (.num 0)) (fun q _ rest => match partTerm c r gates q.1, rest with
    | some x, some y => some (.add (.mul x q.2) y)
    | _, _ => none) parts

def gatesCheck (known : Known) (gates : List Gate) : List Term → Bool :=
  List.rec (fun _ => true) (fun g _ rest l => (match partsTerm c r l g.parts with
      | some t => equal known (.mul g.gate (.sub g.gate (.num 1))) t
      | none => false) && rest (l ++ [g.gate])) gates

/-- The term is one of the gates. -/
def isGate (known : Known) (x : Term) : Bool := r.gates.any fun g => equal known x g.gate

/-- The term of the multiplicity of a lookup that is zero or one. -/
def multiplicity (known : Known) (x : Lookup) : Option Term :=
  match affineTerm r x.mult with
  | some t => match equal known t (.num 1) || isGate r known t with
    | true => some t
    | false => none
  | none => none

/-- The multiplicity and the five terms of the Byte lookup `l` with the operation `op`. -/
def byteTerms (known : Known) (l op : Nat) : Option (Term × Term × Term × Term × Term) :=
  match c.lookups[l]? with
  | some x => match x.sent, x.shared, Nat.beq x.kind 4 && Nat.blt op 11, x.values with
    | true, false, true, [o, a, k, b, e] => match isConst r known o op, multiplicity r known x,
        affineTerm r a, affineTerm r k, affineTerm r b, affineTerm r e with
      | true, some m, some a, some k, some b, some e => some (m, a, k, b, e)
      | _, _, _, _, _, _ => none
    | _, _, _, _ => none
  | none => none

/-- The multiplicity and a term of the lookup `l` of the bus `kind`. -/
def busTerms (known : Known) (l kind skip j : Nat) (direction : Bool → Bool) : Option (Term × Term) :=
  match c.lookups[l]? with
  | some x => match direction x.sent, x.shared, Nat.beq x.kind kind, multiplicity r known x,
      (x.values.drop skip)[j]? with
    | true, false, true, some m, some a => (affineTerm r a).map fun t => (m, t)
    | _, _, _, _, _ => none
  | none => none

/-- An upper bound of the value at a position of a table row, `1` for the first result, `3` and
`4` for the operands. `b` is the first operand, which is the width for Range. -/
def limit (op position : Nat) (b : Nat) : Nat :=
  match Nat.beq op 10, Nat.beq op 8, Nat.beq op 6 || Nat.beq op 7, position with
  | true, _, _, 1 => 2 ^ b - 1
  | true, _, _, _ => modulus
  | _, true, _, 1 => 65535
  | _, true, _, _ => 0
  | _, _, true, 1 => 1
  | _, _, _, _ => 255

/-- A literal width, and zero for any other operand. -/
def literal (known : Known) (b : Term) : Nat :=
  match expand known b with
  | some [([], n)] => n
  | _ => 0

/-- `m x` -/
def gated (x m : Term) : Term := .mul x m

def one : Term := .num 1

def total (l : List Term) : Term := List.rec (.num 0) (fun x _ r => .add x r) l

def reasonCheck (known : Known) (names : List (Nat × Nat)) (f : Conjunct) : Reason → Bool
  | .root k => match f with
    | .zero x => Nat.blt k c.folder.count && same names (constraintTerm c r k) x
    | _ => false
  | .defined => match f with
    | .zero (.sub (.var i) x) => match definition r.defs i with
      | some y => alike x y
      | none => false
    | .zero (.var i) => match definition r.defs i with
      | some y => alike (.num 0) y
      | none => false
    | _ => false
  | .identity => match f with
    | .zero x => equal known x (.num 0)
    | _ => false
  | .bound l op j => match f, byteTerms c r known l op with
    | .le x n, some (m, a, _, b, e) => match j with
      | 1 => equal known x (gated a m) && Nat.ble (limit op 1 (literal known b)) n &&
          (!Nat.beq op 10 || (Nat.blt (literal known b) 32 &&
            equal known b (.num (literal known b))))
      | 3 => equal known x (gated b m) && Nat.ble (limit op 3 0) n
      | 4 => equal known x (gated e m) && Nat.ble (limit op 4 0) n
      | _ => false
    | _, _ => false
  | .memory l j => match f, busTerms c r known l 1 3 j (fun s => s) with
    | .le x n, some (m, a) => equal known x (gated a m) && Nat.ble 255 n
    | _, _ => false
  | .result l j => match f, busTerms c r known l 8 4 j (fun _ => true) with
    | .le x n, some (m, a) => equal known x (gated a m) && Nat.ble 65535 n
    | _, _ => false
  | .bit l op => match f, byteTerms c r known l op with
    | .zero x, some (m, a, _, _, _) => (Nat.beq op 6 || Nat.beq op 7) &&
        equal known x (.mul m (.mul a (.sub a one)))
    | _, _ => false
  | .low l => match f, byteTerms c r known l 7 with
    | .le x n, some (m, a, _, b, _) => Nat.ble 127 n &&
        equal known x (gated (.sub b (.mul a (.num 128))) m)
    | _, _ => false
  | .low7 l => match f, byteTerms c r known l 0 with
    | .lt x n, some (m, a, _, _, e) => Nat.ble 128 n && equal known e (.num 127) &&
        equal known x (gated a m)
    | _, _ => false
  | .high7 l => match f, byteTerms c r known l 0 with
    | .zero x, some (m, a, _, b, e) => equal known e (.num 127) &&
        equal known x (.mul m (.mul (.mul (.sub b a) (.inv 128))
          (.sub (.mul (.sub b a) (.inv 128)) one)))
    | _, _ => false
  | .low1 l => match f, byteTerms c r known l 0 with
    | .zero x, some (m, a, _, _, e) => equal known e one &&
        equal known x (.mul m (.mul a (.sub a one)))
    | _, _ => false
  | .high1 l => match f, byteTerms c r known l 0 with
    | .le x n, some (m, a, _, b, e) => Nat.ble 127 n && equal known e one &&
        equal known x (gated (.mul (.sub b a) (.inv 2)) m)
    | _, _ => false
  | .less l => match f, byteTerms c r known l 6 with
    | .lt x n, some (m, a, _, b, e) => Nat.blt 0 n && Nat.blt n modulus && equal known a one &&
        equal known e (.num n) && equal known x (gated b m)
    | _, _ => false
  | .below l => match f, byteTerms c r known l 6 with
    | .below x y, some (m, a, _, b, e) => equal known a one && equal known x (gated b m) &&
        equal known y (.add (gated e m) (.sub one m))
    | _, _ => false
  | .compare l => match f, byteTerms c r known l 6 with
    | .iff z x y, some (m, a, _, b, e) => equal known z (.sub (gated a m) one) &&
        equal known x (gated b m) && equal known y (gated e m)
    | _, _ => false
  | .table l => match f with
    | .bitwise op a' b' e' => match byteTerms c r known l op with
      | some (m, a, k, b, e) => (Nat.beq op 0 || Nat.beq op 1 || Nat.beq op 2 || Nat.beq op 9) &&
          equal known k (.num 0) && equal known b' (gated b m) && equal known e' (gated e m) &&
          equal known a' (.add (gated a m) (.mul (.sub one m)
            (.num (match Nat.beq op 9 with
              | true => 255
              | false => 0))))
      | none => false
    | .shift a' k' b' e' => match byteTerms c r known l 5 with
      | some (m, a, k, b, e) => equal known a' (gated a m) && equal known k' (gated k m) &&
          equal known b' (gated b m) && equal known e' (gated e m)
      | none => false
    | _ => false

  | .select l k flags i => match f, byteTerms c r known l 10, flags[i]? with
    | .le x n, some (m, a, _, b, _), some (v, w) => equal known m one && Nat.blt k c.folder.count &&
        flags.all (fun d => isGate r known (.var d.1)) && Nat.blt flags.length modulus &&
        (equal known (constraintTerm c r k) (.sub (total (flags.map fun d => .var d.1)) one) ||
          equal known (.neg (constraintTerm c r k)) (.sub (total (flags.map fun d => .var d.1)) one)) &&
        equal known b (total (flags.map fun d => .mul (.var d.1) (.num d.2))) &&
        Nat.blt w 32 && Nat.ble (2 ^ w - 1) n && equal known x (.mul a (.var v))
    | _, _, _ => false

/-- One reason for each conjunct. -/
def partCheck (known : Known) (names : List (Nat × Nat)) (fs : List Conjunct) : List Reason → Bool :=
  List.rec (fun l => match l with
      | [] => true
      | _ => false)
    (fun f _ rest l => match l with
      | [] => false
      | x :: l => reasonCheck c r known names f x && rest l) fs

/-- The polynomials of the definitions of the relation. -/
def Relation.known : Known := polys r.defs []

/-- The parts of the check. Each is a closed Boolean computation. -/
structure Relation.Checked : Prop where
  ordered : ordered r.defs r.layout.fresh = true
  entries : entriesCheck c r r.defs [] = true
  gates : gatesCheck c r r.known r.gates [] = true
  parts : List.Forall₂ (fun f w => partCheck c r r.known (named r.defs) f w = true)
    r.facts r.reasons

end
end Ziren.Agreement
