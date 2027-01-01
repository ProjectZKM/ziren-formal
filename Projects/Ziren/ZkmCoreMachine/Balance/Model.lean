module

public import Projects.Ziren.ZkmCoreMachine.Balance.Shape
public import Lib.LogUp
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
The lookup checks of the core machine, stated on the lookups of the rows.

This is a reviewed hand model of the pinned sources and is not extracted. The
[check](check.py) pins the digest of each source text named here.

A lookup has a kind, values, a multiplicity and a direction. Its fraction is the
multiplicity, negated for a receive, over the challenge plus the inner product of the
equality table of the seed with the kind and the values
([`generate_interaction_vals`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/row_gkr/first_layer.rs#L29-L54),
[`Lookup::eval`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/lookup/lookup.rs#L161-L187)).

The machine [moves](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/chip.rs#L64-L73)
the global lookups of every chip out of the shard proofs. A shard proof holds the local
lookups of its chips. A global proof holds the global lookups of the tables it opens.
-/
namespace Ziren.Balance
open Lib.LogUp

variable {B E : Type} [Field B] [Field E]

/-- One lookup of one row, or of the public values. -/
structure Lookup (B : Type) where
  send : Bool
  mult : B
  msg : Message B

/-- The multiplicity, negated for a receive, and the message over the challenge field. -/
def Lookup.entry (cast : B →+* E) (x : Lookup B) : E × Message E :=
  (if x.send then cast x.mult else -cast x.mult, ⟨x.msg.kind, x.msg.values.map cast⟩)

def entries (cast : B →+* E) (xs : List (Lookup B)) : List (E × Message E) :=
  xs.map (Lookup.entry cast)

/-- Denominator of a message at a challenge and a seed of `d` coordinates. A message
with more values than the table has entries after the first loses the later values,
as in the pinned `zip`. -/
def denominator {d : Nat} (α : E) (seed : Fin d → E) (μ : Message E) : E :=
  α + fingerprint (List.ofFn seed) μ.slots

/-- Seed coordinates of a shard whose widest lookup has `widest` values: the table has
the next power of two of `widest + 1` entries
([verifier](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/verifier.rs#L369-L375)). -/
def seedDim (widest : Nat) : Nat := Nat.clog 2 (widest + 1)

/-- The local lookups of one shard: those of the rows of its chips and those of its
public values. `widest` is the largest number of values that a local lookup of a chip
of the shard declares. -/
structure Shard (B : Type) where
  widest : Nat
  rows : List (Lookup B)
  publics : List (Lookup B)

def Shard.lookups (s : Shard B) : List (Lookup B) := s.rows ++ s.publics

/-- A lookup has a kind below `p`, and the number of values of its kind if the kind has
one number of values in the scope. -/
def Formed (global : Bool) (p : Nat) (x : Lookup B) : Prop :=
  x.msg.kind < p ∧ ∀ t ∈ uniform, t.1 = global → t.2.1 = x.msg.kind → x.msg.values.length = t.2.2

/-- The rows hold lookups that the chips of the shard declare, and the public lookups
have the extracted kinds and numbers of values. -/
structure Shard.Valid (p : Nat) (s : Shard B) : Prop where
  rows : ∀ x ∈ s.rows, x.msg.values.length ≤ s.widest ∧ Formed false p x
  publics : s.publics.map (fun x => (x.send, x.msg.kind, x.msg.values.length)) = publicLookups

/-- The local check of a shard
([verifier](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/verifier.rs#L2388-L2417)).
The table holds the kind and the values of the public lookups, whose
[fractions](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/air/public_values_folder.rs#L100-L123)
read one entry for each. Every denominator is nonzero, and the fractions of the rows
and of the public values sum to zero. -/
def LocalAccepts (cast : B →+* E) (s : Shard B) (α : E) (seed : Fin (seedDim s.widest) → E) :
    Prop :=
  publicLookups.all (fun t => t.2.2 + 1 ≤ 2 ^ seedDim s.widest) ∧
    Passes (entries cast s.lookups) (denominator α seed)

instance [DecidableEq E] (cast : B →+* E) (s : Shard B) (α : E)
    (seed : Fin (seedDim s.widest) → E) : Decidable (LocalAccepts cast s α seed) :=
  inferInstanceAs (Decidable (_ ∧ Passes _ _))

/-- A global lookup has a kind below `p` and the number of values of its kind. -/
def GlobalFormed (p : Nat) (x : Lookup B) : Prop :=
  x.msg.kind < p ∧ (true, x.msg.kind, x.msg.values.length) ∈ uniform

/-- The cross-shard check. Each list holds the global lookups of the tables that one
global proof opens. The proof exposes the sum of their fractions at the cross-shard
challenge, with nonzero denominators. The recursion
[adds](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/machine/global_jagged.rs#L253-L255)
the sums of the proofs of one program,
[adds](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/machine/compress_jagged.rs#L655-L657)
the sums of the children of a compress program, and
[requires](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/machine/complete.rs#L70-L72)
the total of a complete proof to be zero. -/
def GlobalAccepts (cast : B →+* E) (proofs : List (List (Lookup B))) (α : E)
    (seed : Fin globalSeedDim → E) : Prop :=
  (∀ xs ∈ proofs, ∀ x ∈ entries cast xs, denominator α seed x.2 ≠ 0) ∧
    (proofs.map fun xs =>
      ((entries cast xs).map fun x => x.1 / denominator α seed x.2).sum).sum = 0

instance [DecidableEq E] (cast : B →+* E) (proofs : List (List (Lookup B))) (α : E)
    (seed : Fin globalSeedDim → E) : Decidable (GlobalAccepts cast proofs α seed) :=
  inferInstanceAs (Decidable ((∀ xs ∈ proofs, ∀ x ∈ entries cast xs, denominator α seed x.2 ≠ 0) ∧
    (proofs.map fun xs =>
      ((entries cast xs).map fun x => x.1 / denominator α seed x.2).sum).sum = 0))

end Ziren.Balance
