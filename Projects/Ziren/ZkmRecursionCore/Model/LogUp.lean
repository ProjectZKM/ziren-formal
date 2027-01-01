module

public import Projects.Ziren.ZkmRecursionCore.Model.Tables
public import Lib.LogUp

@[expose] public section

/-!
The lookup check of the recursion machine, stated on rows.

This is a reviewed hand model of the pinned sources and is not extracted. Each
lookup of a row contributes the fraction that
[`generate_interaction_vals`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/row_gkr/first_layer.rs#L29-L54)
and [`Lookup::eval`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/lookup/lookup.rs#L161-L187)
compute: the multiplicity, negated for a receive, over the challenge plus the
inner product of the equality table of the seed with the lookup kind and the
values. The [verifier](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/shard_level/verifier.rs#L2318-L2423)
samples the challenge and the seed, rejects a zero denominator at the output
of the fraction tree and requires the local fractions to sum to zero when the
machine has no public-values lookups.
-/
namespace zkm_recursion_core
open Spec.Ziren.Machine Lib.LogUp

variable {E : Type} [Field E]

/-- Seed coordinates. The widest lookup has a kind and six values, and the
table is sized to the next power of two. -/
def seedDim : Nat := 3

/-- Slots of a memory message: the lookup kind `Memory = 1`, the address and
the five coordinates of the block. -/
def slots (cast : Base →+* E) (k : Base × Block Base) : Nat → E
  | 0 => 1
  | 1 => cast k.1
  | i + 2 => if h : i < 5 then cast (k.2 ⟨i, h⟩) else 0

/-- Multiplicity and message of every lookup of a row. A receive is negated. -/
def Row.entries (cast : Base →+* E) (r : Row) : List (E × (Base × Block Base)) :=
  (sends r.chip r.fixed r.main).map (fun x => (cast x.mult, (x.addr, x.val))) ++
    (receives r.chip r.fixed r.main).map (fun x => (-cast x.mult, (x.addr, x.val)))

/-- Number of lookups of the rows. -/
def lookups (rows : List Row) : Nat :=
  (rows.map fun r => (sends r.chip r.fixed r.main).length +
    (receives r.chip r.fixed r.main).length).sum

/-- Denominator of a message at a challenge and a seed. -/
def denominator (cast : Base →+* E) (α : E) (seed : Fin seedDim → E) (k : Base × Block Base) : E :=
  α + fingerprint (List.ofFn seed) (slots cast k)

/-- Every denominator is nonzero and the fractions of all rows sum to zero. -/
def Accepts (cast : Base →+* E) (rows : List Row) (α : E) (seed : Fin seedDim → E) : Prop :=
  Passes (rows.flatMap (Row.entries cast)) (denominator cast α seed)

instance [DecidableEq E] (cast : Base →+* E) (rows : List Row) (α : E) (seed : Fin seedDim → E) :
    Decidable (Accepts cast rows α seed) :=
  inferInstanceAs (Decidable (Passes _ _))

end zkm_recursion_core
