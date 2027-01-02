module

public import Projects.Ziren.ZkmCoreMachine.Agreement.Checker.Cases

/-! Claims that the relations of the row theorems follow from the chips that the verifiers
evaluate. The instances for the chips of the core machine are checked outside this library by
Projects/Ziren/ZkmCoreMachine/Agreement/check.py. -/
open Ziren.Agreement

namespace Formal

/-- Let `r` be the syntax of one module of the Picus extraction whose reasons pass the check
against the exported chip `c`. On a row on which every exported constraint is zero, whose
lookups have the facts of `Row` and whose selector columns have the values of the module,
every conjunct of the module holds, with the witness that reads the columns in place. `T` is
any relation with the stated facts about the Byte table. -/
public theorem extracted_relation {T : Nat → Nat → Nat → Nat → Nat → Prop} (table : ByteTable T)
    {c : Chip} {r : Relation} (checked : r.Checked c) {p m v : Nat → F} (row : Row T c p m v)
    (chosen : ∀ d ∈ r.env, m d.1 = (d.2 : F)) :
    ∀ fs ∈ r.facts, ∀ f ∈ fs, f.Holds T (r.values p m v) :=
  Relation.sound table checked row chosen

/-- Tuples in the variables of a checked module that pass the comparison are all messages of
the exported lookups of the chip on that bus, in order and with their multiplicities. -/
public theorem extracted_messages {c : Chip} {r : Relation} (checked : r.Checked c)
    {p m v : Nat → F} (chosen : ∀ d ∈ r.env, m d.1 = (d.2 : F)) {ts : List (Term × List Term)}
    {sent shared : Bool} {kind : Nat}
    (same : tuplesCheck r r.known ts (c.bus sent shared kind) = true) :
    (ts.map fun t => (t.1.at (r.values p m v), t.2.map fun x => x.at (r.values p m v))) =
      c.messages sent shared kind p m v :=
  Relation.messages checked chosen same

/-- The witness of a checked module keeps every main column of the row in its place. -/
public theorem extracted_columns {c : Chip} {r : Relation} (checked : r.Checked c)
    {p m v : Nat → F} {i : Nat} (main : i < r.layout.main) : r.values p m v i = m i :=
  Relation.column checked main

/-- Let the hints `q` pass the check against the exported chip `c`. On a row on which every
exported constraint is zero and whose selector columns have the values of `q`, every lookup of
the chip has multiplicity zero. Terms that `q` assumes to be zero are a premise. -/
public theorem quiet_rows {c : Chip} {q : Quiet} (checked : q.Checked c) {p m v : Nat → F}
    (zero : ∀ x ∈ c.folder.constraints p m v, x = 0) (chosen : ∀ d ∈ q.env, m d.1 = (d.2 : F))
    (assumed : ∀ t ∈ q.assumed, Zero (q.values p m v) t) :
    ∀ l ∈ c.lookups, l.mult.value p m v = 0 :=
  Quiet.sound checked zero chosen assumed

/-- Let the hints `q` pass the check against the exported chip `c`. On a row on which every
exported constraint is zero, the selector columns have the values of one of the lists that
`q` allows. -/
public theorem row_cases {c : Chip} {q : Cases} (checked : q.Checked c) {p m v : Nat → F}
    (zero : ∀ x ∈ c.folder.constraints p m v, x = 0) :
    ∃ env ∈ q.allowed, ∀ d ∈ env, m d.1 = (d.2 : F) :=
  Cases.sound checked zero

end Formal
