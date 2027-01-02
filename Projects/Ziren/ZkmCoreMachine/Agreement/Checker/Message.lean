module

public import Projects.Ziren.ZkmCoreMachine.Agreement.Checker.Reasons

@[expose] public noncomputable section

/-!
# The messages and ports of an extracted relation

The theorems on the rows read the tuples of the buses, and the ports of the extracted file,
as terms in the variables of the relation. Here they are compared with the lookups of the
exported chip.
-/
namespace Ziren.Agreement
open Lib.StraightLine zkm_recursion_core

/-- The multiplicity and the values of a lookup on a row. -/
def Lookup.message (l : Lookup) (p m v : Nat → F) : F × List F :=
  (l.mult.value p m v, l.values.map fun a => a.value p m v)

def onBus (sent shared : Bool) (kind : Nat) (l : Lookup) : Bool :=
  Bool.and (Bool.and (match sent with
    | true => l.sent
    | false => not l.sent) (match shared with
    | true => l.shared
    | false => not l.shared)) (Nat.beq l.kind kind)

/-- The lookups that the chip sends to or receives from one bus. -/
def Chip.bus (c : Chip) (sent shared : Bool) (kind : Nat) : List Lookup :=
  c.lookups.filter (onBus sent shared kind)

/-- The messages of a row on one bus. Byte has the kind 4, Memory 1, Program 2, Syscall 6,
SyscallHalves 15, SyscallResult 8, State 9 and CommitChain 16. -/
def Chip.messages (c : Chip) (sent shared : Bool) (kind : Nat) (p m v : Nat → F) :
    List (F × List F) :=
  (c.bus sent shared kind).map fun l => l.message p m v

/-- Where a port comes from. -/
inductive Port where
  /-- The value at position `j` of message `n` of a bus, times the multiplicity. -/
  | bus (sent shared : Bool) (kind n j : Nat)
  /-- An input of the row: kind 1 for the preprocessed columns, 2 for the main columns and 3
  for the public values. -/
  | column (kind i : Nat)
  /-- The product of two main columns. -/
  | product (i j : Nat)

def Port.value (c : Chip) (p m v : Nat → F) : Port → F
  | .bus sent shared kind n j => match (c.bus sent shared kind)[n]? with
    | some l => match l.values[j]? with
      | some a => a.value p m v * l.mult.value p m v
      | none => 0
    | none => 0
  | .column kind i => inputs 0 p m v kind i
  | .product i j => inputs 0 p m v 2 i * inputs 0 p m v 2 j

/-! ### The checks -/

section
variable (c : Chip) (r : Relation) (known : Known)

def formsCheck (xs : List Term) : List Affine → Bool :=
  List.rec (fun l => match l with
      | [] => true
      | _ => false)
    (fun x _ rest l => match l with
      | [] => false
      | a :: l => isForm r known x a && rest l) xs

def tuplesCheck (ts : List (Term × List Term)) : List Lookup → Bool :=
  List.rec (fun l => match l with
      | [] => true
      | _ => false)
    (fun t _ rest l => match l with
      | [] => false
      | x :: l => isForm r known t.1 x.mult && formsCheck r known t.2 x.values && rest l) ts

def portCheck (x : Term) : Port → Bool
  | .bus sent shared kind n j => match (c.bus sent shared kind)[n]? with
    | some l => match l.values[j]? with
      | some a => match affineTerm r a, affineTerm r l.mult with
        | some a, some m => equal known x (.mul a m)
        | _, _ => false
      | none => false
    | none => false
  | .column kind i => match r.layout.source r.env kind i with
    | some y => equal known x y
    | none => false
  | .product i j => match r.layout.source r.env 2 i, r.layout.source r.env 2 j with
    | some y, some z => equal known x (.mul y z)
    | _, _ => false

def portsCheck (xs : List Term) : List Port → Bool :=
  List.rec (fun l => match l with
      | [] => true
      | _ => false)
    (fun x _ rest l => match l with
      | [] => false
      | q :: l => portCheck c r known x q && rest l) xs

end

/-- The lookups on a bus whose multiplicity is not the constant zero in the module. -/
def Relation.live (r : Relation) (c : Chip) (sent shared : Bool) (kind : Nat) : List Lookup :=
  (c.bus sent shared kind).filter fun l => match isForm r [] (.num 0) l.mult with
    | true => false
    | false => true

/-! ### Soundness -/

section
variable {c : Chip} {r : Relation} {p m v s : Nat → F}

theorem formsCheck_value (h : Values c r p m v s) {xs : List Term} {l : List Affine}
    (hx : formsCheck r r.known xs l = true) :
    (xs.map fun x => x.at s) = l.map fun a => a.value p m v := by
  induction xs generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons => exact absurd hx (by simp [formsCheck])
  | cons x xs ih =>
    cases l with
    | nil => exact absurd hx (by simp [formsCheck])
    | cons a l =>
      have hx : (isForm r r.known x a && formsCheck r r.known xs l) = true := hx
      rw [Bool.and_eq_true] at hx
      rw [List.map_cons, List.map_cons, isForm_value h h.polys hx.1, ih hx.2]

theorem tuplesCheck_value (h : Values c r p m v s) {ts : List (Term × List Term)}
    {l : List Lookup} (ht : tuplesCheck r r.known ts l = true) :
    (ts.map fun t => (t.1.at s, t.2.map fun x => x.at s)) = l.map fun x => x.message p m v := by
  induction ts generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons => exact absurd ht (by simp [tuplesCheck])
  | cons t ts ih =>
    cases l with
    | nil => exact absurd ht (by simp [tuplesCheck])
    | cons x l =>
      have ht : (isForm r r.known t.1 x.mult && formsCheck r r.known t.2 x.values &&
        tuplesCheck r r.known ts l) = true := ht
      rw [Bool.and_eq_true, Bool.and_eq_true] at ht
      rw [List.map_cons, List.map_cons, isForm_value h h.polys ht.1.1,
        formsCheck_value h ht.1.2, ih ht.2]
      rfl

theorem portCheck_value (h : Values c r p m v s) {x : Term} {q : Port}
    (hx : portCheck c r r.known x q = true) : x.at s = q.value c p m v := by
  cases q with
  | bus sent shared kind n j =>
    change (match (c.bus sent shared kind)[n]? with
      | some l => match l.values[j]? with
        | some a => match affineTerm r a, affineTerm r l.mult with
          | some a, some m => equal r.known x (.mul a m)
          | _, _ => false
        | none => false
      | none => false) = true at hx
    change _ = (match (c.bus sent shared kind)[n]? with
      | some l => match l.values[j]? with
        | some a => a.value p m v * l.mult.value p m v
        | none => 0
      | none => 0)
    split at hx
    · rename_i l hl
      split at hx
      · rename_i a ha
        split at hx
        · rename_i y z hy hz
          rw [Term.at, equal_value h.polys _ hx, ← affineTerm_value h hy, ← affineTerm_value h hz]
          rfl
        · exact absurd hx (by simp)
      · exact absurd hx (by simp)
    · exact absurd hx (by simp)
  | column kind i =>
    change (match r.layout.source r.env kind i with
      | some y => equal r.known x y
      | none => false) = true at hx
    split at hx
    · rename_i y hy
      rw [Term.at, equal_value h.polys _ hx, source_value h.agrees _ hy]
      rfl
    · exact absurd hx (by simp)
  | product i j =>
    change (match r.layout.source r.env 2 i, r.layout.source r.env 2 j with
      | some y, some z => equal r.known x (.mul y z)
      | _, _ => false) = true at hx
    split at hx
    · rename_i y z hy hz
      rw [Term.at, equal_value h.polys _ hx, value_mul, source_value h.agrees _ hy,
        source_value h.agrees _ hz]
      rfl
    · exact absurd hx (by simp)

theorem portsCheck_value (h : Values c r p m v s) {xs : List Term} {l : List Port}
    (hx : portsCheck c r r.known xs l = true) :
    (xs.map fun x => x.at s) = l.map fun q => q.value c p m v := by
  induction xs generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons => exact absurd hx (by simp [portsCheck])
  | cons x xs ih =>
    cases l with
    | nil => exact absurd hx (by simp [portsCheck])
    | cons a l =>
      have hx : (portCheck c r r.known x a && portsCheck c r r.known xs l) = true := hx
      rw [Bool.and_eq_true] at hx
      rw [List.map_cons, List.map_cons, portCheck_value h hx.1, ih hx.2]

/-- **The tuples of a relation are the messages of the exported chip** on every row whose
selector columns have the values of the module. -/
theorem Relation.messages (checked : r.Checked c) (chosen : ∀ d ∈ r.env, m d.1 = (d.2 : F))
    {ts : List (Term × List Term)} {sent shared : Bool} {kind : Nat}
    (ht : tuplesCheck r r.known ts (c.bus sent shared kind) = true) :
    (ts.map fun t => (t.1.at (r.values p m v), t.2.map fun x => x.at (r.values p m v))) =
      c.messages sent shared kind p m v :=
  tuplesCheck_value (row_values (c := c) checked.ordered checked.entries chosen) ht

/-- As `Relation.messages`, without the lookups whose multiplicity is zero in the module. -/
theorem Relation.live_messages (checked : r.Checked c)
    (chosen : ∀ d ∈ r.env, m d.1 = (d.2 : F)) {ts : List (Term × List Term)}
    {sent shared : Bool} {kind : Nat}
    (ht : tuplesCheck r r.known ts (r.live c sent shared kind) = true) :
    (ts.map fun t => (t.1.at (r.values p m v), t.2.map fun x => x.at (r.values p m v))) =
      (r.live c sent shared kind).map fun l => l.message p m v :=
  tuplesCheck_value (row_values (c := c) checked.ordered checked.entries chosen) ht

/-- A lookup on the bus that is not live has multiplicity zero on the row. -/
theorem Relation.idle (checked : r.Checked c) (chosen : ∀ d ∈ r.env, m d.1 = (d.2 : F))
    {sent shared : Bool} {kind : Nat} {l : Lookup} (hl : l ∈ c.bus sent shared kind)
    (out : l ∉ r.live c sent shared kind) : l.mult.value p m v = 0 := by
  have h := row_values (c := c) (p := p) (v := v) checked.ordered checked.entries chosen
  cases e : isForm r [] (.num 0) l.mult with
  | true => exact (isForm_value h no_known e).symm.trans ((value_num _ _ _).trans Nat.cast_zero)
  | false => exact absurd (List.mem_filter.mpr ⟨hl, by simp only [e]⟩) out

/-- **The ports of a relation are entries of the exported lookups and columns** on every row
whose selector columns have the values of the module. -/
theorem Relation.ports (checked : r.Checked c) (chosen : ∀ d ∈ r.env, m d.1 = (d.2 : F))
    {xs : List Term} {l : List Port} (hx : portsCheck c r r.known xs l = true) :
    (xs.map fun x => x.at (r.values p m v)) = l.map fun q => q.value c p m v :=
  portsCheck_value (row_values (c := c) checked.ordered checked.entries chosen) hx

/-- A main column without a value in the module keeps its place in the witness. -/
theorem Relation.column (checked : r.Checked c) {i : Nat} (hi : i < r.layout.main) :
    r.values p m v i = m i :=
  (assign_earlier checked.ordered _
    (Nat.lt_of_lt_of_le hi (by unfold Layout.fresh; omega))).trans (ite_eq_left hi)

end
end Ziren.Agreement
