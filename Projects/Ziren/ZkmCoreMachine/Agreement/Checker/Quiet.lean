module

public import Projects.Ziren.ZkmCoreMachine.Agreement.Checker.Message
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-!
# Rows without an instruction

The extracted modules cover the rows with a selector set. `Quiet.Checked` tests that every
other row takes part in no lookup: when the selector columns are zero, each multiplicity is
zero by the constraints.
-/
namespace Ziren.Agreement
open Lib.StraightLine zkm_recursion_core

/-- A term that is zero, as the sum of products of constraints and earlier zero terms. -/
inductive Origin where
  | root (k : Nat)
  | zero (k : Nat)

/-- `assumed` are terms that are zero for another reason. Each entry of `zeros` has the
summands that give it. `uses` names for each lookup the summands of its multiplicity. -/
structure Quiet where
  layout : Layout
  env : List (Nat × Nat)
  depth : Nat
  assumed : List Term
  zeros : List (Term × List (Origin × Term))
  uses : List (List (Origin × Term))

/-- The relation without conjuncts that reads the tables. -/
def Quiet.relation (q : Quiet) : Relation :=
  ⟨q.layout, q.env, 0, q.depth, [], [], [], []⟩

section
variable (c : Chip) (q : Quiet)

def originTerm (l : List Term) : Origin → Option Term
  | .root k => match Nat.blt k c.folder.count with
    | true => some (constraintTerm c q.relation k)
    | false => none
  | .zero k => l[k]?

def productsTerm (l : List Term) (parts : List (Origin × Term)) : Option Term :=
  List.rec (some (.num 0)) (fun x _ rest => match originTerm c q l x.1, rest with
    | some a, some b => some (.add (.mul a x.2) b)
    | _, _ => none) parts

def vanishes (l : List Term) (t : Term) (parts : List (Origin × Term)) : Bool :=
  match productsTerm c q l parts with
  | some x => equal [] t x
  | none => false

def zerosCheck (zs : List (Term × List (Origin × Term))) : List Term → Bool :=
  List.rec (fun _ => true) (fun z _ rest l => vanishes c q l z.1 z.2 && rest (l ++ [z.1])) zs

def quietCheck (l : List Term) (ls : List Lookup) : List (List (Origin × Term)) → Bool :=
  List.rec (fun us => match us with
      | [] => true
      | _ => false)
    (fun x _ rest us => match us with
      | [] => false
      | u :: us => (match affineTerm q.relation x.mult with
        | some t => vanishes c q l t u
        | none => false) && rest us) ls

structure Quiet.Checked : Prop where
  zeros : zerosCheck c q q.zeros q.assumed = true
  uses : quietCheck c q (q.assumed ++ q.zeros.map Prod.fst) c.lookups q.uses = true

end

variable {c : Chip} {q : Quiet} {p m v : Nat → F}

/-- The values of the columns. -/
abbrev Quiet.values (q : Quiet) (p m v : Nat → F) : Nat → F := q.layout.place p m v

/-- The term is zero and holds no entry of the table. -/
def Zero (s : Nat → F) (t : Term) : Prop := ∀ e : Nat → F, t.value e s = 0

private theorem facts (chosen : ∀ d ∈ q.env, m d.1 = (d.2 : F)) :
    Values c q.relation p m v (q.values p m v) :=
  row_values (c := c) (r := q.relation) rfl rfl chosen

theorem productsTerm_zero (zero : ∀ x ∈ c.folder.constraints p m v, x = 0)
    (chosen : ∀ d ∈ q.env, m d.1 = (d.2 : F)) {l : List Term}
    (hl : ∀ t ∈ l, Zero (q.values p m v) t) {parts : List (Origin × Term)} {t : Term}
    (ht : productsTerm c q l parts = some t) :
    t.value (entries c.folder.native c.folder.consts p m v) (q.values p m v) = 0 := by
  induction parts generalizing t with
  | nil =>
    rw [← Option.some.inj (show some (Term.num 0) = some t from ht), value_num, Nat.cast_zero]
  | cons x parts ih =>
    change (match originTerm c q l x.1, productsTerm c q l parts with
      | some a, some b => some (.add (.mul a x.2) b)
      | _, _ => none) = some t at ht
    split at ht
    · rename_i a b ha hb
      have za : a.value (entries c.folder.native c.folder.consts p m v) (q.values p m v) = 0 := by
        cases e : x.1 with
        | root k =>
          rw [e] at ha
          change (match Nat.blt k c.folder.count with
            | true => some (constraintTerm c q.relation k)
            | false => none) = some a at ha
          split at ha
          · rename_i hk
            rw [← Option.some.inj ha, constraintTerm,
              convert_value (facts (c := c) (p := p) (v := v) chosen).agrees]
            exact zero _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by simpa using hk), rfl⟩)
          · exact absurd ha (by simp)
        | zero k =>
          rw [e] at ha
          exact hl a (List.mem_of_getElem? ha) _
      rw [← Option.some.inj ht, value_add, value_mul, za, ih hb]
      ring
    · exact absurd ht (by simp)

theorem vanishes_zero (zero : ∀ x ∈ c.folder.constraints p m v, x = 0)
    (chosen : ∀ d ∈ q.env, m d.1 = (d.2 : F)) {l : List Term}
    (hl : ∀ t ∈ l, Zero (q.values p m v) t) {t : Term} {parts : List (Origin × Term)}
    (h : vanishes c q l t parts = true) : Zero (q.values p m v) t := by
  unfold vanishes at h
  split at h
  · rename_i x hx
    intro e
    unfold equal at h
    split at h
    · rename_i z
      obtain ⟨_, _, ha, _, _⟩ := both_some
        (z : both (fun a b => sum a (negate b)) (expand [] t) (expand [] x) = some [])
      rw [expand_value no_known e ha,
        ← expand_value no_known (entries c.folder.native c.folder.consts p m v) ha]
      have := expand_value (s := q.values p m v) no_known
        (entries c.folder.native c.folder.consts p m v) z
      rw [value_sub, poly_nil, productsTerm_zero zero chosen hl hx, sub_zero] at this
      exact this
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem zerosCheck_zero (zero : ∀ x ∈ c.folder.constraints p m v, x = 0)
    (chosen : ∀ d ∈ q.env, m d.1 = (d.2 : F)) {zs : List (Term × List (Origin × Term))}
    {l : List Term} (hl : ∀ t ∈ l, Zero (q.values p m v) t) (h : zerosCheck c q zs l = true) :
    ∀ t ∈ l ++ zs.map Prod.fst, Zero (q.values p m v) t := by
  induction zs generalizing l with
  | nil => simpa using hl
  | cons z zs ih =>
    have h : (vanishes c q l z.1 z.2 && zerosCheck c q zs (l ++ [z.1])) = true := h
    rw [Bool.and_eq_true] at h
    have next : ∀ t ∈ l ++ [z.1], Zero (q.values p m v) t := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hl t ht
      · rw [List.mem_singleton.mp ht]
        exact vanishes_zero zero chosen hl h.1
    have := ih next h.2
    rwa [List.append_assoc] at this

/-- A constraint of the chip on the row, as a term that the check finds equal to it. -/
theorem Quiet.constraint (q : Quiet) (zero : ∀ x ∈ c.folder.constraints p m v, x = 0)
    (chosen : ∀ d ∈ q.env, m d.1 = (d.2 : F)) (k : Nat) (t : Term)
    (h : vanishes c q [] t [(.root k, .num 1)] = true) : t.at (q.values p m v) = 0 :=
  vanishes_zero zero chosen (fun _ h => absurd h List.not_mem_nil) h _

/-- **A row without an instruction takes part in no lookup.** Let a row satisfy the exported
constraints and let its selector columns have the values of `q`, which are zero in every use.
If the terms that `q` assumes are zero on the row, then so is every multiplicity. -/
theorem Quiet.sound (checked : q.Checked c) (zero : ∀ x ∈ c.folder.constraints p m v, x = 0)
    (chosen : ∀ d ∈ q.env, m d.1 = (d.2 : F))
    (assumed : ∀ t ∈ q.assumed, Zero (q.values p m v) t) :
    ∀ l ∈ c.lookups, l.mult.value p m v = 0 := by
  have all := zerosCheck_zero zero chosen assumed checked.zeros
  have uses := checked.uses
  generalize q.uses = us at uses
  generalize c.lookups = ls at uses ⊢
  induction ls generalizing us with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons x ls ih =>
    cases us with
    | nil => exact absurd uses (by simp [quietCheck])
    | cons u us =>
      have uses : ((match affineTerm q.relation x.mult with
        | some t => vanishes c q (q.assumed ++ q.zeros.map Prod.fst) t u
        | none => false) && quietCheck c q (q.assumed ++ q.zeros.map Prod.fst) ls us) = true := uses
      rw [Bool.and_eq_true] at uses
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · have h := uses.1
        split at h
        · rename_i t ht
          rw [← affineTerm_value (facts (c := c) (p := p) (v := v) chosen) ht]
          exact vanishes_zero zero chosen all h _
        · exact absurd h (by simp)
      · exact ih us uses.2 l hl

end Ziren.Agreement
