module

public import Projects.Ziren.ZkmCoreMachine.Agreement.Checker.Quiet
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-!
# The selector columns of a row

`Cases.Checked` tests that the constraints leave only given values for the selector columns.
Each column is a bit by a constraint, and an assignment of bits that agrees with none of the
given lists makes some constraint a nonzero constant.
-/
namespace Ziren.Agreement
open Lib.StraightLine zkm_recursion_core

/-- `bits` holds each selector column with the constraint that is `x (x - 1)`, up to the sign
that the factor gives. `roots` are the constraints that exclude assignments. -/
structure Cases where
  layout : Layout
  depth : Nat
  bits : List (Nat × Nat × Nat)
  roots : List Nat
  allowed : List (List (Nat × Nat))

/-- All assignments of bits to the columns. -/
def assignments (columns : List Nat) : List (List (Nat × Nat)) :=
  List.rec [[]] (fun i _ r => r.map (fun e => (i, 0) :: e) ++ r.map fun e => (i, 1) :: e) columns

/-- Every value of the first list is in the second one. -/
def covers (a env : List (Nat × Nat)) : Bool :=
  a.all fun d => env.any fun e => Nat.beq d.1 e.1 && Nat.beq d.2 e.2

section
variable (c : Chip) (q : Cases)

/-- The hints that only read the tables under an assignment. -/
def Cases.reader (env : List (Nat × Nat)) : Quiet := ⟨q.layout, env, q.depth, [], [], []⟩

def bitCheck (b : Nat × Nat × Nat) : Bool :=
  vanishes c (q.reader []) [] (.mul (.var b.1) (.sub (.var b.1) (.num 1))) [(.root b.2.1, .num b.2.2)]

/-- The constraint is a nonzero constant under the assignment. -/
def refutes (env : List (Nat × Nat)) (k : Nat) : Bool :=
  Nat.blt k c.folder.count && match constraintTerm c (q.reader env).relation k with
    | .num n => !Nat.beq (n % modulus) 0
    | _ => false

def caseCheck (env : List (Nat × Nat)) : Bool :=
  q.allowed.any (fun a => covers a env) || q.roots.any (refutes c q env)

structure Cases.Checked : Prop where
  places : q.bits.all (fun b => Nat.blt b.1 q.layout.main) = true
  bits : q.bits.all (bitCheck c q) = true
  cases : (assignments (q.bits.map Prod.fst)).all (caseCheck c q) = true

end

variable {c : Chip} {q : Cases} {p m v : Nat → F}

theorem covers_values {a env : List (Nat × Nat)} (h : covers a env = true)
    (values : ∀ d ∈ env, m d.1 = (d.2 : F)) : ∀ d ∈ a, m d.1 = (d.2 : F) := by
  intro d hd
  obtain ⟨e, he, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp h d hd)
  rw [Bool.and_eq_true] at eq
  rw [Nat.eq_of_beq_eq_true eq.1, Nat.eq_of_beq_eq_true eq.2]
  exact values e he

/-- Bits have one of the assignments. -/
theorem assignment_exists {columns : List Nat} (bits : ∀ i ∈ columns, m i = 0 ∨ m i = 1) :
    ∃ env ∈ assignments columns, ∀ d ∈ env, m d.1 = (d.2 : F) := by
  induction columns with
  | nil => exact ⟨[], List.mem_singleton_self _, fun _ h => absurd h List.not_mem_nil⟩
  | cons i columns ih =>
    obtain ⟨env, he, h⟩ := ih fun j hj => bits j (List.mem_cons_of_mem _ hj)
    have step (b : Nat) (hb : m i = (b : F)) : ∀ d ∈ (i, b) :: env, m d.1 = (d.2 : F) := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hb
      · exact h d hd
    change ∃ e ∈ (assignments columns).map (fun e => (i, 0) :: e) ++
      (assignments columns).map (fun e => (i, 1) :: e), _
    rcases bits i List.mem_cons_self with hb | hb
    · exact ⟨(i, 0) :: env, List.mem_append_left _ (List.mem_map_of_mem he),
        step 0 (hb.trans Nat.cast_zero.symm)⟩
    · exact ⟨(i, 1) :: env, List.mem_append_right _ (List.mem_map_of_mem he),
        step 1 (hb.trans Nat.cast_one.symm)⟩

/-- **The cases of a row.** On a row that satisfies the exported constraints the selector
columns have the values of one of the allowed lists. -/
theorem Cases.sound (checked : q.Checked c) (zero : ∀ x ∈ c.folder.constraints p m v, x = 0) :
    ∃ env ∈ q.allowed, ∀ d ∈ env, m d.1 = (d.2 : F) := by
  have bits : ∀ i ∈ q.bits.map Prod.fst, m i = 0 ∨ m i = 1 := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    have place : b.1 < q.layout.main := by simpa using List.all_eq_true.mp checked.places b hb
    have h := vanishes_zero (q := q.reader []) zero (fun _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil) (List.all_eq_true.mp checked.bits b hb) fun _ => 0
    rw [value_mul, value_sub, value_num, value_var, Nat.cast_one] at h
    have e : (q.reader []).values p m v b.1 = m b.1 := ite_eq_left place
    rw [e] at h
    exact bit_of_square h
  obtain ⟨env, he, h⟩ := assignment_exists bits
  have hc := List.all_eq_true.mp checked.cases env he
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · obtain ⟨a, ha, e⟩ := List.any_eq_true.mp hc
    exact ⟨a, ha, covers_values e h⟩
  · exfalso
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hc
    unfold refutes at hk
    rw [Bool.and_eq_true] at hk
    obtain ⟨hk, hn⟩ := hk
    have agrees := (row_values (c := c) (r := (q.reader env).relation) (p := p) (v := v) rfl rfl
      h).agrees
    have z : (constraintTerm c (q.reader env).relation k).value
        (entries c.folder.native c.folder.consts p m v) ((q.reader env).relation.values p m v) = 0 := by
      rw [constraintTerm, convert_value agrees]
      exact zero _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by simpa using hk), rfl⟩)
    split at hn
    · rename_i n e
      rw [e, value_num] at z
      have := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff n modulus).mp z)
      rw [this] at hn
      exact absurd hn (by decide)
    · exact absurd hn (by simp)

end Ziren.Agreement
