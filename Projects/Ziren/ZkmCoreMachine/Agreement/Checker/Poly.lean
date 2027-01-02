module

public import Projects.Ziren.ZkmCoreMachine.Agreement.Checker.Term
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

/-!
# Polynomial identities between terms

The constraints that come from a lookup are written over the tuple of the symbolic form of the
chip, while the lookup argument evaluates affine forms of the columns. `equal` decides
whether two terms have the same expanded polynomial. A variable of the relation with a
definition is replaced by it.
-/
namespace Ziren.Agreement
open Lib.StraightLine

/-- Coefficients by monomial, a monomial being the ascending list of its variables. -/
abbrev Poly := List (List Nat × Nat)

def monomial (s : Nat → F) (m : List Nat) : F := List.rec 1 (fun i _ r => s i * r) m

def Poly.value (s : Nat → F) (q : Poly) : F :=
  List.rec 0 (fun t _ r => (t.2 : F) * monomial s t.1 + r) q

/-- 0 for a smaller, 1 for an equal and 2 for a larger first list. -/
def order (x : List Nat) : List Nat → Nat :=
  List.rec (fun y => match y with
      | [] => 1
      | _ :: _ => 0)
    (fun i _ r y => match y with
      | [] => 2
      | j :: l => match Nat.beq i j, Nat.blt i j with
        | true, _ => r l
        | false, true => 0
        | false, false => 2) x

/-- Add a term. -/
def insert (m : List Nat) (c : Nat) (q : Poly) : Poly :=
  List.rec [(m, c)] (fun t l r => match order m t.1 with
    | 0 => (m, c) :: t :: l
    | 1 => force ((c + t.2) % modulus) fun c => match Nat.beq c 0 with
      | true => l
      | false => (m, c) :: l
    | _ => t :: r) q

def sum (a b : Poly) : Poly := List.rec b (fun t _ r => insert t.1 t.2 r) a

def place (i : Nat) (m : List Nat) : List Nat :=
  List.rec [i] (fun j l r => match Nat.ble i j with
    | true => i :: j :: l
    | false => j :: r) m

def join (a b : List Nat) : List Nat := List.rec b (fun i _ r => place i r) a

def timesTerm (m : List Nat) (c : Nat) (b : Poly) : Poly :=
  List.rec [] (fun t _ r => force (c * t.2 % modulus) fun d => insert (join m t.1) d r) b

def product (a b : Poly) : Poly := List.rec [] (fun t _ r => sum (timesTerm t.1 t.2 b) r) a

section
variable (s : Nat → F)

theorem poly_cons (t : List Nat × Nat) (q : Poly) :
    Poly.value s (t :: q) = (t.2 : F) * monomial s t.1 + Poly.value s q := rfl

theorem poly_nil : Poly.value s [] = 0 := rfl

theorem order_eq {x y : List Nat} (h : order x y = 1) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons j l => exact absurd h (by simp [order])
  | cons i l ih =>
    cases y with
    | nil => exact absurd h (by simp [order])
    | cons j k =>
      change (match Nat.beq i j, Nat.blt i j with
        | true, _ => order l k
        | false, true => 0
        | false, false => 2) = 1 at h
      split at h
      · rename_i e; rw [Nat.eq_of_beq_eq_true e, ih h]
      · exact absurd h (by simp)
      · exact absurd h (by simp)

theorem insert_value (m : List Nat) (c : Nat) (q : Poly) :
    (insert m c q).value s = (c : F) * monomial s m + q.value s := by
  induction q with
  | nil => rfl
  | cons t l ih =>
    change Poly.value s (match order m t.1 with
      | 0 => (m, c) :: t :: l
      | 1 => force ((c + t.2) % modulus) fun c => match Nat.beq c 0 with
        | true => l
        | false => (m, c) :: l
      | _ => t :: insert m c l) = _
    split
    · rw [poly_cons]
    · rename_i h
      rw [force_eq]
      have e : ((c + t.2) % modulus : Nat) = (c : F) + (t.2 : F) := by
        rw [cast_mod cast_modulus, Nat.cast_add]
      split
      · rename_i z
        rw [Nat.eq_of_beq_eq_true z, Nat.cast_zero] at e
        rw [poly_cons, ← order_eq h]
        linear_combination (monomial s m) * e
      · rw [poly_cons, poly_cons, ← order_eq h]
        change ((c + t.2) % modulus : Nat) * monomial s m + _ = _
        rw [e]; ring
    · rw [poly_cons, poly_cons, ih]; ring

theorem sum_value (a b : Poly) : (sum a b).value s = a.value s + b.value s := by
  induction a with
  | nil => exact (zero_add _).symm
  | cons t l ih =>
    change Poly.value s (insert t.1 t.2 (sum l b)) = _
    rw [insert_value, ih, poly_cons]; ring

theorem place_value (i : Nat) (m : List Nat) : monomial s (place i m) = s i * monomial s m := by
  induction m with
  | nil => rfl
  | cons j l ih =>
    change monomial s (match Nat.ble i j with
      | true => i :: j :: l
      | false => j :: place i l) = _
    split
    · rfl
    · change s j * monomial s (place i l) = s i * (s j * monomial s l)
      rw [ih]; ring

theorem join_value (a b : List Nat) : monomial s (join a b) = monomial s a * monomial s b := by
  induction a with
  | nil => exact (one_mul _).symm
  | cons i l ih =>
    change monomial s (place i (join l b)) = s i * monomial s l * monomial s b
    rw [place_value, ih]; ring

theorem timesTerm_value (m : List Nat) (c : Nat) (b : Poly) :
    (timesTerm m c b).value s = (c : F) * monomial s m * b.value s := by
  induction b with
  | nil => exact (mul_zero _).symm
  | cons t l ih =>
    change Poly.value s (force (c * t.2 % modulus) fun d => insert (join m t.1) d
      (timesTerm m c l)) = _
    rw [force_eq, insert_value, ih, join_value, cast_mod cast_modulus, poly_cons]
    push_cast; ring

theorem product_value (a b : Poly) : (product a b).value s = a.value s * b.value s := by
  induction a with
  | nil => exact (zero_mul _).symm
  | cons t l ih =>
    change Poly.value s (sum (timesTerm t.1 t.2 b) (product l b)) = _
    rw [sum_value, timesTerm_value, ih, poly_cons]; ring

end

/-- A power, by squaring. The first argument bounds the number of bits of the exponent. -/
def power (bits : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ a => a) (fun _ r b k a =>
    force (b * b % modulus) fun b' => force (Nat.div k 2) fun k' =>
      match Nat.beq (Nat.mod k 2) 1 with
      | true => force (a * b % modulus) fun a => r b' k' a
      | false => r b' k' a) bits

/-- Variables with a definition, and the polynomial of it unless it has none. -/
abbrev Known := List (Nat × Option Poly)

def Known.find (l : Known) (i : Nat) : Option (Option Poly) :=
  List.rec none (fun d _ r => match Nat.beq d.1 i with
    | true => some d.2
    | false => r) l

def both (f : Poly → Poly → Poly) (x y : Option Poly) : Option Poly :=
  match x, y with
  | some a, some b => some (f a b)
  | _, _ => none

def constant (c : Nat) : Poly := match Nat.beq c 0 with
  | true => []
  | false => [([], c)]

def negate : Poly → Poly := timesTerm [] (modulus - 1)

/-- The expanded polynomial of a term of the relation. -/
def expand (l : Known) (t : Term) : Option Poly :=
  Term.rec (fun n => some (force (n % modulus) constant))
    (fun n => force (power 31 n (modulus - 2) 1) fun c => match Nat.beq (c * n % modulus) 1 with
      | true => some (constant c)
      | false => none)
    (fun i => match l.find i with
      | some q => q
      | none => some [([i], 1)])
    (fun _ => none) (fun _ _ => both sum)
    (fun _ _ => both fun a b => sum a (negate b)) (fun _ _ => both product)
    (fun _ => Option.map negate) t

/-- The terms have the same expanded polynomial. -/
def equal (l : Known) (x y : Term) : Bool :=
  match expand l (.sub x y) with
  | some [] => true
  | _ => false

section
variable {s : Nat → F} {l : Known}

/-- Every definition holds for the values `s`. -/
def Known.Holds (l : Known) (s : Nat → F) : Prop :=
  ∀ d ∈ l, ∀ q, d.2 = some q → s d.1 = q.value s

theorem known_mem {i : Nat} {q : Option Poly} (h : l.find i = some q) : (i, q) ∈ l := by
  induction l with
  | nil => exact absurd h (by simp [Known.find])
  | cons d l ih =>
    change (match Nat.beq d.1 i with
      | true => some d.2
      | false => Known.find l i) = some q at h
    split at h
    · rename_i e
      rw [← Option.some.inj h, ← Nat.eq_of_beq_eq_true e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem constant_value (c : Nat) : (constant c).value s = (c : F) := by
  unfold constant
  split
  · rename_i h; rw [Nat.eq_of_beq_eq_true h, Nat.cast_zero]; rfl
  · change (c : F) * 1 + 0 = _; ring

theorem negate_value (q : Poly) : (negate q).value s = -q.value s := by
  rw [negate, timesTerm_value]
  have : ((modulus - 1 : Nat) : F) = -1 := by decide
  rw [this]; change -1 * 1 * _ = _; ring

theorem both_some {f : Poly → Poly → Poly} {x y : Option Poly} {q : Poly}
    (h : both f x y = some q) : ∃ a b, x = some a ∧ y = some b ∧ f a b = q := by
  unfold both at h
  split at h
  · exact ⟨_, _, rfl, rfl, Option.some.inj h⟩
  · exact absurd h (by simp)

variable [Fact (Nat.Prime modulus)]

theorem expand_value (hk : l.Holds s) (e : Nat → F) {t : Term} {q : Poly}
    (h : expand l t = some q) : t.value e s = q.value s := by
  induction t generalizing q with
  | num n =>
    have h : some (force (n % modulus) constant) = some q := h
    rw [← Option.some.inj h, force_eq, constant_value, cast_mod cast_modulus, value_num]
  | inv n =>
    change (force (power 31 n (modulus - 2) 1) fun c => match Nat.beq (c * n % modulus) 1 with
      | true => some (constant c)
      | false => none) = some q at h
    rw [force_eq] at h
    split at h
    · rename_i z
      have := cast_eq_of_mod (b := 1) (z : Nat.beq _ (1 % modulus) = true)
      push_cast at this
      rw [← Option.some.inj h, constant_value, value_inv, ← inv_of_mul this]
    · exact absurd h (by simp)
  | var i =>
    change (match l.find i with
      | some q => q
      | none => some [([i], 1)]) = some q at h
    split at h
    · rename_i hf; exact hk _ (known_mem hf) _ h
    · rw [← Option.some.inj h]
      change s i = ((1 : Nat) : F) * (s i * 1) + 0
      push_cast; ring
  | entry i => exact absurd h (by simp [expand])
  | add a b iha ihb =>
    obtain ⟨x, y, hx, hy, rfl⟩ := both_some (h : both sum (expand l a) (expand l b) = some q)
    rw [sum_value, value_add, iha hx, ihb hy]
  | sub a b iha ihb =>
    obtain ⟨x, y, hx, hy, rfl⟩ :=
      both_some (h : both (fun a b => sum a (negate b)) (expand l a) (expand l b) = some q)
    rw [sum_value, negate_value, value_sub, iha hx, ihb hy, sub_eq_add_neg]
  | mul a b iha ihb =>
    obtain ⟨x, y, hx, hy, rfl⟩ := both_some (h : both product (expand l a) (expand l b) = some q)
    rw [product_value, value_mul, iha hx, ihb hy]
  | neg a iha =>
    have h : (expand l a).map negate = some q := h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [negate_value, value_neg, iha hx]

theorem equal_value (hk : l.Holds s) (e : Nat → F) {x y : Term} (h : equal l x y = true) :
    x.value e s = y.value e s := by
  unfold equal at h
  split at h
  · rename_i z
    have := expand_value hk e z
    rw [value_sub, poly_nil] at this
    exact sub_eq_zero.mp this
  · exact absurd h (by simp)

end
end Ziren.Agreement
