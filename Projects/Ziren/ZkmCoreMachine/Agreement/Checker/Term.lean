module

public import Mathlib.Data.ZMod.Basic
public import Projects.Ziren.ZkmRecursionCore.Proofs.Folder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

/-!
# Terms of an extracted relation

The Picus extractor lowers a symbolic expression of the chip by folding constants after the
selector columns have their values. `Term` is the syntax of its output and `convert` repeats
that lowering on the packed table of the symbolic form. `same` compares the two up to the
spelling of constants. A large subterm is a variable of its own in the relation. `convert`
stops at such an entry, and `same` accepts the variable when the list of known entries
relates the two.
-/
namespace Ziren.Agreement
open Lib.StraightLine

abbrev modulus : Nat := 2130706433

/-- The base field of the chips. -/
abbrev F := ZMod modulus

/-- A polynomial of a relation. `entry i` stands for the value of the entry `i` of the
symbolic table. No relation contains it. -/
inductive Term where
  | num (n : Nat)
  | inv (n : Nat)
  | var (i : Nat)
  | entry (i : Nat)
  | add (x y : Term)
  | sub (x y : Term)
  | mul (x y : Term)
  | neg (x : Term)

/-- A numeral as the extracted file writes it. -/
def number : Nat → F
  | 0 => 0
  | 1 => 1
  | n + 2 => OfNat.ofNat (n + 2)

theorem number_eq (n : Nat) : number n = (n : F) := by
  match n with
  | 0 => exact Nat.cast_zero.symm
  | 1 => exact Nat.cast_one.symm
  | n + 2 => rfl

/-- The value of a term for values of the entries and of the variables. -/
def Term.value (e s : Nat → F) (t : Term) : F :=
  Term.rec number (fun n => (number n)⁻¹) s e (fun _ _ x y => x + y) (fun _ _ x y => x - y)
    (fun _ _ x y => x * y) (fun _ x => -x) t

section
variable (e s : Nat → F)
@[simp] theorem value_num (n : Nat) : (Term.num n).value e s = (n : F) := number_eq n
@[simp] theorem value_inv (n : Nat) : (Term.inv n).value e s = (n : F)⁻¹ :=
  congrArg (fun x : F => x⁻¹) (number_eq n)
@[simp] theorem value_var (i : Nat) : (Term.var i).value e s = s i := rfl
@[simp] theorem value_entry (i : Nat) : (Term.entry i).value e s = e i := rfl
@[simp] theorem value_add (x y : Term) :
    (Term.add x y).value e s = x.value e s + y.value e s := rfl
@[simp] theorem value_sub (x y : Term) :
    (Term.sub x y).value e s = x.value e s - y.value e s := rfl
@[simp] theorem value_mul (x y : Term) :
    (Term.mul x y).value e s = x.value e s * y.value e s := rfl
@[simp] theorem value_neg (x : Term) : (Term.neg x).value e s = -x.value e s := rfl
end

theorem cast_modulus : ((modulus : Nat) : F) = 0 := ZMod.natCast_self modulus

theorem cast_eq_of_mod {a b : Nat} (h : Nat.beq (a % modulus) (b % modulus) = true) :
    (a : F) = b := cast_eq cast_modulus h

/-! ### Operations with the simplifications of the extractor -/

/-- The sum, with constants folded and a zero dropped. -/
def plus (x y : Term) : Term :=
  match x, y with
  | .num a, .num b => .num ((a + b) % modulus)
  | .num a, y => match Nat.beq a 0 with
    | true => y
    | false => .add (.num a) y
  | x, .num b => match Nat.beq b 0 with
    | true => x
    | false => .add x (.num b)
  | x, y => .add x y

/-- The difference, with constants folded and a subtracted zero dropped. -/
def minus (x y : Term) : Term :=
  match x, y with
  | .num a, .num b => .num ((a + (modulus - b % modulus)) % modulus)
  | x, .num b => match Nat.beq b 0 with
    | true => x
    | false => .sub x (.num b)
  | x, y => .sub x y

/-- The product with a constant. -/
def scale (x : Term) (c : Nat) : Term :=
  match Nat.beq c 0, Nat.beq c 1 with
  | true, _ => .num 0
  | false, true => x
  | false, false => match x with
    | .num a => .num (a * c % modulus)
    | x => .mul x (.num c)

/-- The product, with a constant as the second factor. -/
def times (x y : Term) : Term :=
  match x with
  | .num a => scale y a
  | x => match y with
    | .num b => scale x b
    | y => .mul x y

def minusOf (x : Term) : Term :=
  match x with
  | .num a => .num ((modulus - a % modulus) % modulus)
  | x => .neg x

section
variable (e s : Nat → F)

theorem cast_sub_mod (b : Nat) : ((modulus - b % modulus : Nat) : F) = -(b : F) := by
  rw [Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt _ (by decide))), cast_modulus, cast_mod cast_modulus,
    zero_sub]

theorem plus_value (x y : Term) : (plus x y).value e s = x.value e s + y.value e s := by
  have zl (a : Nat) (y : Term) : (match Nat.beq a 0 with
      | true => y
      | false => Term.add (.num a) y).value e s = (a : F) + y.value e s := by
    split
    · rename_i h; rw [Nat.eq_of_beq_eq_true h, Nat.cast_zero, zero_add]
    · simp
  have zr (b : Nat) (x : Term) : (match Nat.beq b 0 with
      | true => x
      | false => Term.add x (.num b)).value e s = x.value e s + (b : F) := by
    split
    · rename_i h; rw [Nat.eq_of_beq_eq_true h, Nat.cast_zero, add_zero]
    · simp
  unfold plus
  split
  · simp only [value_num, cast_mod cast_modulus, Nat.cast_add]
  · simpa using zl _ _
  · simpa using zr _ _
  · rfl

theorem minus_value (x y : Term) : (minus x y).value e s = x.value e s - y.value e s := by
  unfold minus
  split
  · simp only [value_num, cast_mod cast_modulus, Nat.cast_add, cast_sub_mod, sub_eq_add_neg]
  · split
    · rename_i h; simp [Nat.eq_of_beq_eq_true h]
    · rfl
  · rfl

theorem scale_value (x : Term) (c : Nat) : (scale x c).value e s = x.value e s * (c : F) := by
  unfold scale
  split
  · rename_i h; simp [Nat.eq_of_beq_eq_true h]
  · rename_i h; simp [Nat.eq_of_beq_eq_true h]
  · split
    · simp only [value_num, cast_mod cast_modulus, Nat.cast_mul]
    · simp

theorem times_value (x y : Term) : (times x y).value e s = x.value e s * y.value e s := by
  unfold times
  split
  · rw [scale_value, value_num, mul_comm]
  · split
    · rw [scale_value, value_num]
    · rfl

theorem minusOf_value (x : Term) : (minusOf x).value e s = -x.value e s := by
  unfold minusOf
  split
  · simp only [value_num, cast_mod cast_modulus, cast_sub_mod]
  · rfl

end

/-! ### The symbolic table under a selector assignment -/

/-- Value of a key in a list of pairs. -/
def find (l : List (Nat × Nat)) (i : Nat) : Option Nat :=
  List.rec none (fun d _ r => match Nat.beq d.1 i with
    | true => some d.2
    | false => r) l

theorem find_mem {l : List (Nat × Nat)} {i c : Nat} (h : find l i = some c) : (i, c) ∈ l := by
  induction l with
  | nil => exact absurd h (by simp [find])
  | cons d l ih =>
    change (match Nat.beq d.1 i with
      | true => some d.2
      | false => find l i) = some c at h
    split at h
    · rename_i e
      rw [← Option.some.inj h, ← Nat.eq_of_beq_eq_true e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Widths of a row and the number of public values, from which the extractor numbers its
variables: the main columns, then those of the next row, the preprocessed columns of both
rows and the public values. -/
structure Layout where
  main : Nat
  prep : Nat
  publics : Nat

/-- First variable that the extractor adds. -/
def Layout.fresh (l : Layout) : Nat := 2 * l.main + 2 * l.prep + l.publics

/-- The values of the columns and of the public values by the number of their variable. No
chip reads the next row. -/
def Layout.place (l : Layout) (p m v : Nat → F) (i : Nat) : F :=
  if i < l.main then m i
  else if i < 2 * l.main then 0
  else if i < 2 * l.main + l.prep then p (i - 2 * l.main)
  else if i < 2 * l.main + 2 * l.prep then 0
  else v (i - (2 * l.main + 2 * l.prep))

/-- The variable of an input of the symbolic table, or its value under the assignment. -/
def Layout.source (l : Layout) (env : List (Nat × Nat)) (kind i : Nat) : Option Term :=
  match kind with
  | 1 => match Nat.blt i l.prep with
    | true => some (.var (Nat.add (Nat.mul 2 l.main) i))
    | false => none
  | 2 => match find env i with
    | some c => some (.num c)
    | none => match Nat.blt i l.main with
      | true => some (.var i)
      | false => none
  | 3 => match Nat.blt i l.publics with
    | true => some (.var (Nat.add (Nat.add (Nat.mul 2 l.main) (Nat.mul 2 l.prep)) i))
    | false => none
  | _ => none

/-- The values `s` of the variables agree with the row. -/
def Layout.Agrees (l : Layout) (env : List (Nat × Nat)) (p m v s : Nat → F) : Prop :=
  (∀ i < l.fresh, s i = l.place p m v i) ∧ ∀ d ∈ env, m d.1 = (d.2 : F)

theorem source_value {l : Layout} {env : List (Nat × Nat)} {p m v s : Nat → F}
    (agrees : l.Agrees env p m v s) (e : Nat → F) {kind i : Nat} {t : Term}
    (h : l.source env kind i = some t) :
    t.value e s = zkm_recursion_core.inputs 0 p m v kind i := by
  obtain ⟨rows, chosen⟩ := agrees
  unfold Layout.source at h
  split at h
  · split at h
    · rename_i hi
      have hi : i < l.prep := by simpa using hi
      rw [← Option.some.inj h, value_var]
      change s (2 * l.main + i) = p i
      rw [rows _ (by unfold Layout.fresh; omega), Layout.place, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · exact absurd h (by simp)
  · split at h
    · rename_i c hc
      rw [← Option.some.inj h, value_num]
      exact (chosen _ (find_mem hc)).symm
    · split at h
      · rename_i hi
        have hi : i < l.main := by simpa using hi
        rw [← Option.some.inj h, value_var, rows _ (by unfold Layout.fresh; omega), Layout.place,
          ite_eq_left hi]
        rfl
      · exact absurd h (by simp)
  · split at h
    · rename_i hi
      have hi : i < l.publics := by simpa using hi
      rw [← Option.some.inj h, value_var]
      change s (2 * l.main + 2 * l.prep + i) = v i
      rw [rows _ (by unfold Layout.fresh; omega), Layout.place, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- One step of the lowering of an entry. -/
def node (t : Table) (consts : Consts) (l : Layout) (env : List (Nat × Nat))
    (rest : Nat → Term) (i : Nat) : Term :=
  force (t.word i) fun w =>
    match code w with
    | 0 => .num (consts.get (t.field w 0))
    | 1 => match l.source env (t.field w 1) (t.field w 0) with
      | some x => x
      | none => .entry i
    | 2 => match Nat.blt (t.field w 0) i, Nat.blt (t.field w 1) i with
      | true, true => plus (rest (t.field w 0)) (rest (t.field w 1))
      | _, _ => .entry i
    | 3 => match Nat.blt (t.field w 0) i, Nat.blt (t.field w 1) i with
      | true, true => minus (rest (t.field w 0)) (rest (t.field w 1))
      | _, _ => .entry i
    | 4 => match Nat.blt (t.field w 0) i, Nat.blt (t.field w 1) i with
      | true, true => times (rest (t.field w 0)) (rest (t.field w 1))
      | _, _ => .entry i
    | 5 => match Nat.blt (t.field w 0) i with
      | true => minusOf (rest (t.field w 0))
      | false => .entry i
    | _ => .entry i

/-- The entries whose bit is set in `cuts` have a variable of their own. -/
def isCut (cuts i : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight cuts i) 2) 1

/-- The term of an entry, up to the depth of the first argument. -/
def convert (t : Table) (consts : Consts) (l : Layout) (env : List (Nat × Nat)) (cuts : Nat)
    (depth : Nat) : Nat → Term :=
  Nat.rec Term.entry (fun _ rest i => match isCut cuts i with
    | true => .entry i
    | false => node t consts l env rest i) depth

section
variable {t : Table} {consts : Consts} {l : Layout} {env : List (Nat × Nat)} {p m v s : Nat → F}

/-- The values of the entries of the symbolic table on the row. -/
def entries (t : Table) (consts : Consts) (p m v : Nat → F) (i : Nat) : F :=
  t.value consts (zkm_recursion_core.inputs 0 p m v) i

theorem node_value (agrees : l.Agrees env p m v s) {rest : Nat → Term}
    (h : ∀ i, (rest i).value (entries t consts p m v) s = entries t consts p m v i) (i : Nat) :
    (node t consts l env rest i).value (entries t consts p m v) s = entries t consts p m v i := by
  have base : (Term.entry i).value (entries t consts p m v) s = entries t consts p m v i := rfl
  have lt {a b : Nat} (e : Nat.blt a b = true) : a < b := by simpa using e
  unfold node
  rw [force_eq]
  split
  · rename_i hc
    conv_rhs => rw [entries, Table.value]
    simp only [hc, value_num]
  · rename_i hc
    split
    · rename_i x hx
      rw [source_value agrees _ hx]
      conv_rhs => rw [entries, Table.value]
      simp only [hc]
    · exact base
  · rename_i hc
    split
    · rename_i h1 h2
      rw [plus_value, h, h]
      conv_rhs => rw [entries, Table.value]
      simp only [hc, lt h1, lt h2, ↓reduceDIte, entries]
    · exact base
  · rename_i hc
    split
    · rename_i h1 h2
      rw [minus_value, h, h]
      conv_rhs => rw [entries, Table.value]
      simp only [hc, lt h1, lt h2, ↓reduceDIte, entries]
    · exact base
  · rename_i hc
    split
    · rename_i h1 h2
      rw [times_value, h, h]
      conv_rhs => rw [entries, Table.value]
      simp only [hc, lt h1, lt h2, ↓reduceDIte, entries]
    · exact base
  · rename_i hc
    split
    · rename_i h1
      rw [minusOf_value, h]
      conv_rhs => rw [entries, Table.value]
      simp only [hc, lt h1, ↓reduceDIte, entries]
    · exact base
  · exact base

theorem convert_value (agrees : l.Agrees env p m v s) (cuts depth i : Nat) :
    (convert t consts l env cuts depth i).value (entries t consts p m v) s =
      entries t consts p m v i := by
  induction depth generalizing i with
  | zero => rfl
  | succ n ih =>
    change (match isCut cuts i with
      | true => Term.entry i
      | false => node t consts l env (convert t consts l env cuts n) i).value _ _ = _
    split
    · rfl
    · exact node_value agrees ih i

end

/-! ### Comparison -/

/-- The constant `c` in one of the spellings of the extractor. -/
def spelled (c : Nat) (t : Term) : Bool :=
  match t with
  | .num n => Nat.beq (c % modulus) (n % modulus)
  | .inv n => Nat.beq (c * n % modulus) 1
  | .neg (.num n) => Nat.beq ((c + n) % modulus) 0
  | .neg (.inv n) => Nat.beq ((c * n + 1) % modulus) 0
  | _ => false

/-- The first term is an output of `convert`, the second one comes from the relation. A
variable matches an entry that `known` relates to it. -/
def same (known : List (Nat × Nat)) (x : Term) : Term → Bool :=
  Term.rec (fun c t => spelled c t) (fun _ _ => false)
    (fun i t => match t with
      | .var j => Nat.beq i j
      | _ => false)
    (fun i t => match t with
      | .var j => match find known j with
        | some k => Nat.beq k i
        | none => false
      | _ => false)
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

theorem inv_of_mul {c n : Nat} (h : (c : F) * n = 1) [Fact (Nat.Prime modulus)] :
    (c : F) = (n : F)⁻¹ := eq_inv_of_mul_eq_one_left h

variable [Fact (Nat.Prime modulus)]

theorem spelled_value {c : Nat} {t : Term} (h : spelled c t = true) (e e' s : Nat → F) :
    (Term.num c).value e s = t.value e' s := by
  unfold spelled at h
  split at h
  · simpa using cast_eq_of_mod h
  · have := cast_eq_of_mod (b := 1) (h : Nat.beq _ (1 % modulus) = true)
    push_cast at this
    simpa using inv_of_mul this
  · have := cast_eq_of_mod (b := 0) (h : Nat.beq _ (0 % modulus) = true)
    push_cast at this
    simpa using eq_neg_of_add_eq_zero_left this
  · have := cast_eq_of_mod (b := 0) (h : Nat.beq _ (0 % modulus) = true)
    push_cast at this
    rw [value_num, value_neg, value_inv, ← neg_eq_iff_eq_neg]
    rename_i n
    have : ((modulus - c % modulus : Nat) : F) * n = 1 := by
      rw [cast_sub_mod]; linear_combination -this
    rw [← inv_of_mul this, cast_sub_mod]
  · exact absurd h (by simp)

/-- Terms that compare equal have the same value, when every known entry has the value of its
variable. -/
theorem same_value {known : List (Nat × Nat)} {e s : Nat → F} (e' : Nat → F)
    (hk : ∀ d ∈ known, s d.1 = e d.2) {x y : Term} (h : same known x y = true) :
    x.value e s = y.value e' s := by
  induction x generalizing y with
  | num c => exact spelled_value h e e' s
  | inv n => exact absurd h (by simp [same])
  | var i =>
    cases y with
    | var j => exact congrArg s (Nat.eq_of_beq_eq_true h)
    | _ => exact absurd h (by simp [same])
  | entry i =>
    cases y with
    | var j =>
      change (match find known j with
        | some k => Nat.beq k i
        | none => false) = true at h
      split at h
      · rename_i k hf
        have := hk _ (find_mem hf)
        rw [value_entry, value_var, this, Nat.eq_of_beq_eq_true h]
      · exact absurd h (by simp)
    | _ => exact absurd h (by simp [same])
  | add a b iha ihb =>
    cases y with
    | add c d =>
      have h : (same known a c && same known b d) = true := h
      rw [Bool.and_eq_true] at h
      rw [value_add, value_add, iha h.1, ihb h.2]
    | _ => exact absurd h (by simp [same])
  | sub a b iha ihb =>
    cases y with
    | sub c d =>
      have h : (same known a c && same known b d) = true := h
      rw [Bool.and_eq_true] at h
      rw [value_sub, value_sub, iha h.1, ihb h.2]
    | _ => exact absurd h (by simp [same])
  | mul a b iha ihb =>
    cases y with
    | mul c d =>
      have h : (same known a c && same known b d) = true := h
      rw [Bool.and_eq_true] at h
      rw [value_mul, value_mul, iha h.1, ihb h.2]
    | _ => exact absurd h (by simp [same])
  | neg a iha =>
    cases y with
    | neg c => rw [value_neg, value_neg, iha (show same known a c = true from h)]
    | _ => exact absurd h (by simp [same])

end Ziren.Agreement
