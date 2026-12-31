module

public import Lib.FeltAssertion
public import Mathlib.Algebra.Field.Basic

@[expose] public section

/-! Scalar recursion builder semantics. Registers are read before each assignment.
The exporter checks that every read is initialized. A range instruction denotes
the entire checked decomposition gadget, parameterized by its bit predicate. -/
namespace BuilderIR

inductive Expr (A : Type) where
  | input (x : A)
  | imm (n : Nat)
  | add (x y : Expr A)
  | sub (x y : Expr A)
  | mul (x y : Expr A)

inductive Gate (A : Type) where
  | compare (c : FeltAssertion A)
  | range (n : Nat) (x : A)

inductive Instr where
  | set (i : Nat) (rhs : Expr Nat)
  | check (gate : Gate (Expr Nat))

variable {A B F : Type} [Field F]

def Expr.bind (σ : A → Expr B) : Expr A → Expr B
  | .input x => σ x
  | .imm n => .imm n
  | .add x y => .add (x.bind σ) (y.bind σ)
  | .sub x y => .sub (x.bind σ) (y.bind σ)
  | .mul x y => .mul (x.bind σ) (y.bind σ)

def Expr.eval (ρ : A → F) : Expr A → F
  | .input x => ρ x
  | .imm n => n
  | .add x y => x.eval ρ + y.eval ρ
  | .sub x y => x.eval ρ - y.eval ρ
  | .mul x y => x.eval ρ * y.eval ρ

def compareMap (f : A → B) : FeltAssertion A → FeltAssertion B
  | .eq x y => .eq (f x) (f y)
  | .ne x y => .ne (f x) (f y)

def Gate.map (f : A → B) : Gate A → Gate B
  | .compare c => .compare (compareMap f c)
  | .range n x => .range n (f x)

def Gate.holds (bits : Nat → F → Prop) : Gate F → Prop
  | .compare (.eq x y) => x = y
  | .compare (.ne x y) => x ≠ y
  | .range n x => bits n x

def check (bits : Nat → F → Prop) (g : Gate (Expr F)) : Prop :=
  (g.map (Expr.eval id)).holds bits

abbrev Store (A : Type) := Nat → A

def write (s : Store A) (i : Nat) (v : A) : Store A := fun j => if j = i then v else s j

/-- Concrete execution returns the register file and the ordered obligations. -/
def run (s : Store F) : List Instr → Store F × List (Gate F)
  | [] => (s, [])
  | .set i e :: ops => run (write s i (e.eval s)) ops
  | .check g :: ops =>
    let r := run s ops
    (r.1, g.map (Expr.eval s) :: r.2)

/-- Symbolic execution replaces each register read by its defining expression. -/
def lower (s : Store (Expr A)) : List Instr → Store (Expr A) × List (Gate (Expr A))
  | [] => (s, [])
  | .set i e :: ops => lower (write s i (e.bind s)) ops
  | .check g :: ops =>
    let r := lower s ops
    (r.1, g.map (Expr.bind s) :: r.2)

theorem eval_bind (ρ : A → F) (s : Store (Expr A)) (e : Expr Nat) :
    (e.bind s).eval ρ = e.eval (Expr.eval ρ ∘ s) := by
  induction e <;> simp_all [Expr.eval, Expr.bind]

theorem gate_bind (ρ : A → F) (s : Store (Expr A)) (g : Gate (Expr Nat)) :
    (g.map (Expr.bind s)).map (Expr.eval ρ) = g.map (Expr.eval (Expr.eval ρ ∘ s)) := by
  cases g with
  | compare c => cases c <;> simp [Gate.map, compareMap, eval_bind]
  | range => simp [Gate.map, eval_bind]

/-- Lowering preserves every output register and every check, in order. -/
theorem lower_correct (ρ : A → F) (s : Store (Expr A)) (ops : List Instr) :
    run (Expr.eval ρ ∘ s) ops =
      (Expr.eval ρ ∘ (lower s ops).1, (lower s ops).2.map (Gate.map (Expr.eval ρ))) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | set i e =>
      have h : write (Expr.eval ρ ∘ s) i (e.eval (Expr.eval ρ ∘ s)) =
          Expr.eval ρ ∘ write s i (e.bind s) := by
        funext j
        by_cases hj : j = i <;> simp [write, hj, eval_bind]
      rw [run, lower, h, ih]
    | check g =>
      simp only [run, lower, ih s, List.map_cons, gate_bind]

end BuilderIR
