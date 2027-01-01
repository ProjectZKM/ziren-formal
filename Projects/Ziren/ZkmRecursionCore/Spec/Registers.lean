module

public import Projects.Ziren.ZkmRecursionCore.Model.Compiler

@[expose] public section

/-! Meaning of the builder operations on register values. A register holds a
block. A base field value occupies its first coordinate. -/
namespace zkm_recursion_core.compiler
open Spec.Ziren.Machine

variable {A : Type}

/-- The rows of a prefix-sum check. Each bit is Boolean, multiplies the extension
accumulator by its factor of the equality polynomial and shifts into the field accumulator. -/
def Chain (ρ : A → Block Base) : A → A → List (Bit A) → Prop
  | _, _, [] => True
  | acc, felt, b :: rest =>
    ρ b.x = single (ρ b.x 0) ∧ ρ felt = single (ρ felt 0) ∧ (ρ b.x 0 = 0 ∨ ρ b.x 0 = 1) ∧
    element (ρ b.acc) = element (ρ acc) *
      (if ρ b.x 0 = 0 then 1 - element (ρ b.y) else element (ρ b.y)) ∧
    ρ b.felt = single (ρ b.x 0 + 2 * ρ felt 0) ∧ Chain ρ b.acc b.felt rest

/-- The operation holds for the values `ρ` of its operands. A plain quotient is
constrained only if its destination is `live`, and then by its product, which
leaves the quotient of zero by zero free. An assertion in the base field also
shows that its operands are base field values. A hint constrains nothing.
The bit of `Select` is zero or one. The digest of the public values is `pv`. -/
def Dsl.holds (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base)
    (ρ : A → Block Base) (live : A → Prop) : Dsl A → Prop
  | .imm d k => ρ d = ρ k
  | .base o d l r => ρ l = single (ρ l 0) ∧ ρ r = single (ρ r 0) ∧ ρ d = single (ρ d 0) ∧
    ((o = .div → live d) → o.holds (ρ l 0) (ρ r 0) (ρ d 0))
  | .ext o d l r => (o = .div → live d) → o.holds (element (ρ l)) (element (ρ r)) (element (ρ d))
  | .select b d1 d2 l r =>
    ρ b = single (ρ b 0) ∧ ρ l = single (ρ l 0) ∧ ρ r = single (ρ r 0) ∧
    ρ d1 = single (ρ b 0 * ρ r 0 + (1 - ρ b 0) * ρ l 0) ∧
    ρ d2 = single (ρ b 0 * ρ l 0 + (1 - ρ b 0) * ρ r 0) ∧ (ρ b 0 = 0 ∨ ρ b 0 = 1)
  | .assertEq e l r z => ρ z = single 0 → ρ l = ρ r ∧ (e = false → ρ l = single (ρ l 0))
  | .assertZero _ l z => ρ z = single 0 → ρ l = single 0
  | .assertNe e l r o => ρ o = single 1 →
    ρ l ≠ ρ r ∧ (e = false → ρ l = single (ρ l 0) ∧ ρ r = single (ρ r 0))
  | .permute dst src => (∀ i, ρ (src i) = single (ρ (src i) 0)) ∧
    ∀ i, ρ (dst i) = single (perm (fun j => ρ (src j) 0) i)
  | .hint _ _ => True
  | .limbs out x => ∀ i, ρ (out i) = single (ρ x i)
  | .prefixSum z u rows => Chain ρ u z rows
  | .commit digest _ => ∀ i, ρ (digest i) = single (pv i)

/-- Value of an operand: the register, or the constant itself. -/
def Arg.val (ρ : Nat → Block Base) : Arg → Block Base
  | .reg i => ρ i
  | .const c => fun i => (c.block i : Base)

/-- The operation holds for the register values `ρ`. -/
def Ir.holds (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base)
    (ρ : Nat → Block Base) (live : Arg → Prop) (ir : Ir) : Prop :=
  ir.norm.holds perm pv (Arg.val ρ) live

/-- Blocks at the addresses of the registers. -/
def Output.values (out : Output) (mem : Base → Block Base) (i : Nat) : Block Base :=
  mem (out.state.res (.reg i))

/-- The compiled read count of the operand's address is not zero in the field. -/
def Output.live (out : Output) (x : Arg) : Prop :=
  (out.state.log.count (out.state.res x) : Base) ≠ 0

end zkm_recursion_core.compiler
