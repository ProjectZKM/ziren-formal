module

public import Lib.StraightLine
public import Projects.Ziren.ZkmRecursionCore.Model.Folded

@[expose] public noncomputable section

/-!
The constraint folding of one chip, as tables.

The [extractor](../extractor/folders.rs) fills a `Folder` for each chip of the core machine
and of the wrap machine. Three parts carry the meaning:

- the first `size` entries of `native` are the terms of the chip's constraints in the
  machine's symbolic form, and the first field of each step is a constraint,
- `opened` holds the operations that the recursive folder emits for an opened row, with the
  result at `openedOut`,
- `padded` holds the operations it emits for the zero row, with the result at `paddedOut`.

The other parts are hints, and `Folder.check` tests each of them: the later entries of
`native` are the steps of the native fold, `zero` evaluates the constraints on the zero row,
and the last field of an emitted operation names the entry with the same value.
-/
namespace zkm_recursion_core
open Lib.StraightLine

variable {K : Type} [Field K]

structure Folder where
  prepWidth : Nat
  mainWidth : Nat
  consts : Consts
  native : Table
  size : Nat
  reps : Option Table
  count : Nat
  steps : Table
  alpha : Nat
  start : Nat
  opened : Table
  openedSize : Nat
  openedOut : Nat
  zero : Table
  zeroMap : Table
  zeroSteps : Table
  zeroAlpha : Nat
  zeroStart : Nat
  padded : Table
  paddedSize : Nat
  paddedOut : Nat

/-- Inputs of a table: the folding challenge, the preprocessed and main columns and the
public values, in the order of their kinds. -/
def inputs (α : K) (p m v : Nat → K) : Nat → Nat → K
  | 0, _ => α
  | 1, i => p i
  | 2, i => m i
  | 3, i => v i
  | _, _ => 0

namespace Folder

/-- Entry of constraint `k`. -/
def root (d : Folder) (k : Nat) : Nat := d.steps.field (d.steps.word k) 0

/-- The constraints of the chip, in the order of its `eval`. They do not read the challenge. -/
def constraints (d : Folder) (p m v : Nat → K) : List K :=
  (List.range d.count).map fun k => d.native.value d.consts (inputs 0 p m v) (d.root k)

/-- The value that the recursive verifier computes for the opened row. -/
def air (d : Folder) (α : K) (p m v : Nat → K) : K :=
  d.opened.value d.consts (inputs α p m v) d.openedOut

/-- The value that the recursive verifier computes for the zero row. -/
def padding (d : Folder) (α : K) (v : Nat → K) : K :=
  d.padded.value d.consts (inputs α (fun _ => 0) (fun _ => 0) v) d.paddedOut

/-- The native evaluation of the chip on an opened row. -/
def nativeAir (d : Folder) (α : K) (p m v : Nat → K) : K := fold α (d.constraints p m v)

/-- The native evaluation of the chip on the zero row. -/
def nativePadding (d : Folder) (α : K) (v : Nat → K) : K :=
  fold α (d.constraints (fun _ => 0) (fun _ => 0) v)

/-- The KoalaBear modulus. -/
def modulus : Nat := 2130706433

/-- Third field of an emitted operation. -/
def hint (t : Table) (i : Nat) : Nat := t.field (t.word i) 2

/-- Rule of a word. -/
def ruled (t : Table) (i : Nat) : Nat := choice (t.word i)

/-- The entry with the value of a term of the constraints. -/
def rep (d : Folder) (i : Nat) : Nat :=
  match d.reps with
  | .none => i
  | .some t => t.field (t.word i) 0

/-- The sum after `k` steps. -/
def last (steps : Table) (j start : Nat) : Nat → Nat
  | 0 => start
  | k + 1 => steps.field (steps.word k) (j + 1)

/-- Step `k` multiplies the accumulator by the challenge and adds the constraint. The code of
its word is the rule of the product. -/
def step (t : Table) (consts : Consts) (steps : Table) (j alpha start : Nat)
    (root : Nat → Nat) (k : Nat) : Bool :=
  force (steps.word k) fun w => force (steps.field w j) fun product =>
    rule t consts modulus (code w) 4 (last steps j start k) alpha product &&
      rule t consts modulus (choice w) 2 product (root k) (steps.field w (j + 1))

/-- A fold in the table `t` starts at zero and ends at the entry `out`. -/
def closes (t : Table) (consts : Consts) (steps : Table) (j alpha start count out : Nat) : Bool :=
  exactInput t 0 0 alpha && isConst t consts 0 start && Nat.beq out (last steps j start count)

/-- Kinds of the columns, which vanish on the zero row. -/
def columns (k : Nat) : Bool := Nat.beq k 1 || Nat.beq k 2

def keep (_ : Nat) : Bool := false

/-- Number of entries with a representative to check. -/
def repSize (d : Folder) : Nat :=
  match d.reps with
  | .none => 0
  | .some _ => d.size

/-- Rule by which a term of the constraints equals its representative. -/
def repRule (d : Folder) (i : Nat) : Nat :=
  match d.reps with
  | .none => 0
  | .some t => ruled t i

/-- The entry with the value of a term of the constraints on the zero row. -/
def zeroed (d : Folder) (i : Nat) : Nat := d.zeroMap.field (d.zeroMap.word i) 0

/-- Every hint holds. Each part is a closed Boolean computation. -/
structure Checked (d : Folder) : Prop where
  free : below d.size (avoids d.native 0) = true
  bound : below d.count (fun k => Nat.blt (d.root k) d.size) = true
  reps : below d.repSize (agree d.native d.native d.consts modulus keep d.rep d.repRule) = true
  steps : below d.count (step d.native d.consts d.steps 1 d.alpha d.start
    fun k => d.rep (d.root k)) = true
  closed : closes d.native d.consts d.steps 1 d.alpha d.start d.count
    (hint d.opened d.openedOut) = true
  openedOut : Nat.blt d.openedOut d.openedSize = true
  opened : below d.openedSize
    (agree d.opened d.native d.consts modulus keep (hint d.opened) (ruled d.opened)) = true
  zero : below d.size
    (agree d.native d.zero d.consts modulus columns d.zeroed (ruled d.zeroMap)) = true
  zeroSteps : below d.count (step d.zero d.consts d.zeroSteps 0 d.zeroAlpha d.zeroStart
    fun k => d.zeroed (d.root k)) = true
  zeroClosed : closes d.zero d.consts d.zeroSteps 0 d.zeroAlpha d.zeroStart d.count
    (hint d.padded d.paddedOut) = true
  paddedOut : Nat.blt d.paddedOut d.paddedSize = true
  padded : below d.paddedSize
    (agree d.padded d.zero d.consts modulus keep (hint d.padded) (ruled d.padded)) = true

/-- Evaluate every part in the kernel. -/
macro "folder_checked" : tactic => `(tactic| exact
  { free := by kernel_below
    bound := by kernel_below
    reps := by kernel_below
    steps := by kernel_below
    closed := by decide +kernel
    openedOut := by decide +kernel
    opened := by kernel_below
    zero := by kernel_below
    zeroSteps := by kernel_below
    zeroClosed := by decide +kernel
    paddedOut := by decide +kernel
    padded := by kernel_below })

end Folder
end zkm_recursion_core
