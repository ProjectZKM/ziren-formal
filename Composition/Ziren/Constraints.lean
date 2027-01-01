module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Tape
public import Projects.Ziren.ZkmRecursionCore.Proofs.Folded
public import Projects.Ziren.ZkmRecursionCore.Proofs.Folder

@[expose] public section

/-!
The constraint evaluations of the zerocheck, for children proved by the recursion machine.

The shard equations take the evaluation of each chip on its opened row and on the zero row as
inputs. `Folded` states that these inputs are the values the recursive verifier computes with
the folding challenge of the child's transcript, and `native_zerocheck` replaces them by the
native verifier's folding of the machine constraints.
-/
namespace Composition.Ziren.Constraints
open Spec.Ziren Spec.Ziren.Shard Spec.Ziren.Jagged Spec.Ziren.Machine zkm_recursion_core
open Proofs.Ziren.ZkmRecursionCore.Folded
open List (Forall₂)

variable {E : Type} [Field E] (cast : KoalaBear.Field →+* E)

/-- Cells of an opened row. The shape check fixes their number. -/
def cells (xs : List E) : Nat → E := fun i => xs.getD i 0

/-- The public values of a child as the folder reads them. -/
def publics (c : OrdinaryChild E) : Nat → E :=
  fun i => if h : i < 248 then cast (c.row ⟨i, h⟩) else 0

/-- A chip whose widths and evaluations are those of the recursive verifier for `name`. -/
def Computed (α : E) (v : Nat → E) (name : ChipName) (c : Zero.Chip E) : Prop :=
  (c.prepWidth, c.mainWidth) = folded.widths name ∧
  c.air = folded.air name α (cells c.prep) (cells c.main) v ∧
  c.padding = folded.padding name α v

/-- The chip with the widths and evaluations of the native verifier for `name`. -/
def native (α : E) (v : Nat → E) (name : ChipName) (c : Zero.Chip E) : Zero.Chip E :=
  { c with
    prepWidth := (folded.widths name).1
    mainWidth := (folded.widths name).2
    air := nativeAir name α (cells c.prep) (cells c.main) v
    padding := nativePadding name α v }

include cast in
theorem native_eq {α : E} {v : Nat → E} {name : ChipName} {c : Zero.Chip E}
    (h : Computed α v name c) : native α v name c = c := by
  obtain ⟨hw, ha, hp⟩ := h
  rw [air_eq] at ha
  rw [padding_eq cast] at hp
  obtain ⟨mw, pw, main, prep, fm, fp, deg, air, pad⟩ := c
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  simp only at h1 h2 ha hp
  subst h1 h2 ha hp
  rfl

/-- The chips of a child are those of `names`, in order, with the computed evaluations. The
folding challenge is the one of the child's transcript. -/
def Folded (names : OrdinaryChild E → List ChipName) (x : OrdinaryChild E → Tape.Extra E) :
    OrdinaryChild E → Prop :=
  fun c => Forall₂ (Computed (x c).folding (publics cast c)) (names c)
    (c.proof.chips.map Opened.chip)

/-- The chips of a child with the native evaluations. -/
def nativeChips (names : List ChipName) (x : Tape.Extra E) (c : OrdinaryChild E) :
    List (Zero.Chip E) :=
  List.zipWith (native x.folding (publics cast c)) names (c.proof.chips.map Opened.chip)

include cast in
theorem zipWith_native {α : E} {v : Nat → E} {names : List ChipName} {cs : List (Zero.Chip E)}
    (h : Forall₂ (Computed α v) names cs) : List.zipWith (native α v) names cs = cs := by
  induction h with
  | nil => rfl
  | cons head _ ih => rw [List.zipWith_cons_cons, native_eq cast head, ih]

theorem folded_chips {names : OrdinaryChild E → List ChipName}
    {x : OrdinaryChild E → Tape.Extra E} {c : OrdinaryChild E} (h : Folded cast names x c) :
    nativeChips cast (names c) (x c) c = c.proof.chips.map Opened.chip :=
  zipWith_native cast h

/-- An accepted child whose evaluations are the computed ones satisfies the zerocheck equations
on the native folding of the machine constraints. -/
theorem native_zerocheck (ω : E) (rest : Interfaces KoalaBear.Field E (Opening E))
    (names : OrdinaryChild E → List ChipName) (x : OrdinaryChild E → Tape.Extra E)
    (c : OrdinaryChild E) (words : List KoalaBear.Field) (folded : rest.constraints c → Folded cast names x c)
    (h : Accepted ω rest c words) :
    Zero.Ordinary ω c.proof.height (Zero.capacity (nativeChips cast (names c) (x c) c))
      c.proof.row (nativeChips cast (names c) (x c) c) c.proof.zero := by
  rw [folded_chips cast (folded h.2.1)]
  exact h.2.2.2.1

/-! The same replacement for chips given by their tables, which the core machine needs. -/

/-- A chip whose widths and evaluations are those of the recursive verifier for the tables `d`. -/
def Emitted (α : E) (v : Nat → E) (d : Folder) (c : Zero.Chip E) : Prop :=
  (c.prepWidth, c.mainWidth) = (d.prepWidth, d.mainWidth) ∧
  c.air = d.air α (cells c.prep) (cells c.main) v ∧ c.padding = d.padding α v

/-- The chip with the widths and evaluations of the native verifier for the tables `d`. -/
noncomputable def nativeOf (α : E) (v : Nat → E) (d : Folder) (c : Zero.Chip E) : Zero.Chip E :=
  { c with
    prepWidth := d.prepWidth
    mainWidth := d.mainWidth
    air := d.nativeAir α (cells c.prep) (cells c.main) v
    padding := d.nativePadding α v }

include cast in
theorem nativeOf_eq {α : E} {v : Nat → E} {d : Folder} {c : Zero.Chip E} (hd : d.Checked)
    (h : Emitted α v d c) : nativeOf α v d c = c := by
  obtain ⟨hw, ha, hp⟩ := h
  rw [(Proofs.Ziren.ZkmRecursionCore.Folder.sound hd cast α _ (cells c.main) v).1] at ha
  rw [(Proofs.Ziren.ZkmRecursionCore.Folder.sound hd cast α (cells c.prep) (cells c.main) v).2] at hp
  obtain ⟨mw, pw, main, prep, fm, fp, deg, air, pad⟩ := c
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  simp only at h1 h2 ha hp
  subst h1 h2 ha hp
  rfl

include cast in
/-- A row of chips whose evaluations are those the recursive verifier emits satisfies the
zerocheck equations on the native folding of the constraints in the checked tables. -/
theorem emitted_zerocheck (ω : E) (height : Nat) (row : List E) (α : E) (v : Nat → E)
    (ds : List Folder) (cs : List (Zero.Chip E)) (proof : Zero.Proof E)
    (checked : ∀ d ∈ ds, d.Checked) (emitted : Forall₂ (Emitted α v) ds cs)
    (h : Zero.Ordinary ω height (Zero.capacity cs) row cs proof) :
    Zero.Ordinary ω height (Zero.capacity (List.zipWith (nativeOf α v) ds cs)) row
      (List.zipWith (nativeOf α v) ds cs) proof := by
  have e : List.zipWith (nativeOf α v) ds cs = cs := by
    clear h
    induction emitted with
    | nil => rfl
    | cons head _ ih =>
      rw [List.forall_mem_cons] at checked
      rw [List.zipWith_cons_cons, nativeOf_eq cast checked.1 head, ih checked.2]
  rw [e]
  exact h

end Composition.Ziren.Constraints
