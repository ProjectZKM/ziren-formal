module

public import Composition.Ziren.Constraints
public import Projects.Ziren.ZkmRecursionCore.Proofs.Fraction

@[expose] public section

/-!
The lookup fractions at the leaves of the GKR circuit, for children proved by the recursion
machine.

The shard equations take the fraction of each lookup on the opened row and on the zero row as
inputs. `Evaluated` states that these inputs are the values the recursive verifier computes
with the lookup challenge and the seeds of the child's transcript, and `native_logup` replaces
them by the native fractions of the lookups of the chips.
-/
namespace Composition.Ziren.Lookups
open Spec.Ziren Spec.Ziren.Shard Spec.Ziren.Jagged Spec.Ziren.Machine zkm_recursion_core
open zkm_recursion_core.fraction Composition.Ziren.Constraints
open Proofs.Ziren.ZkmRecursionCore.Fraction
open zkm_recursion_core.lookups (chipLookups)
open List (Forall₂)

variable {E : Type} [Field E]

/-- A leaf from an evaluation of fractions, on the columns `f` of the opened row and on the
zero row. -/
def leaf (eval : fraction.Lookup E → E × E) (f : Col → E) (x : fraction.Lookup Col) :
    Logup.Lookup E where
  send := x.send
  isGlobal := false
  degree := []
  num := (eval (x.map f)).1
  den := (eval (x.map f)).2
  padNum := (eval (x.map fun _ => 0)).1
  padDen := (eval (x.map fun _ => 0)).2

/-- Columns of the openings that the LogUp reduction claims. -/
def opened (o : Opened E) : Col → E := Col.read (cells o.chip.fullPrep) (cells o.chip.fullMain)

/-- The sent or the received lookups of a recursion chip at the leaves. -/
def leaves (eval : fraction.Lookup E → E × E) (send : Bool) (name : ChipName) (o : Opened E) :
    List (Logup.Lookup E) :=
  ((chipLookups name).filter fun x => x.send == send).map (leaf eval (opened o))

/-- The chip with the given evaluation of its lookups. -/
def withLeaves (eval : fraction.Lookup E → E × E) (name : ChipName) (o : Opened E) : Opened E :=
  { o with sends := leaves eval true name o, receives := leaves eval false name o }

/-- The lookups of a child are those of `names`, in order, with the fractions that the
recursive verifier computes from the lookup challenge and the seeds of the transcript. -/
def Evaluated (names : OrdinaryChild E → List ChipName) (x : OrdinaryChild E → Tape.Extra E) :
    OrdinaryChild E → Prop :=
  fun c => (x c).betas.length = seedDim ∧
    Forall₂ (fun name o => o = withLeaves (Lookup.recursive (x c).alpha (x c).betas) name o)
      (names c) c.proof.chips

/-- The chips of a child with the native fractions. -/
def nativeLeaves (names : List ChipName) (x : Tape.Extra E) (c : OrdinaryChild E) :
    List (Opened E) :=
  List.zipWith (withLeaves (Lookup.native x.alpha x.betas)) names c.proof.chips

theorem withLeaves_eq (name : ChipName) (o : Opened E) (α : E) (seeds : List E)
    (hd : seeds.length = seedDim) :
    withLeaves (Lookup.recursive α seeds) name o = withLeaves (Lookup.native α seeds) name o := by
  have side : ∀ send, leaves (Lookup.recursive α seeds) send name o =
      leaves (Lookup.native α seeds) send name o := fun send => by
    refine List.map_congr_left fun x hx => ?_
    have hx := List.mem_of_mem_filter hx
    rw [leaf, leaf, chip_recursive _ name α seeds hd x hx, chip_recursive _ name α seeds hd x hx]
  rw [withLeaves, withLeaves, side, side]

theorem native_leaves {names : OrdinaryChild E → List ChipName}
    {x : OrdinaryChild E → Tape.Extra E} {c : OrdinaryChild E} (h : Evaluated names x c) :
    nativeLeaves (names c) (x c) c = c.proof.chips := by
  obtain ⟨hd, h⟩ := h
  rw [nativeLeaves]
  generalize names c = ns at h ⊢
  generalize c.proof.chips = cs at h ⊢
  induction h with
  | nil => rfl
  | cons head _ ih =>
    rw [List.zipWith_cons_cons, ih, ← withLeaves_eq _ _ _ _ hd, ← head]

/-- An accepted child whose lookup fractions are the computed ones satisfies the LogUp equations
on the native fractions of the lookups of its chips. -/
theorem native_logup (ω : E) (rest : Interfaces KoalaBear.Field E (Opening E))
    (names : OrdinaryChild E → List ChipName) (x : OrdinaryChild E → Tape.Extra E)
    (c : OrdinaryChild E) (words : List KoalaBear.Field)
    (evaluated : rest.constraints c → Evaluated names x c) (h : Accepted ω rest c words) :
    Logup.Ordinary c.proof.interactionBits c.proof.height c.proof.output c.proof.globalSum
      c.proof.layers c.proof.row
      ((nativeLeaves (names c) (x c) c).flatMap Opened.lookups) := by
  rw [native_leaves (evaluated h.2.1)]
  exact h.2.2.1

end Composition.Ziren.Lookups
