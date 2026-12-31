module

public import Composition.Ziren.Normalize.Projected

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine

/-- The commit projection covers all public lanes preceding the digest.
The digest itself is checked separately in the caller and program proofs. -/
def Projects (x : Input) (p : Row F) : Prop := summary p = projected x

theorem endpoints {x : Input} {p : Row F} (h : Projects x p) :
    first (summary p) = entry x ∧ last (summary p) = exit x := by
  rw [show summary p = projected x from h]
  simp [first, last, entry, exit, projected, BuilderIR.Expr.eval]

theorem execution {x : Input} {p : Row F} (h : Projects x p) :
    (summary p).startExec = x.core 44 ∧
    (summary p).nextExec = x.core 44 + (if x.cpu then 1 else 0) ∧
    (summary p).execution = (if x.cpu then 1 else 0) ∧
    (summary p).complete = x.flag ∧ (summary p).exitCode = x.core 42 := by
  rw [show summary p = projected x from h]
  cases hc : x.cpu <;> simp [projected, hc, BuilderIR.Expr.eval]

/-- Compose adjacency implies continuity of the underlying Core fragments.
The successor equation is in KoalaBear. -/
theorem adjacent {x y : Input} {p q : Row F} {k d s : Digest F}
    (left : Projects x p) (right : Projects y q)
    (ok : Adjacent k d s (summary p) (summary q)) :
    exit x = entry y ∧ x.core 41 = y.core 40 ∧ x.core 43 + 1 = y.core 43 ∧
      x.key = y.key ∧ x.right = y.left := by
  have eq := connected ok
  rw [(endpoints left).2, (endpoints right).1] at eq
  exact ⟨eq, congrArg Point.pc eq, congrArg Point.shard eq,
          congrArg Point.programKey eq, congrArg Point.chain eq⟩

/-- In an accepted two-child fold the first range check makes the
shard successor exact on natural representatives. -/
theorem composed_pair {x y : Input} {p q : Row F} {k : Digest F} {H : HashWords F}
    {flag : F} {out : Summary F} (left : Projects x p) (right : Projects y q)
    (ok : Compose summary H k flag out [p, q]) :
    exit x = entry y ∧ x.core 41 = y.core 40 ∧
      (x.core 43).val + 1 = (y.core 43).val := by
  have link := connected (a := beginSegment k flag (summary p)) ok.2.1
  change last (summary p) = first (summary q) at link
  rw [(endpoints left).2, (endpoints right).1] at link
  refine ⟨link, congrArg Point.pc link, ?_⟩
  have shard : x.core 43 + 1 = y.core 43 := congrArg Point.shard link
  have small := ok.1.2.2.1
  rw [show summary p = projected x from left] at small
  change bits 16 (x.core 43) at small
  obtain ⟨v, hv, eq⟩ := small
  rw [← shard, eq]
  have h : v + 1 < KoalaBear.fieldSize := by change _ < 2130706433; omega
  have h' : v < KoalaBear.fieldSize := by omega
  rw [ZMod.val_natCast_of_lt h']
  simpa using (ZMod.val_natCast_of_lt h).symm

variable {A : Type}

/-- A fragment may carry further evidence. Its validity is a parameter. -/
def frontend (valid : A → Prop) (observe : A → Input) : Frontend A where
  core := valid
  normalizes a p := Projects (observe a) p
  step a l r := valid a ∧ l = entry (observe a) ∧ r = exit (observe a)

theorem refines (valid : A → Prop) (observe : A → Input) :
    (frontend valid observe).Refines := by
  intro a p h norm
  exact ⟨h, endpoints norm⟩

end Composition.Ziren.Normalize
