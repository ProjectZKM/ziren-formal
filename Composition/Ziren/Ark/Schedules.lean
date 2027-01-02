module

public import Composition.Ziren.ACFY24
public import Composition.Ziren.Ark.Generated.Schedules

/-!
# The pinned core and shrink schedules meet the structural hypotheses

`Generated/Schedules.lean` records the schedules that the pinned Ziren computes at its default
stacking height with the default environment. This file computes their ArkLib shapes. It proves
by evaluation that the core and shrink shapes are chained, fit, sample out of domain at every
level and have domains of at most `2 ^ 24` points. For a loaded core or shrink schedule, the
hypotheses of `Formal.whir_arklib_rbr` therefore reduce to the list-size certificates of its
three words.
-/

@[expose] public section

open Spec.Ziren.Whir Composition.Ziren.ACFY24

namespace Composition.Ziren.Ark.Schedules

open Generated

/-- The ArkLib shape of a recorded schedule. -/
def shapeOf (cfg : Config) (height : Nat) : Shape :=
  configShape (zkm_recursion_circuit.whir.finalLog cfg height) cfg.finalQueries cfg.rounds
    cfg.startRate

/-- Every structural hypothesis of `whir_arklib_rbr` other than the certificates. -/
def Admissible (s : Shape) : Prop := s.Chained ∧ s.Fits ∧ s.Sampled ∧ s.Smooth 24

instance (s : Shape) : Decidable (Admissible s) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The core shape: words `(k, c, n)` of `(3, 18, 19)`, `(6, 12, 16)` and `(6, 6, 13)`, with 256,
    60 and 33 queries and two OOD points at each level. -/
theorem core_shape : shapeOf core coreHeight =
    .level ⟨3, 18, 19⟩ 2 256 (.level ⟨6, 12, 16⟩ 2 60 (.close ⟨6, 6, 13⟩ 33)) := by decide

/-- The shrink shape: words `(3, 18, 20)`, `(6, 12, 17)` and `(6, 6, 14)`, with 157, 47 and 29
    queries. -/
theorem shrink_shape : shapeOf shrink shrinkHeight =
    .level ⟨3, 18, 20⟩ 2 157 (.level ⟨6, 12, 17⟩ 2 47 (.close ⟨6, 6, 14⟩ 29)) := by decide

theorem core_admissible : Admissible (shapeOf core coreHeight) := by decide

theorem shrink_admissible : Admissible (shapeOf shrink shrinkHeight) := by decide

/-- A schedule with a zero-sample level is not admissible. -/
example : ¬ Admissible (.level ⟨3, 18, 19⟩ 0 256 (.close ⟨6, 12, 16⟩ 60)) := by decide

/-- A loaded schedule whose configuration is a recorded one has its recorded shape. -/
theorem loaded_shape {E : Type} {cfg : Config} {n : Nat} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) :
    shape tr tr.layers tr.firstRate = shapeOf cfg n :=
  (loaded_configShape h).1

end Composition.Ziren.Ark.Schedules
