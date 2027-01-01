module

public import Composition.Ziren.Normalize.Assertions
public import Composition.Ziren.Normalize.Root
public import Composition.Ziren.Normalize.Chain

/-!
# The assertions of the Normalize program

`assertions` is generated from the instruction stream of the pinned program. `Accepted`
states the same conditions in terms of the public values, and the two are equivalent.
The premises of `chained_tree` and `chained_root` that concern one shard follow from
`Accepted`. What remains of the entry condition is the hash of the program key.
-/

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine BuilderIR

variable {A S W U : Type}

/-- The conditions the Normalize program puts on the public values of its shard, and
on the heads of the global chain. Slots 175 and 176 are `start_next_pc` and
`next_next_pc`. The list is complete: `assertions_iff` holds in both directions. -/
structure Accepted (x : Input) (w : Witness) : Prop where
  flag : Bit w.first
  numbered : w.first = 1 ↔ x.core 43 = 1
  opening : x.core 43 = 1 → x.core 40 = w.entry ∧
    ∀ i : Fin 32, x.core ⟨45 + i.val, by omega⟩ = 0 ∧ x.core ⟨109 + i.val, by omega⟩ = 0
  lanes : w.crossShard = true → x.core 43 = 1 →
    ∀ i j : Fin 8, w.heads ⟨8 * i.val + j.val, by omega⟩ = w.origin j
  idle : x.cpu = false →
    x.core 43 ≠ 1 ∧ x.core 40 = x.core 41 ∧ x.core 175 = x.core 176
  active : x.cpu = true →
    x.core 40 ≠ 0 ∧ x.core 175 = x.core 40 + 4 ∧ x.core 176 = x.core 41 + 4
  succeeds : x.core 42 = 0
  keepsInit : w.init = false →
    ∀ i : Fin 32, x.core ⟨45 + i.val, by omega⟩ = x.core ⟨77 + i.val, by omega⟩
  keepsFinalize : w.finalize = false →
    ∀ i : Fin 32, x.core ⟨109 + i.val, by omega⟩ = x.core ⟨141 + i.val, by omega⟩
  range : bits 16 (x.core 43)

private theorem gated (a b c : F) (h : Bit a) : a * (b - c) = 0 ↔ (a = 1 → b = c) := by
  rcases h with rfl | rfl <;> simp [sub_eq_zero]

private theorem gated_zero (a b : F) (h : Bit a) : a * b = 0 ↔ (a = 1 → b = 0) := by
  rcases h with rfl | rfl <;> simp

private theorem numbered_iff (a s : F) :
    a * (a - 1) = 0 ∧ a * (s - 1) = 0 ∧ (1 - a) * s ≠ 1 ↔ Bit a ∧ (a = 1 ↔ s = 1) := by
  constructor
  · rintro ⟨bit, one, other⟩
    have bit : Bit a := by simpa [Bit, sub_eq_zero] using bit
    refine ⟨bit, ?_⟩
    rcases bit with rfl | rfl
    · simpa using other
    · simpa [sub_eq_zero] using one
  · rintro ⟨rfl | rfl, h⟩
    · simpa using h
    · simpa [sub_eq_zero] using h

/-- The extracted assertions of the Normalize program hold exactly when the public
values satisfy `Accepted`. -/
theorem assertions_iff (x : Input) (w : Witness) : assertions x w ↔ Accepted x w := by
  unfold assertions
  simp only [BuilderIR.check, Gate.map, Gate.holds, compareMap, Expr.eval, id_eq, Nat.cast_one,
    Nat.cast_zero, Nat.cast_ofNat, sub_self, mul_zero, implies_true, true_and]
  constructor
  · rintro ⟨a, b, c, pc, lanes, init, fin, shard, start, next, after, still, same, zero,
      keepInit, keepFin, range, _⟩
    obtain ⟨bit, num⟩ := (numbered_iff _ _).mp ⟨a, b, c⟩
    refine ⟨bit, num, fun one => ⟨?_, fun i => ⟨?_, ?_⟩⟩, fun h one i j => ?_,
      fun h => ⟨shard h, still h, same h⟩, fun h => ⟨start h, next h, after h⟩, zero,
      keepInit, keepFin, range⟩
    · exact (gated _ _ _ bit).mp pc (num.mpr one)
    · exact (gated_zero _ _ bit).mp (init i) (num.mpr one)
    · exact (gated_zero _ _ bit).mp (fin i) (num.mpr one)
    · exact (gated _ _ _ bit).mp (lanes h i j) (num.mpr one)
  · intro h
    obtain ⟨a, b, c⟩ := (numbered_iff _ _).mpr ⟨h.flag, h.numbered⟩
    refine ⟨a, b, c, (gated _ _ _ h.flag).mpr fun e => (h.opening (h.numbered.mp e)).1,
      fun g i j => (gated _ _ _ h.flag).mpr fun e => h.lanes g (h.numbered.mp e) i j,
      fun i => (gated_zero _ _ h.flag).mpr fun e => ((h.opening (h.numbered.mp e)).2 i).1,
      fun i => (gated_zero _ _ h.flag).mpr fun e => ((h.opening (h.numbered.mp e)).2 i).2,
      fun g => (h.idle g).1, fun g => (h.active g).1, fun g => (h.active g).2.1,
      fun g => (h.active g).2.2, fun g => (h.idle g).2.1, fun g => (h.idle g).2.2, h.succeeds,
      h.keepsInit, h.keepsFinalize, h.range, h.succeeds⟩

/-- The assertions have a solution: the first shard of a program with entry PC 4096. -/
example : ∃ x w, assertions x w ∧ x.core 43 = 1 := by
  let core : Fin 200 → F := fun i =>
    if i = 43 then 1 else if i = 40 ∨ i = 41 then 4096 else if i = 175 ∨ i = 176 then 4100 else 0
  refine ⟨⟨core, true, 0, 0, 0, 0, 0, 0⟩, ⟨true, true, true, 1, 4096, 0, 0⟩,
    (assertions_iff _ _).mpr ?_, rfl⟩
  constructor
  · exact Or.inr rfl
  · simp [core]
  · refine fun _ => ⟨rfl, fun i => ?_⟩
    have := i.isLt
    constructor <;> simp only [core, Fin.ext_iff] <;> split_ifs <;> first | rfl | (simp at *; omega)
  · simp
  · simp
  · exact fun _ => ⟨by decide, by decide, by decide⟩
  · rfl
  · simp
  · simp
  · exact ⟨1, by decide, by simp [core]⟩

end Composition.Ziren.Normalize
