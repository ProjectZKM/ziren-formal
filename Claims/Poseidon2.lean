module

public import Projects.Ziren.ZkmCoreMachine.Poseidon2.Proofs

/-! Claims about the Poseidon2 precompile chip of the core machine. Column 584
is `is_real`, `before i` and `after i` are the first limbs of word `i` before
and after the row, and `hash` is the permutation of the recursion hash chip. -/
open Spec.Ziren.Core Spec.Ziren.Machine zkm_core_machine.chips
open Proofs.Ziren.ZkmRecursionCore (hash)
open Proofs.Ziren.ZkmCoreMachine.Poseidon2

namespace Formal

/-- The memory lookups of a row: it sends the sixteen previous words at their
earlier times and receives the sixteen new words at its own time, at addresses
four apart, together with the syscall. -/
public theorem poseidon2_precompile_memory {K : Type} [Field K] (p m : Nat → K) :
    (Poseidon2Permute.sends p m).filter (fun l => decide (l.bus = .memory)) =
      (List.range 16).map (fun i => ⟨.memory, [m (352 + 13 * i), m (353 + 13 * i), address m i,
        m (before i), m (before i + 1), m (before i + 2), m (before i + 3)], m 584⟩) ∧
    Poseidon2Permute.receives p m = (List.range 16).map (fun i => ⟨.memory,
      [m 327, m 328, address m i, m (after i), m (after i + 1), m (after i + 2), m (after i + 3)],
      m 584⟩) ++ [⟨.syscall, [m 327, m 328, 48, m 329, 0], m 584⟩] :=
  ⟨memory_sends p m, receives_eq p m⟩

/-- On a real satisfying row the sixteen words received are, as field elements,
the permutation of the sixteen words sent. -/
public theorem poseidon2_precompile_row (p m v : Nat → Base)
    (zero : ∀ x ∈ Poseidon2Permute.constraints p m v, x = 0) (real : m 584 = 1) :
    (fun i : Fin 16 => word m (after i)) = hash fun i : Fin 16 => word m (before i) :=
  words_eq p m v zero real

/-- If the byte lookups of the row are rows of the byte table, the words are
below the characteristic, so the integers received are the canonical values of
the permutation of the integers sent. -/
public theorem poseidon2_precompile_words (p m v : Nat → Base)
    (zero : ∀ x ∈ Poseidon2Permute.constraints p m v, x = 0) (real : m 584 = 1)
    (bytes : ∀ l ∈ Poseidon2Permute.sends p m, l.bus = .byte → l.mult ≠ 0 → ByteFacts l.values)
    (i : Fin 16) :
    wordNat m (before i) < 2130706433 ∧ wordNat m (after i) < 2130706433 ∧
      wordNat m (after i) = (hash (fun j : Fin 16 => ((wordNat m (before j) : Nat) : Base)) i).val :=
  words_nat p m v zero real bytes i

end Formal
