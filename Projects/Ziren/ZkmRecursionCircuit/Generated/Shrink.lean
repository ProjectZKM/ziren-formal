-- Generated from the pinned Ziren builder by Projects/Ziren/ZkmRecursionCircuit/extractor/rust/shrink.rs.
module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Callers
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Shrink

@[expose] public section

namespace zkm_recursion_circuit.machine
open Spec.Ziren

variable {F : Type} (H : HashWords F)

def callerDigest (m : Caller) (p : Row F) : Digest F :=
  match m with
  | .normalize => H (slice p 0 240)
  | .reduce => H (slice p 0 240)
  | .root => H (slice p 190 8 ++ slice p 0 32 ++ slice p 239 1 ++ slice p 198 8)
  | .reduceToRoot => H (slice p 190 8 ++ slice p 0 32 ++ slice p 239 1 ++ slice p 198 8)
  | .statement => H (slice p 190 8 ++ slice p 0 32 ++ slice p 239 1 ++ slice p 198 8)

def childDigest (m : DigestMode) (p : Row F) : Digest F :=
  match m with
  | .reduce => H (slice p 0 240)
  | .root => H (slice p 190 8 ++ slice p 0 32 ++ slice p 239 1 ++ slice p 198 8)
  | .reduceToRoot => H (slice p 0 240)
  | .statement => H (slice p 0 240)

def parentDigest (m : DigestMode) (p : Row F) : Digest F :=
  match m with
  | .reduce => H (slice p 0 240)
  | .root => H (slice p 190 8 ++ slice p 0 32 ++ slice p 239 1 ++ slice p 198 8)
  | .reduceToRoot => H (slice p 190 8 ++ slice p 0 32 ++ slice p 239 1 ++ slice p 198 8)
  | .statement => H (slice p 190 8 ++ slice p 0 32 ++ slice p 239 1 ++ slice p 198 8)

def shrinkChecks [One F] (m : DigestMode) (key : Option (Digest F)) (p : Row F) : Prop :=
  shrinkGuard p ∧ (∀ k, key = some k → ∀ i, k i = p ⟨198 + i.val, by omega⟩) ∧
    ∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = childDigest H m p i

def shrinkCommit [Zero F] (m : DigestMode) (input : Row F) : Row F :=
  let p := withDigest input (parentDigest H m input)
  match m with
  | .reduce => p
  | .root => p
  | .reduceToRoot => p
  | .statement => fun i =>
      if (0 ≤ i.val ∧ i.val < 32) ∨ (190 ≤ i.val ∧ i.val < 206) ∨ (237 ≤ i.val ∧ i.val < 248) then p i else 0

end zkm_recursion_circuit.machine
