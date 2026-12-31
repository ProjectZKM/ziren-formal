module

public import Composition.Ziren.Soundness.Sumcheck
public import Composition.Ziren.Soundness.Stack

open Spec.Ziren Composition.Ziren.Soundness Finset

namespace Formal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open scoped Classical in
public theorem sumcheck_sound (n d : Nat) (msg hon : Fin (n + 1) → (Fin (n + 1) → F) → List F)
    (final : (Fin (n + 1) → F) → F) (truth claim : F)
    (indep : ∀ i r x, msg i (Function.update r i x) = msg i r)
    (indepH : ∀ i r x, hon i (Function.update r i x) = hon i r)
    (len : ∀ i r, (msg i r).length ≤ d + 1) (lenH : ∀ i r, (hon i r).length ≤ d + 1)
    (honest : ∀ r, RoundEquations (final r) truth (List.ofFn fun i => ⟨hon i r, r i⟩))
    (wrong : claim ≠ truth) :
    #{r | RoundEquations (final r) claim (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))} ≤
      (n + 1) * d * Fintype.card F ^ n :=
  sumcheck_count n d msg hon final truth claim indep indepH len lenH honest wrong

open scoped Classical in
public theorem sumcheck_quintic_sound (n : Nat) (rounds : n + 1 ≤ 32)
    (card : Fintype.card F = 2130706433 ^ 5)
    (msg hon : Fin (n + 1) → (Fin (n + 1) → F) → List F)
    (final : (Fin (n + 1) → F) → F) (truth claim : F)
    (indep : ∀ i r x, msg i (Function.update r i x) = msg i r)
    (indepH : ∀ i r x, hon i (Function.update r i x) = hon i r)
    (len : ∀ i r, (msg i r).length ≤ 3) (lenH : ∀ i r, (hon i r).length ≤ 3)
    (honest : ∀ r, RoundEquations (final r) truth (List.ofFn fun i => ⟨hon i r, r i⟩))
    (wrong : claim ≠ truth) :
    #{r | RoundEquations (final r) claim (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))} *
      2 ^ 148 < Fintype.card F ^ (n + 1) :=
  sumcheck_quintic n rounds card msg hon final truth claim indep indepH len lenH honest wrong

open scoped Classical in
public theorem stacked_sound (k : Nat) (V value : F) (ne : value ≠ V) (T : (Fin k → F) → F)
    (truth : ∀ e, T e = V * ((List.ofFn e).map (1 - ·)).prod) :
    #{e | T e = value * ((List.ofFn e).map (1 - ·)).prod} ≤ k * Fintype.card F ^ (k - 1) :=
  stacked_count k V value ne T truth

public theorem stacked_deterministic (V value : F) (T : (Fin 0 → F) → F)
    (truth : ∀ e, T e = V * ((List.ofFn e).map (1 - ·)).prod) (e : Fin 0 → F)
    (accept : T e = value * ((List.ofFn e).map (1 - ·)).prod) : value = V :=
  stacked_exact V value T truth e accept

end Formal
