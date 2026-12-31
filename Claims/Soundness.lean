module

public import Composition.Ziren.Soundness.Sumcheck
public import Composition.Ziren.Soundness.Stack
public import Composition.Ziren.Soundness.Ood
public import Composition.Ziren.Soundness.Lambda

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

open scoped Classical in
public theorem multilinear_agree {m : Nat} (p q : MvPolynomial (Fin m) F) (ne : p ≠ q)
    (hp : ∀ i, p.degreeOf i ≤ 1) (hq : ∀ i, q.degreeOf i ≤ 1) :
    #{x | MvPolynomial.eval x p = MvPolynomial.eval x q} ≤ m * Fintype.card F ^ (m - 1) :=
  multilinear_agree_count p q ne hp hq

open scoped Classical in
public theorem ood_collision {m L s : Nat} (P : Fin L → MvPolynomial (Fin m) F)
    (inj : Function.Injective P) (ml : ∀ a i, (P a).degreeOf i ≤ 1) :
    #{z : Fin s → Fin m → F | ∃ a b, a ≠ b ∧
      ∀ j, MvPolynomial.eval (z j) (P a) = MvPolynomial.eval (z j) (P b)} ≤
      L.choose 2 * (m * Fintype.card F ^ (m - 1)) ^ s :=
  ood_collision_count P inj ml

open scoped Classical in
public theorem ood_collision_quintic_sound {m L s : Nat} (vars : m ≤ 32)
    (card : Fintype.card F = 2130706433 ^ 5) (P : Fin L → MvPolynomial (Fin m) F)
    (inj : Function.Injective P) (ml : ∀ a i, (P a).degreeOf i ≤ 1) :
    #{z : Fin s → Fin m → F | ∃ a b, a ≠ b ∧
      ∀ j, MvPolynomial.eval (z j) (P a) = MvPolynomial.eval (z j) (P b)} * 2 ^ (149 * s) ≤
      L.choose 2 * Fintype.card F ^ (m * s) :=
  ood_collision_quintic vars card P inj ml

open scoped Classical in
public theorem lambda_batching (cs ts : List F) (len : cs.length = ts.length) (ne : cs ≠ ts) :
    #{x | powers x 0 cs = powers x 0 ts} ≤ cs.length - 1 :=
  lambda_count cs ts len ne

end Formal
