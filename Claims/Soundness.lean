module

public import Composition.Ziren.Soundness.Sumcheck
public import Composition.Ziren.Soundness.Stack
public import Composition.Ziren.Soundness.Ood
public import Composition.Ziren.Soundness.Lambda
public import Composition.Ziren.Soundness.Reduction
public import Composition.Ziren.Soundness.Layout

open Spec.Ziren Spec.Ziren.Jagged Composition.Ziren.Soundness Finset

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

public theorem jagged_indicator_pairs {E : Type} [Field E] (ω : E) (row zs : List E)
    (cur nxt : List Bool) (hrow : 4 ≤ row.length)
    (hc : cur.length ≤ max row.length zs.length + 1)
    (hn : nxt.length ≤ max row.length zs.length + 1) :
    evaluation ω ⟨row, zs, cur.map castB, nxt.map castB⟩ =
      ∑ A ∈ range (2 ^ row.length), ∑ B ∈ range (2 ^ zs.length),
        rowWeight ω row A * eqNat zs B *
          if A + bitsVal cur = B ∧ B < bitsVal nxt then 1 else 0 :=
  evaluation_bits ω row zs cur nxt hrow hc hn

public theorem jagged_indicator {E : Type} [Field E] (ω : E) (row zs : List E)
    (cur nxt : List Bool) (hrow : 4 ≤ row.length)
    (hc : cur.length ≤ max row.length zs.length + 1)
    (hn : nxt.length ≤ max row.length zs.length + 1)
    (order : bitsVal cur ≤ bitsVal nxt) (rows : bitsVal nxt - bitsVal cur ≤ 2 ^ row.length)
    (fits : bitsVal nxt ≤ 2 ^ zs.length) :
    evaluation ω ⟨row, zs, cur.map castB, nxt.map castB⟩ =
      ∑ B ∈ range (2 ^ zs.length),
        (if bitsVal cur ≤ B ∧ B < bitsVal nxt then rowWeight ω row (B - bitsVal cur) else 0) *
          eqNat zs B :=
  evaluation_table ω row zs cur nxt hrow hc hn order rows fits

public theorem coordinate_degree_zeros {N : ℕ} (d : ℕ) (G : (Fin N → F) → F)
    (h : ∀ i, DegLE d i G) (u : Fin N → F) (hu : G u ≠ 0) :
    #{r | G r = 0} ≤ N * d * Fintype.card F ^ (N - 1) :=
  by convert degLE_zero_count d G h u hu

omit [DecidableEq F] in
open scoped Classical in
public theorem sumcheck_function_sound (N d : ℕ) (pos : 0 < N) (G : (Fin N → F) → F)
    (hG : ∀ i, DegLE d i G) (msg : Fin N → (Fin N → F) → List F) (claim : F)
    (indep : ∀ i r x, msg i (Function.update r i x) = msg i r)
    (len : ∀ i r, (msg i r).length ≤ d + 1)
    (wrong : claim ≠ sumOut (List.finRange N) G 0) :
    #{r | RoundEquations (G r) claim (List.ofFn fun i => (⟨msg i r, r i⟩ : Round F))} ≤
      N * d * Fintype.card F ^ (N - 1) :=
  sumcheck_fn_count' N d pos G hG msg claim indep len wrong

public theorem jagged_batching {K κ : ℕ} (hK : K ≤ 2 ^ κ) (y y' : ℕ → F)
    (ne : ∃ k, k < K ∧ y k ≠ y' k) :
    #{zc : Fin κ → F | batch K zc y = batch K zc y'} ≤ κ * Fintype.card F ^ (κ - 1) :=
  by convert batch_count hK y y' ne

omit [DecidableEq F] in
open scoped Classical in
public theorem jagged_reduction_sound {ω : F} {rowR : List F} {bd : ℕ → List Bool}
    {K κ m n : ℕ} (geo : Geometry rowR bd K n m) (hK : K ≤ 2 ^ κ) (hm : 0 < m) (hn : 0 < n)
    (Q y : ℕ → F) (P : Prover κ m n F) (fair : P.Fair)
    (wrong : ∃ k, k < K ∧ y k ≠ colEval ω rowR bd Q k) :
    #{c | Accepts ω rowR bd K Q y P c} * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) :=
  jagged_count geo hK hm hn Q y P fair wrong

omit [DecidableEq F] in
open scoped Classical in
public theorem jagged_verifier_sound {κ m n : ℕ} (cast : Base →+* F) (chip : Bool) (ω : F)
    (stacked : List F → F → Prop) (row : List F) (rs : List (Columns F))
    (bits : List (List Bool))
    (geo : Geometry row.reverse (fun k => bits.getD k []) (entries rs).length n m)
    (Q : ℕ → F) (P : Prover κ m n F) (fair : P.Fair)
    (p : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F) → Reduction F) (tr : Transcript P p)
    (opened : ∀ c, stacked (p c).outer.point (p c).expected →
      (p c).expected = mle Q (p c).outer.point)
    (wrong : ∃ k, k < (entries rs).length ∧
      (entries rs).getD k 0 ≠ colEval ω row.reverse (fun k => bits.getD k []) Q k) :
    #{c | Inner cast chip ω (bitRows bits) stacked row rs (p c)} * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) :=
  inner_count cast chip ω stacked row rs bits geo Q P fair p tr opened wrong

omit [Fintype F] [DecidableEq F] in
public theorem jagged_layout {chip : Bool} {ρ N n m : ℕ} {rounds : List Layout}
    {bs : List (List Base)} (rowR : List F) (hρ : rowR.length = ρ) (h4 : 4 ≤ ρ)
    (c : LayoutChecks chip ρ N rounds bs) (dim : Dimensions n bs) (hbits : n ≤ max ρ m + 1)
    (nowrap : 2 ^ n + 2 ^ ρ ≤ KoalaBear.fieldSize)
    (area : (rounds.map (Layout.area N)).sum ≤ 2 ^ m)
    (areaP : (rounds.map (Layout.area N)).sum < KoalaBear.fieldSize) :
    bitRows (bs.map boolRow) = bs ∧ bs.length = (heightsOf rounds).length + 1 ∧
    Geometry rowR (fun k => (bs.map boolRow).getD k []) (heightsOf rounds).length n m ∧
    ∀ k, k ≤ (heightsOf rounds).length →
      bitsVal ((bs.map boolRow).getD k []) = ((heightsOf rounds).take k).sum :=
  layout_geometry rowR hρ h4 c dim hbits nowrap area areaP

omit [DecidableEq F] in
open scoped Classical in
public theorem jagged_verifier_checked {κ m n : ℕ} (cfg : Config F) (ω : F) (o : Opening F)
    (row : List F) (dim : Dimensions n o.bits) (hbits : n ≤ max row.length m + 1)
    (nowrap : 2 ^ n + 2 ^ row.length ≤ KoalaBear.fieldSize)
    (area : (o.rounds.map (Layout.area o.stack.height)).sum ≤ 2 ^ m)
    (areaP : (o.rounds.map (Layout.area o.stack.height)).sum < KoalaBear.fieldSize)
    (Q : ℕ → F) (P : Prover κ m n F) (fair : P.Fair)
    (p : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F) → Reduction F) (tr : Transcript P p)
    (opened : ∀ c, Stacked cfg.openBatches o.raw o.stack (p c).outer.point (p c).expected →
      (p c).expected = mle Q (p c).outer.point)
    (wrong : ∃ k, k < (entries o.columns).length ∧
      (entries o.columns).getD k 0 ≠ columnEval ω row.reverse (heightsOf o.rounds) Q k) :
    #{c | ChecksOpening cfg ω { o with sumcheck := p c } row} * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) :=
  checked_count cfg ω o row dim hbits nowrap area areaP Q P fair p tr opened wrong

omit [Fintype F] [DecidableEq F] in
public theorem jagged_layout_wide {chip : Bool} {ρ N n m : ℕ} {rounds : List Layout}
    {bs : List (List Base)} (rowR : List F) (hρ : rowR.length = ρ) (h4 : 4 ≤ ρ)
    (c : LayoutChecks chip ρ N rounds bs) (dim : Dimensions n bs) (hbits : n ≤ max ρ m + 1)
    (wide : 30 < n) (hsum : (heightsOf rounds).sum < KoalaBear.fieldSize)
    (area : (rounds.map (Layout.area N)).sum ≤ 2 ^ m)
    (areaP : (rounds.map (Layout.area N)).sum < KoalaBear.fieldSize) :
    bitRows (bs.map boolRow) = bs ∧ bs.length = (heightsOf rounds).length + 1 ∧
    Geometry rowR (fun k => (bs.map boolRow).getD k []) (heightsOf rounds).length n m ∧
    ∀ k, k ≤ (heightsOf rounds).length →
      bitsVal ((bs.map boolRow).getD k []) = ((heightsOf rounds).take k).sum :=
  layout_geometry_wide rowR hρ h4 c dim hbits wide hsum area areaP

omit [DecidableEq F] in
open scoped Classical in
public theorem jagged_verifier_wide {κ m n : ℕ} (cfg : Config F) (ω : F) (o : Opening F)
    (row : List F) (dim : Dimensions n o.bits) (hbits : n ≤ max row.length m + 1)
    (wide : 30 < n) (hsum : (heightsOf o.rounds).sum < KoalaBear.fieldSize)
    (area : (o.rounds.map (Layout.area o.stack.height)).sum ≤ 2 ^ m)
    (areaP : (o.rounds.map (Layout.area o.stack.height)).sum < KoalaBear.fieldSize)
    (Q : ℕ → F) (P : Prover κ m n F) (fair : P.Fair)
    (p : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F) → Reduction F) (tr : Transcript P p)
    (opened : ∀ c, Stacked cfg.openBatches o.raw o.stack (p c).outer.point (p c).expected →
      (p c).expected = mle Q (p c).outer.point)
    (wrong : ∃ k, k < (entries o.columns).length ∧
      (entries o.columns).getD k 0 ≠ columnEval ω row.reverse (heightsOf o.rounds) Q k) :
    #{c | ChecksOpening cfg ω { o with sumcheck := p c } row} * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) :=
  checked_count_wide cfg ω o row dim hbits wide hsum area areaP Q P fair p tr opened wrong

public theorem jagged_layout_example :
    LayoutChecks false exRow.length exOpening.stack.height exOpening.rounds exOpening.bits ∧
    Dimensions 3 exOpening.bits ∧ 3 ≤ max exRow.length 2 + 1 ∧
    2 ^ 3 + 2 ^ exRow.length ≤ KoalaBear.fieldSize ∧
    (exOpening.rounds.map (Layout.area exOpening.stack.height)).sum ≤ 2 ^ 2 ∧
    (exOpening.rounds.map (Layout.area exOpening.stack.height)).sum < KoalaBear.fieldSize ∧
    heightsOf exOpening.rounds = [3, 1] ∧
    exProver.Fair ∧ Transcript exProver exProof ∧
    (∀ c, (exProof c).expected = mle (fun _ => 0) (exProof c).outer.point) ∧
    ∃ k, k < (entries exOpening.columns).length ∧ (entries exOpening.columns).getD k 0 ≠
      columnEval 1 exRow.reverse (heightsOf exOpening.rounds) (fun _ => 0) k :=
  exPremises

end Formal
