module

public import Composition.Ziren.Ark.SeqSchedules
public import Composition.Ziren.Ark.Grind.Compress

/-!
# Evaluated bounds of the pinned schedules

Three sets of numbers for the core, shrink and compress schedules, each stated as inequalities
between rational numbers that `norm_num` evaluates. None uses `native_decide`.

* `interactive`: the closed form `Bound.boundR` of ArkLib's interactive error bound, with no
  grinding. It lies below 128 bits for every schedule: about 105.27, 105.64 and 102.18 bits.
  The lower bounds are on `boundR`, the expression this repository evaluates, with the list
  sizes and fold bounds of the certificates in `Grind/`. They do not bound the true error of
  the protocol from below.
* `ShapeGoodBy`: the per-node terms after Ziren's grinding bits, with a margin factor `r`. The
  weakest node of every schedule is the query node of the first level: about 128.25, 128.46
  and 128.49 bits.
* `Compress.seq*`: ArkLib's collision term of one out-of-domain sample at the three levels of the
  compress schedule. At the second and third level it is above `2^-128`: about 126.87 and
  121.29 bits. So `Seq.OodShape` fails for compress, and the claim of `Seq.fsGrind` at
  `2^-128` is not available for the sequential order of that schedule.
-/

@[expose] public noncomputable section

open Whir Whir.ACFY24 Composition.Ziren.ACFY24 Composition.Ziren.Ark Composition.Ziren.Ark.Bound
open Composition.Ziren.Ark.IGood Composition.Ziren.Ark.ScheduleBits NodeBound

namespace Composition.Ziren.Ark.Evaluated

/-- `ShapeGood` with every stage term multiplied by `r`. With `r > 1` it states a margin: each
    term times `2^-bits` is at most `2^-128 / r`. -/
def ShapeGoodBy (r q : ℝ) (cert : Word → ℕ × ℕ) (fold : Word → ℝ) :
    Shape → LevelBitsSeq → (ℕ → ℕ) → ℕ → Prop
  | .close w t, _, cfb, cqb =>
    (∀ j : Fin w.rows, RGood (r * (fold w + (cert w).2 * 2 / q)) (cfb j)) ∧
      RGood (r * ((cert w).1 / 2 ^ w.folded) ^ t) cqb
  | .level w s t rest, bs, cfb, cqb =>
    (∀ j : Fin w.rows, RGood (r * (fold w + (cert w).2 * 2 / q)) ((bs 0).1 j)) ∧
      RGood (r * (((cert rest.word).2.choose 2 * (2 ^ w.code - 1) ^ s : ℕ) / q ^ s)) 0 ∧
      RGood (r * ((cert w).1 / 2 ^ w.folded) ^ t) (bs 0).2 ∧
      RGood (r * ((cert rest.word).2 * ((s + t : ℕ) / q))) 0 ∧
      ShapeGoodBy r q cert fold rest (bs ∘ Nat.succ) cfb cqb

/-- At `r = 1` the margin form is `ShapeGood`. -/
theorem shapeGoodBy_one (q : ℝ) (cert : Word → ℕ × ℕ) (fold : Word → ℝ) :
    ∀ (s : Shape) (bs : LevelBitsSeq) (cfb : ℕ → ℕ) (cqb : ℕ),
      ShapeGoodBy 1 q cert fold s bs cfb cqb ↔ ShapeGood q cert fold s bs cfb cqb
  | .close _ _, _, _, _ => by simp only [ShapeGoodBy, ShapeGood, one_mul]
  | .level _ _ _ rest, bs, cfb, cqb => by
    simp only [ShapeGoodBy, ShapeGood, one_mul, shapeGoodBy_one q cert fold rest]

theorem rgood_mono {x : ℝ} {b b' : ℕ} (hb : b ≤ b') (h : RGood x b) : RGood x b' :=
  h.trans (pow_le_pow_right₀ (by norm_num) hb)

/-- ArkLib's collision bound of one multilinear sample in `κ > 0` variables is exactly
    `C(L, 2) · κ / |F|`. -/
theorem ood_seq_eq {F : Type} [Field F] [Fintype F] (κ L : ℕ) (hκ : 0 < κ) :
    (((OutOfDomainSample.eq F κ).collisionProbBound L : ℚ) : ℝ) =
      ((L.choose 2 * κ : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  simp only [OutOfDomainSample.collisionProbBound, OutOfDomainSample.eq, Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card F : ℝ) ^ κ = (Fintype.card F : ℝ) ^ (κ - 1) * Fintype.card F := by
    rw [← pow_succ, Nat.sub_add_cancel hκ]
  rw [h1]
  field_simp

namespace Core
open Grind.Core

/-- **The interactive bound of the core schedule**, with no grinding: `boundR` lies in
    `(0.827, 0.828] · 2^-105`, which is 105.27 bits. -/
theorem interactive : 827 / 1000 * 2 ^ (-105 : ℤ) < boundR q cert fold S ∧
    boundR q cert fold S ≤ 828 / 1000 * 2 ^ (-105 : ℤ) := by
  simp only [boundR, S, cert, fold, Shape.word]
  simp only [show (⟨6, 6, 13⟩ : Word) ≠ ⟨3, 18, 19⟩ by decide,
    show (⟨6, 6, 13⟩ : Word) ≠ ⟨6, 12, 16⟩ by decide,
    show (⟨6, 12, 16⟩ : Word) ≠ ⟨3, 18, 19⟩ by decide, ite_false, ite_true]
  unfold q KoalaBear.fieldSize
  constructor <;> norm_num only [Nat.choose_two_right]

set_option maxRecDepth 100000 in
/-- **Every node of the core schedule with its margin**: each stage term times `2^-bits` is at
    most `2^-128 · 1000/1188`, which is 128.248 bits. -/
theorem margin : ShapeGoodBy (1188 / 1000) q cert fold S
    (schedBits Generated.core) (closeFoldBits Generated.core) Generated.core.finalPow := by
  have b0 : ∀ j : Fin 3, 0 ≤ (schedBits Generated.core 0).1 j := by decide
  have q0 : (schedBits Generated.core 0).2 = Generated.core.finalPow := rfl
  have b1 : ∀ j : Fin 6, 4 ≤ (schedBits Generated.core 1).1 j := by decide
  have q1 : (schedBits Generated.core 1).2 = Generated.core.finalPow := rfl
  have bc : ∀ j : Fin 6, 6 ≤ closeFoldBits Generated.core j := by decide
  have qf : Generated.core.finalPow = 22 := rfl
  refine ⟨fun j => rgood_mono (b0 j) ?_, ?_, ?_, ?_, fun j => rgood_mono (b1 j) ?_, ?_, ?_, ?_,
    fun j => rgood_mono (bc j) ?_, ?_⟩ <;>
    simp only [q0, q1, qf, Function.comp, RGood, Shape.word, cert, fold, q,
      KoalaBear.fieldSize] <;> norm_num [Nat.choose_two_right]

/-- **The margin of the core schedule is sharp**: at the query node of the first level the term
    `(3/4)^256 · 2^-22` exceeds `2^-128 · 1000/1189`, which is 128.250 bits. -/
theorem margin_sharp : ¬ ShapeGoodBy (1189 / 1000) q cert fold S
    (schedBits Generated.core) (closeFoldBits Generated.core) Generated.core.finalPow := by
  intro h
  have q0 : (schedBits Generated.core 0).2 = 22 := rfl
  simp only [ShapeGoodBy, S, Shape.word, cert, RGood, q0] at h
  have h1 := h.2.2.1
  norm_num at h1

end Core

namespace Shrink
open Grind.Shrink

/-- **The interactive bound of the shrink schedule**, with no grinding: `boundR` lies in
    `(0.642, 0.643] · 2^-105`, which is 105.64 bits. -/
theorem interactive : 642 / 1000 * 2 ^ (-105 : ℤ) < boundR q cert fold S ∧
    boundR q cert fold S ≤ 643 / 1000 * 2 ^ (-105 : ℤ) := by
  simp only [boundR, S, cert, fold, Shape.word]
  simp only [show (⟨6, 6, 14⟩ : Word) ≠ ⟨3, 18, 20⟩ by decide,
    show (⟨6, 6, 14⟩ : Word) ≠ ⟨6, 12, 17⟩ by decide,
    show (⟨6, 12, 17⟩ : Word) ≠ ⟨3, 18, 20⟩ by decide, ite_false, ite_true]
  unfold q KoalaBear.fieldSize
  constructor <;> norm_num only [Nat.choose_two_right]

set_option maxRecDepth 100000 in
/-- **Every node of the shrink schedule with its margin**: each stage term times `2^-bits` is
    at most `2^-128 · 1000/1372`, which is 128.456 bits. -/
theorem margin : ShapeGoodBy (1372 / 1000) q cert fold S
    (schedBits Generated.shrink) (closeFoldBits Generated.shrink) Generated.shrink.finalPow := by
  have b0 : ∀ j : Fin 3, 0 ≤ (schedBits Generated.shrink 0).1 j := by decide
  have q0 : (schedBits Generated.shrink 0).2 = Generated.shrink.finalPow := rfl
  have b1 : ∀ j : Fin 6, 7 ≤ (schedBits Generated.shrink 1).1 j := by decide
  have q1 : (schedBits Generated.shrink 1).2 = Generated.shrink.finalPow := rfl
  have bc : ∀ j : Fin 6, 8 ≤ closeFoldBits Generated.shrink j := by decide
  have qf : Generated.shrink.finalPow = 22 := rfl
  refine ⟨fun j => rgood_mono (b0 j) ?_, ?_, ?_, ?_, fun j => rgood_mono (b1 j) ?_, ?_, ?_, ?_,
    fun j => rgood_mono (bc j) ?_, ?_⟩ <;>
    simp only [q0, q1, qf, Function.comp, RGood, Shape.word, cert, fold, q,
      KoalaBear.fieldSize] <;> norm_num [Nat.choose_two_right]

/-- **The margin of the shrink schedule is sharp**: at the query node of the first level the
    term `(5/8)^157 · 2^-22` exceeds `2^-128 · 1000/1373`, which is 128.458 bits. -/
theorem margin_sharp : ¬ ShapeGoodBy (1373 / 1000) q cert fold S
    (schedBits Generated.shrink) (closeFoldBits Generated.shrink) Generated.shrink.finalPow := by
  intro h
  have q0 : (schedBits Generated.shrink 0).2 = 22 := rfl
  simp only [ShapeGoodBy, S, Shape.word, cert, RGood, q0] at h
  have h1 := h.2.2.1
  norm_num at h1

end Shrink

namespace Compress
open Grind.Compress

/-- **The interactive bound of the compress schedule**, with no grinding: `boundR` lies in
    `(0.882, 0.883] · 2^-102`, which is 102.18 bits. -/
theorem interactive : 882 / 1000 * 2 ^ (-102 : ℤ) < boundR q cert fold S ∧
    boundR q cert fold S ≤ 883 / 1000 * 2 ^ (-102 : ℤ) := by
  simp only [boundR, S, cert, fold, Shape.word]
  norm_num only
  simp only [ite_true, ite_false]
  unfold q KoalaBear.fieldSize
  constructor <;> norm_num only [Nat.choose_two_right]

set_option maxRecDepth 100000 in
/-- **Every node of the compress schedule with its margin**: each stage term times `2^-bits`
    is at most `2^-128 · 1000/1405`, which is 128.490 bits. -/
theorem margin : ShapeGoodBy (1405 / 1000) q cert fold S
    (schedBits Generated.compress) (closeFoldBits Generated.compress)
    Generated.compress.finalPow := by
  have b0 : ∀ j : Fin 2, 14 ≤ (schedBits Generated.compress 0).1 j := by decide
  have q0 : (schedBits Generated.compress 0).2 = Generated.compress.finalPow := rfl
  have b1 : ∀ j : Fin 4, 17 ≤ (schedBits Generated.compress 1).1 j := by decide
  have q1 : (schedBits Generated.compress 1).2 = Generated.compress.finalPow := rfl
  have b2 : ∀ j : Fin 4, 21 ≤ (schedBits Generated.compress 2).1 j := by decide
  have q2 : (schedBits Generated.compress 2).2 = Generated.compress.finalPow := rfl
  have bc : ∀ j : Fin 4, 24 ≤ closeFoldBits Generated.compress j := by decide
  have qf : Generated.compress.finalPow = 26 := rfl
  refine ⟨fun j => rgood_mono (b0 j) ?_, ?_, ?_, ?_, fun j => rgood_mono (b1 j) ?_, ?_, ?_, ?_,
    fun j => rgood_mono (b2 j) ?_, ?_, ?_, ?_, fun j => rgood_mono (bc j) ?_, ?_⟩ <;>
    simp only [q0, q1, q2, qf, Function.comp, RGood, Shape.word, cert, fold, q,
      KoalaBear.fieldSize] <;> norm_num [Nat.choose_two_right]

/-- **The margin of the compress schedule is sharp**: at the query node of the first level the
    term `(3460189/2^24)^45 · 2^-26` exceeds `2^-128 · 1000/1406`, which is 128.492 bits. -/
theorem margin_sharp : ¬ ShapeGoodBy (1406 / 1000) q cert fold S
    (schedBits Generated.compress) (closeFoldBits Generated.compress) Generated.compress.finalPow := by
  intro h
  have q0 : (schedBits Generated.compress 0).2 = 26 := rfl
  simp only [ShapeGoodBy, S, Shape.word, cert, RGood, q0] at h
  have h1 := h.2.2.1
  norm_num at h1

/-- The collision term of one out-of-domain sample: `C(L, 2) · κ / |F|`. -/
def seqTerm (L κ : ℕ) : ℝ := ((L.choose 2 * κ : ℕ) : ℝ) / q

/-- **One out-of-domain sample at the first level of compress** (list size 769, 19 variables)
    meets `2^-128`. -/
theorem seq0 : seqTerm 769 19 ≤ 2 ^ (-128 : ℤ) := by
  unfold seqTerm q KoalaBear.fieldSize; norm_num [Nat.choose_two_right]

/-- **One out-of-domain sample at the second level of compress** (list size 6145, 15
    variables): the term lies in `(2.194, 2.195] · 2^-128`, which is 126.87 bits. -/
theorem seq1 : 2194 / 1000 * 2 ^ (-128 : ℤ) < seqTerm 6145 15 ∧
    seqTerm 6145 15 ≤ 2195 / 1000 * 2 ^ (-128 : ℤ) := by
  unfold seqTerm q KoalaBear.fieldSize
  constructor <;> (rw [Nat.choose_two_right]; norm_num)

/-- **One out-of-domain sample at the third level of compress** (list size 49493, 11
    variables): the term lies in `(104.3, 104.4] · 2^-128`, which is 121.29 bits. -/
theorem seq2 : 1043 / 10 * 2 ^ (-128 : ℤ) < seqTerm 49493 11 ∧
    seqTerm 49493 11 ≤ 1044 / 10 * 2 ^ (-128 : ℤ) := by
  unfold seqTerm q KoalaBear.fieldSize
  constructor <;> (rw [Nat.choose_two_right]; norm_num)

/-- `seqTerm` is ArkLib's collision bound of one multilinear sample over `KoalaBear.Ext5`. -/
theorem seqTerm_eq (L κ : ℕ) (hκ : 0 < κ) :
    (((OutOfDomainSample.eq KoalaBear.Ext5 κ).collisionProbBound L : ℚ) : ℝ) = seqTerm L κ := by
  rw [ood_seq_eq κ L hκ, card_q, seqTerm]

/-- **The single-sample condition fails for compress.** `Seq.OodShape` asks for
    `C(L, 2) · κ / |F| ≤ 2^-128` at every level; the second level of compress exceeds it. -/
theorem not_oodShape : ¬ Seq.OodShape (Fintype.card KoalaBear.Ext5) cert S := by
  intro h
  simp only [Seq.OodShape, S, Shape.word, cert, card_q, RGood] at h
  have h1 := h.2.1
  unfold q KoalaBear.fieldSize at h1
  norm_num [Nat.choose_two_right] at h1

end Compress

end Composition.Ziren.Ark.Evaluated
