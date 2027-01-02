module

public import Composition.Ziren.Ark.Seq
public import Composition.Ziren.Ark.Grind.Core
public import Composition.Ziren.Ark.Grind.Shrink

/-!
# Fiat–Shamir with grinding for the sequential order: core and shrink

The claims `Grind.Core.fs` and `Grind.Shrink.fs` on the model with sequential out-of-domain
samples (`Seq.lean`). Each level has one more challenge node than in block mode, so a path has
39 challenges. The single-sample collision term `C(L, 2) · κ / |F|` is at most `2^-128` at both
levels of both schedules (`ood`).
-/

@[expose] public section

open Whir Whir.ACFY24 Composition.Ziren.ACFY24 Composition.Ziren.Ark.IGood
  Composition.Ziren.Ark.ScheduleBits
open scoped ENNReal

namespace Composition.Ziren.Ark.SeqSchedules

namespace Core
open Grind.Core

theorem ood : Seq.OodShape (Fintype.card KoalaBear.Ext5) cert S := by
  rw [card_q]
  refine ⟨?_, ?_, trivial⟩ <;>
    simp only [RGood, Shape.word, cert, q, KoalaBear.fieldSize] <;>
    norm_num [Nat.choose_two_right]

theorem challenges (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) : whirChallenges (Seq.W En φ S hF) = 39 := by
  simp [Seq.W, GenOrder.zirenP, S, toIParams, Seq.whirSpec', whirChallenges,
    whirLevelsChallenges, levelChallenges, closeChallenges, oodStageChallenges, closeCheckMoves,
    tailChallenges]

/-- **Fiat–Shamir with grinding for the core schedule, sequential order**: 39 challenges per
    path, error `(Q + 39) · 2^-128`. -/
theorem fs (En : Interleaved.Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    Seq.FSGrind En φ Generated.core cert S hF 39 :=
  Seq.fsGrind En φ _ cert fold fold_nonneg S hF (by decide) (by decide) (by decide) certified
    hfold good ood 39 (challenges En φ)

end Core

namespace Shrink
open Grind.Shrink

theorem ood : Seq.OodShape (Fintype.card KoalaBear.Ext5) cert S := by
  rw [card_q]
  refine ⟨?_, ?_, trivial⟩ <;>
    simp only [RGood, Shape.word, cert, q, KoalaBear.fieldSize] <;>
    norm_num [Nat.choose_two_right]

theorem challenges (En : Interleaved.Encoder KoalaBear.Ext5)
    (φ : KoalaBear.Field →+* KoalaBear.Ext5) : whirChallenges (Seq.W En φ S hF) = 39 := by
  simp [Seq.W, GenOrder.zirenP, S, toIParams, Seq.whirSpec', whirChallenges,
    whirLevelsChallenges, levelChallenges, closeChallenges, oodStageChallenges, closeCheckMoves,
    tailChallenges]

/-- **Fiat–Shamir with grinding for the shrink schedule, sequential order**: 39 challenges per
    path, error `(Q + 39) · 2^-128`. -/
theorem fs (En : Interleaved.Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5) :
    Seq.FSGrind En φ Generated.shrink cert S hF 39 :=
  Seq.fsGrind En φ _ cert fold fold_nonneg S hF (by decide) (by decide) (by decide) certified
    hfold good ood 39 (challenges En φ)

end Shrink

end Composition.Ziren.Ark.SeqSchedules
