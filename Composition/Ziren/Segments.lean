module

public import CompPoly.Fields.KoalaBear.Basic
public import Projects.Ziren.ZkmRecursionCircuit.Generated.Compose

@[expose] public section
namespace Composition.Ziren
open Spec.Ziren zkm_recursion_circuit.machine

abbrev F := KoalaBear.Field

/-- Coordinates which the Compose adjacency test connects unconditionally. -/
structure Point where
  pc : F
  shard : F
  programKey : Digest F
  deferred : Digest F
  init : Fin 32 → F
  finalize : Fin 32 → F
  chain : Digest F

def first (s : Summary F) : Point :=
  ⟨s.startPC, s.startShard, s.programKey, s.startDeferred, s.prevInit, s.prevFinalize, s.chainStart⟩

def last (s : Summary F) : Point :=
  ⟨s.nextPC, s.nextShard, s.programKey, s.endDeferred, s.lastInit, s.lastFinalize, s.chainEnd⟩

variable {A W : Type}

/-- A nonempty execution, labelled with the original fragments in order. -/
inductive Walk (step : A → Point → Point → Prop) : Point → List A → Point → Prop
  | one {x a b} : step x a b → Walk step a [x] b
  | join {xs ys a b c} : Walk step a xs b → Walk step b ys c → Walk step a (xs ++ ys) c

theorem Walk.nonempty {step : A → Point → Point → Prop} {a b : Point} {xs : List A}
    (h : Walk step a xs b) : xs ≠ [] := by
  induction h with
  | one => simp
  | join _ _ ih _ => simp [ih]

/-- Each child contributes its own block of fragments in source order. -/
inductive Blocks (part : Row F → List A → Prop) : List (Row F) → List A → Prop
  | nil : Blocks part [] []
  | cons {p ps xs ys} : part p xs → Blocks part ps ys → Blocks part (p :: ps) (xs ++ ys)

theorem Blocks.map {P Q : Row F → List A → Prop} {ps xs}
    (h : Blocks P ps xs) (lift : ∀ p ys, P p ys → Q p ys) : Blocks Q ps xs := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (lift _ _ a) ih

variable {H : HashWords F} {k : Digest F} {flag : F} {step : A → Point → Point → Prop}

def Spans (step : A → Point → Point → Prop) (p : Row F) (xs : List A) : Prop :=
  Walk step (first (summary p)) xs (last (summary p))

theorem connected {a b : Summary F} {d source : Digest F} (h : Adjacent k d source a b) :
    last a = first b := by
  obtain ⟨_, _, deferred, prog, pc, shard, chain, _, _, _, _, _, _, ini, fin, _⟩ := h
  simp only [last, first, deferred, prog, pc, shard, chain, ini, fin]

theorem fold_walk {acc out : Summary F} {ps : List (Row F)} {xs ys : List A}
    (start : Walk step (first acc) xs (last acc))
    (rest : Blocks (Spans step) ps ys)
    (ok : foldRest (fun a q => Adjacent k (H (reduceWords q)) (stored q) a (summary q))
      (fun a q => joinSegments k flag a (summary q)) out acc ps) :
    Walk step (first out) (xs ++ ys) (last out) := by
  induction rest generalizing acc xs with
  | nil =>
    simp only [foldRest] at ok
    simpa [← ok] using start
  | @cons p ps zs ws here _ ih =>
    obtain ⟨check, tail⟩ := ok
    have next : Walk step (last acc) zs (last (summary p)) := by
      rw [connected check]
      exact here
    have path := Walk.join start next
    have key := check.2.2.2.1
    have combined : Walk step (first (joinSegments k flag acc (summary p)))
        (xs ++ zs) (last (joinSegments k flag acc (summary p))) := by
      simpa only [first, last, joinSegments, key] using path
    simpa only [List.append_assoc] using ih combined tail

theorem compose_walk {out : Summary F} {ps : List (Row F)} {xs : List A}
    (children : Blocks (Spans step) ps xs)
    (ok : Compose summary H k flag out ps) : Walk step (first out) xs (last out) := by
  cases children with
  | nil => exact (show False from ok).elim
  | @cons p ps xs ys child rest =>
    exact fold_walk (acc := beginSegment k flag (summary p)) child rest ok.2

theorem digest_view (p : Row F) (d : Digest F) : summary (withDigest p d) = summary p := by
  unfold summary withDigest
  congr 1 <;> (funext i; dsimp only; split <;> first | rfl | omega)

end Composition.Ziren
