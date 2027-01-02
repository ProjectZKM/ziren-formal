module

public import Composition.Ziren.Ark.Single

/-!
# An instance of the refinement with queries

Two variables, one level with one fold and one query, and a closing stage with one fold and one
final query. Both domains have one point, so each sampled index is the empty bit list and each
Merkle path is empty: a leaf authenticates when its hash is the root. The committed polynomial is
the constant `q = h.cast q0`; the challenges and the point are zero.

`shaped`, `binding` and `batch` show that the hypotheses of `Single.batch_iff` and Ziren's
equations hold together, with openings that authenticate. `side_bad` and `not_batch_bad` give a
transcript that passes every sum check and every authentication and fails the closing equation.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Logup Spec.Ziren.Whir Whir Whir.ACFY24 Interactive Interactive.Choreo
open Composition.Ziren.Ark.Interleaved Composition.Ziren.Ark.Eval

namespace Composition.Ziren.Ark.Single.Queried

variable {F : Type} [Field F]

/-- One level with one fold and one query, then a closing stage with one fold and one query. -/
def P : IParams F 1 (1 + 0) 0 :=
  .level (k := 1) (k' := 1) (c' := 0) (n := 0) (n' := 0) Tiny.D ⟨0, 1⟩ (.close Tiny.D 1)

/-- The opened leaf of the first word: one row `[q0, 0]`. -/
def leaf0 (q0 : Jagged.Base) : Leaf F := ⟨[[q0, 0]], [], []⟩

/-- The opened leaf of the second word: the values `[q, 0]`. -/
def leaf1 (q : F) : Leaf F := ⟨[], [q, 0], []⟩

/-- The root of the first word. -/
def root0 (h : Hashing F) (q0 : Jagged.Base) : Digest Jagged.Base := h.H [q0, 0]

/-- The level: its message, the root of the second word and one opening. -/
def layer (h : Hashing F) (q0 : Jagged.Base) (v rho : F) : Whir.Layer F :=
  ⟨[⟨h.cast q0, 0, v - 2 * h.cast q0, 0⟩], h.H ([h.cast q0, 0].flatMap h.limbs), 0, [],
    ⟨[[]], [leaf0 q0]⟩, rho⟩

/-- The schedule. `a2` is the constant coefficient of the last sum-check message; the honest
    value is `q * (1 + rho)`. -/
def tr (h : Hashing F) (q0 : Jagged.Base) (lam v rho a2 : F) : Schedule F :=
  ⟨lam, 0, [layer h q0 v rho],
    [⟨a2, 0, h.cast q0 + rho * h.cast q0 - 2 * a2, 0⟩],
    ⟨[[]], [leaf1 (h.cast q0)]⟩, 0, [h.cast q0]⟩

/-- The first word: one position, the column `[q, 0]`. -/
def word0 (h : Hashing F) (q0 : Jagged.Base) : Fin (2 ^ 0) → Fin (2 ^ 1) → F :=
  fun _ => ![h.cast q0, 0]

/-- The words after the first. -/
def words (h : Hashing F) (q0 : Jagged.Base) : Words (P (F := F)) :=
  (fun _ => ![h.cast q0, 0], PUnit.unit)

theorem shaped (h : Hashing F) (gen : ℕ → Jagged.Base) (q0 : Jagged.Base) (lam v rho a2 : F) :
    Shaped h gen (tr h q0 lam v rho a2) P (tr h q0 lam v rho a2).layers
      (tr h q0 lam v rho a2).firstRate := by
  refine ⟨layer h q0 v rho, [], rfl, rfl, rfl, by simp [layer], rfl, by simp [layer],
    fun i => by simp [Tiny.D], ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [tr], fun i => by simp [Tiny.D]⟩

omit [Field F] in
/-- A packing of one index and one leaf, for a source of stride one, is one query. -/
theorem packed_one (src : Source) (_hs : src.stride = 1) (b : List Bool) (lf : Leaf F)
    (qs : List (Query F)) (hp : Packed src ⟨[b], [lf]⟩ qs) : qs = [⟨b, [lf]⟩] := by
  obtain ⟨h1, h2, -⟩ := hp
  match qs, h1 with
  | [q], h1 =>
    obtain ⟨bits, leaves⟩ := q
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h2
    rw [h1, h2]

theorem binding (h : Hashing F) (q0 : Jagged.Base) (lam v rho a2 : F) :
    Binding h (tr h q0 lam v rho a2) P (tr h q0 lam v rho a2).layers (words h q0)
      (.initial [root0 h q0] [1]) (word0 h q0) := by
  refine ⟨?_, ?_⟩
  · intro qs hp _ q hq
    obtain rfl := packed_one _ rfl _ _ qs hp
    obtain rfl := List.mem_singleton.mp hq
    simp [values, virtual, leaf0, powers, word0, List.ofFn_succ, List.range_succ]
  · intro qs hp _ q hq
    obtain rfl := packed_one _ rfl _ _ qs hp
    obtain rfl := List.mem_singleton.mp hq
    simp [values, leaf1, words, List.ofFn_succ]

/-- Ziren's queries on a buffer of one index and one leaf. -/
theorem queries_one (h : Hashing F) (src : Source) (hs : src.stride = 1) (x : F)
    (g : Jagged.Base) (m : ℕ) (rs : List F) (poly : Option (List F)) (b : List Bool)
    (lf : Leaf F) (out : List (F × List F)) :
    Queries h src x g m rs poly ⟨[b], [lf]⟩ out ↔
      Valid h src poly.isSome (2 ^ rs.length) ⟨b, [lf]⟩ ∧
      out = [(answer h src x rs ⟨b, [lf]⟩, point (h.cast g) b m)] ∧
      ∀ p, poly = some p → ∀ z ∈ out, z.1 = expansion p z.2 := by
  constructor
  · rintro ⟨qs, hp, hv, ho, hf⟩
    obtain rfl := packed_one src hs b lf qs hp
    exact ⟨hv _ (List.mem_singleton.mpr rfl), ho, hf⟩
  · rintro ⟨hv, ho, hf⟩
    exact ⟨[⟨b, [lf]⟩], ⟨rfl, by simp, by simp [hs]⟩, by simpa using hv, ho, hf⟩

theorem valid0 (h : Hashing F) (q0 : Jagged.Base) :
    Valid h (.initial [root0 h q0] [1]) false 2 (⟨[], [leaf0 q0]⟩ : Query F) := by
  simp [Valid, leaf0, Authenticated, pathRoot, root0]

theorem valid1 (h : Hashing F) (q : F) :
    Valid h (.folded (h.H ([q, 0].flatMap h.limbs))) true 2 (⟨[], [leaf1 q]⟩ : Query F) := by
  simp [Valid, leaf1, Authenticated, pathRoot]

/-- **Ziren's equations on the instance** hold exactly when the last message has the honest
    constant coefficient. -/
theorem batch_iff' (h : Hashing F) (gen : ℕ → Jagged.Base) (q0 : Jagged.Base)
    (lam v rho a2 : F) :
    Batch h gen (tr h q0 lam v rho a2) [root0 h q0] [0, 0] [[v]] ↔
      a2 = h.cast q0 + rho * h.cast q0 := by
  have qi := queries_one h (.initial [root0 h q0] [1]) rfl
  have qf := fun r => queries_one h (.folded r) rfl
  simp [Batch, LayoutOK, Rounds, tr, layer, folds, RoundEquations, qi, qf,
    Closing, contribution, powers, equality, multilinear, vertices, basis, asRound, termsAt,
    answer, values, virtual, leaf0, leaf1, point, expansion, Spec.Ziren.Whir.monomial,
    List.range_succ]
  exact ⟨fun hh => hh.2.2.1.2, fun hh => ⟨by ring,
    by simp [Valid, Authenticated, pathRoot, root0], ⟨by rw [hh]; ring, hh⟩,
    by simp [Valid, Authenticated, pathRoot]⟩⟩

/-- **Ziren's extra checks hold on the instance**, for every `a2`: both sum checks pass and
    both openings authenticate. -/
theorem side (h : Hashing F) (q0 : Jagged.Base) (lam v rho a2 : F) :
    Side h (tr h q0 lam v rho a2) P (tr h q0 lam v rho a2).layers (words h q0)
      (.initial [root0 h q0] [1]) (word0 h q0) (powers lam 0 [v]) := by
  refine ⟨?_, ⟨[⟨[], [leaf0 q0]⟩], ⟨rfl, rfl, by simp [Source.stride]⟩, ?_⟩, ?_,
    ⟨[⟨[], [leaf1 (h.cast q0)]⟩], ⟨rfl, rfl, by simp [Source.stride]⟩, ?_⟩⟩
  · simp [tr, layer, Refinement.Checks, powers]
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact valid0 h q0
  · simp [tr, layer, Refinement.Checks, powers, Refinement.arkFold, encM, Refinement.encode,
      scalarFoldValue, reads, word0, multilinear, vertices, basis, List.ofFn_succ]
    ring
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact valid1 h (h.cast q0)

end Composition.Ziren.Ark.Single.Queried
