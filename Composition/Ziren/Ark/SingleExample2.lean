module

public import Composition.Ziren.Ark.SingleExample

/-!
# An instance with a Merkle path and an out-of-domain sample

Two variables. The level has one fold, one out-of-domain sample at `[z]` and one query on a
domain of two points `{1, -1}`, opened at the index `[true]` with a Merkle path of one sibling.
The closing stage has one fold and one final query on a domain of one point. The committed
polynomial is the constant `q = h.cast q0`; the fold challenges and the point are zero, and the
generators are `-1`.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Logup Spec.Ziren.Whir Whir Whir.ACFY24 Interactive Interactive.Choreo
open Composition.Ziren.Ark.Interleaved Composition.Ziren.Ark.Eval

namespace Composition.Ziren.Ark.Single.Deep

variable {F : Type} [Field F]

/-- The domain of two points `{1, -1}`. -/
def D (h2 : (1 : F) ≠ -1) : Fin (2 ^ 1) ↪ F :=
  ⟨fun i => (-1) ^ (i : ℕ), fun a b hab => by
    have ha : (a : ℕ) < 2 := a.isLt
    have hb : (b : ℕ) < 2 := b.isLt
    apply Fin.ext
    have ha' : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega
    have hb' : (b : ℕ) = 0 ∨ (b : ℕ) = 1 := by omega
    simp only at hab
    rcases ha' with e | e <;> rcases hb' with e' | e' <;> rw [e, e'] at hab ⊢
    · exact absurd (by simpa using hab) h2
    · exact absurd (by simpa using hab.symm) h2⟩

/-- One level (one fold, one out-of-domain sample, one query on two points), then a closing
    stage with one fold and one query on one point. -/
def P (h2 : (1 : F) ≠ -1) : IParams F 1 (1 + 0) 1 :=
  .level (k := 1) (k' := 1) (c' := 0) (n := 1) (n' := 0) (D h2) ⟨1, 1⟩ (.close Tiny.D 1)

/-- The generators: `-1` at every size. -/
def gen : ℕ → Jagged.Base := fun _ => -1

/-- The opened leaf of the first word, with its sibling. -/
def leaf0 (h : Hashing F) (q0 : Jagged.Base) : Leaf F := ⟨[[q0, 0]], [], [h.H [q0, 0]]⟩

/-- The root of the first word: a tree of depth one over two equal leaves. -/
def root0 (h : Hashing F) (q0 : Jagged.Base) : Digest Jagged.Base :=
  pathRoot h.C [true] [h.H [q0, 0]] (h.H [q0, 0])

/-- The level: message, next root, the out-of-domain sample at `[z]` and one opening. -/
def layer (h : Hashing F) (q0 : Jagged.Base) (v rho z : F) : Whir.Layer F :=
  ⟨[⟨h.cast q0, 0, v - 2 * h.cast q0, 0⟩], h.H ([h.cast q0, 0].flatMap h.limbs), 0,
    [(h.cast q0, [z])], ⟨[[true]], [leaf0 h q0]⟩, rho⟩

/-- The claim after the level: the fold value, the out-of-domain answer and the query answer. -/
def sigma (h : Hashing F) (q0 : Jagged.Base) (rho : F) : F :=
  h.cast q0 + rho * h.cast q0 + rho ^ 2 * h.cast q0

/-- The honest value at `0` of the last message: the constant times the weight at `0`. -/
def a2h (h : Hashing F) (q0 : Jagged.Base) (rho z : F) : F :=
  h.cast q0 + rho * ((1 - z) * h.cast q0) + rho ^ 2 * h.cast q0

/-- The schedule; the honest `a2` is `a2h`. -/
def tr (h : Hashing F) (q0 : Jagged.Base) (lam v rho z a2 : F) : Schedule F :=
  ⟨lam, 0, [layer h q0 v rho z], [⟨a2, 0, sigma h q0 rho - 2 * a2, 0⟩],
    ⟨[[]], [Queried.leaf1 (h.cast q0)]⟩, 0, [h.cast q0]⟩

/-- The first word: the column `[q, 0]` at both positions. -/
def word0 (h : Hashing F) (q0 : Jagged.Base) : Fin (2 ^ 1) → Fin (2 ^ 1) → F :=
  fun _ => ![h.cast q0, 0]

/-- The words after the first. -/
def words (h : Hashing F) (h2 : (1 : F) ≠ -1) (q0 : Jagged.Base) : Words (P h2) :=
  (fun _ => ![h.cast q0, 0], PUnit.unit)

theorem cast_gen (h : Hashing F) (j : ℕ) : h.cast (gen j) = -1 := by simp [gen]

theorem shaped (h : Hashing F) (h2 : (1 : F) ≠ -1) (q0 : Jagged.Base) (lam v rho z a2 : F) :
    Shaped h gen (tr h q0 lam v rho z a2) (P h2) (tr h q0 lam v rho z a2).layers
      (tr h q0 lam v rho z a2).firstRate := by
  refine ⟨layer h q0 v rho z, [], rfl, rfl, rfl, by simp [layer], rfl, by simp [layer],
    fun i => by rw [cast_gen]; rfl, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [tr], fun i => by simp [Tiny.D]⟩

theorem binding (h : Hashing F) (h2 : (1 : F) ≠ -1) (q0 : Jagged.Base) (lam v rho z a2 : F) :
    Binding h (tr h q0 lam v rho z a2) (P h2) (tr h q0 lam v rho z a2).layers (words h h2 q0)
      (.initial [root0 h q0] [1]) (word0 h q0) := by
  refine ⟨?_, ?_⟩
  · intro qs hp _ q hq
    obtain rfl := Queried.packed_one _ rfl _ _ qs hp
    obtain rfl := List.mem_singleton.mp hq
    simp [values, virtual, leaf0, powers, word0, List.ofFn_succ, List.range_succ]
  · intro qs hp _ q hq
    obtain rfl := Queried.packed_one _ rfl _ _ qs hp
    obtain rfl := List.mem_singleton.mp hq
    simp [values, Queried.leaf1, words, List.ofFn_succ]

theorem valid0 (h : Hashing F) (q0 : Jagged.Base) :
    Valid h (.initial [root0 h q0] [1]) false 2 (⟨[true], [leaf0 h q0]⟩ : Query F) := by
  simp [Valid, leaf0, Authenticated, root0]

/-- **Ziren's equations on the instance** hold exactly for the honest last message. -/
theorem batch_iff' (h : Hashing F) (q0 : Jagged.Base) (lam v rho z a2 : F) :
    Batch h gen (tr h q0 lam v rho z a2) [root0 h q0] [0, 0] [[v]] ↔
      a2 = a2h h q0 rho z := by
  have qi := Queried.queries_one h (.initial [root0 h q0] [1]) rfl
  have qf := fun r => Queried.queries_one h (.folded r) rfl
  have v0 := valid0 h q0
  simp [Batch, LayoutOK, Rounds, tr, layer, folds, RoundEquations, qi, qf,
    Closing, contribution, powers, equality, multilinear, vertices, basis, asRound, termsAt,
    answer, values, virtual, leaf0, Queried.leaf1, point, expansion, Spec.Ziren.Whir.monomial,
    List.range_succ, cast_gen, Spec.Ziren.Whir.index, sigma, a2h]
  exact ⟨fun hh => by rw [hh.2.2.1.2]; ring, fun hh => ⟨by ring, by simpa [leaf0] using v0,
    ⟨by rw [hh]; ring, by rw [hh]; ring⟩, by simp [Valid, Authenticated, pathRoot]⟩⟩

/-- **Ziren's extra checks hold on the instance**, for every `a2`: both sum checks pass and
    both openings authenticate, the first through a Merkle path of one sibling. -/
theorem side (h : Hashing F) (h2 : (1 : F) ≠ -1) (q0 : Jagged.Base) (lam v rho z a2 : F) :
    Side h (tr h q0 lam v rho z a2) (P h2) (tr h q0 lam v rho z a2).layers (words h h2 q0)
      (.initial [root0 h q0] [1]) (word0 h q0) (powers lam 0 [v]) := by
  refine ⟨?_, ⟨[⟨[true], [leaf0 h q0]⟩], ⟨rfl, rfl, by simp [Source.stride]⟩, ?_⟩, ?_,
    ⟨[⟨[], [Queried.leaf1 (h.cast q0)]⟩], ⟨rfl, rfl, by simp [Source.stride]⟩, ?_⟩⟩
  · simp [tr, layer, Refinement.Checks, powers]
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact valid0 h q0
  · simp [tr, layer, Refinement.Checks, powers, Refinement.arkFold, encM, Refinement.encode,
      scalarFoldValue, reads, word0, multilinear, vertices, basis, List.ofFn_succ, sigma]
    ring
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact Queried.valid1 h (h.cast q0)

end Composition.Ziren.Ark.Single.Deep
