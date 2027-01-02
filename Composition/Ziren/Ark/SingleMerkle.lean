module

public import Composition.Ziren.Ark.Single
public import Composition.Ziren.Soundness.Model

/-!
# Merkle binding from committed words, or a collision

`Single.Binding` says that every authenticated opening shows a column of the word that ArkLib's
verifier reads. Here it is reduced to the Merkle extraction lemma
`Soundness.merkle_extract`.

* `Committed` says that each word is committed under the root of its source at the sampled
  indices: for each sampled index there is an authenticated opening of the word's column.
* `binding_or_collision`: if the words are committed, then `Binding` holds or there is a
  collision of the leaf hash or of the compression function.

What stays idealized is `Committed`: that the words exist and open under the roots. In the
random-oracle model an extractor reads them from the prover's hash queries; that extractor and
the probability of a collision against an adaptive prover are not formalized here.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Logup Spec.Ziren.Whir Whir
open Composition.Ziren.Ark.Interleaved Composition.Ziren.Soundness

namespace Composition.Ziren.Ark.Single

variable {F : Type} [Field F]

/-- A collision of the leaf hash or of the compression function. -/
def Collision (h : Hashing F) : Prop :=
  (∃ u u', u ≠ u' ∧ h.H u = h.H u') ∨ ∃ x y x' y', (x, y) ≠ (x', y') ∧ h.C x y = h.C x' y'

/-- The limb encoding is injective and has a fixed length. -/
def LimbsInj (h : Hashing F) : Prop :=
  ∃ d, (∀ x, (h.limbs x).length = d) ∧ ∀ x y, h.limbs x = h.limbs y → x = y

theorem flatMap_limbs_inj (h : Hashing F) (hl : LimbsInj h) :
    ∀ a b : List F, a.length = b.length → a.flatMap h.limbs = b.flatMap h.limbs → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: a, y :: b, hlen, he => by
    obtain ⟨d, hd, hinj⟩ := hl
    simp only [List.flatMap_cons] at he
    obtain ⟨e1, e2⟩ := List.append_inj he (by rw [hd, hd])
    rw [hinj x y e1, flatMap_limbs_inj h ⟨d, hd, hinj⟩ a b (by simpa using hlen) e2]

omit [Field F] in
theorem flatten_inj {α : Type} (w : ℕ) : ∀ a b : List (List α), a.length = b.length →
    (∀ r ∈ a, r.length = w) → (∀ r ∈ b, r.length = w) → a.flatten = b.flatten → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | x :: a, y :: b, hlen, ha, hb, he => by
    simp only [List.flatten_cons] at he
    obtain ⟨e1, e2⟩ := List.append_inj he
      (by rw [ha x (by simp), hb y (by simp)])
    rw [e1, flatten_inj w a b (by simpa using hlen) (fun r hr => ha r (by simp [hr]))
      (fun r hr => hb r (by simp [hr])) e2]

/-- **The word is committed under the source at the given indices.** For a folded source, the
    column at each index opens under the root. For the first source, with one root, rows of the
    committed matrices open under the root and their combination by `x` is the column. -/
def CommittedAt (h : Hashing F) (x : F) (src : Source) (k n : ℕ)
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (idx : List (List Bool)) : Prop :=
  match src with
  | .folded root => ∀ b ∈ idx, ∃ path,
      Authenticated h.H h.C b path ((List.ofFn (o (posOf n b))).flatMap h.limbs) root
  | .initial roots counts => ∃ root count, roots = [root] ∧ counts = [count] ∧
      ∀ b ∈ idx, ∃ (rows : List (List Jagged.Base)) (path : List (Digest Jagged.Base)),
        rows.length = count ∧ (∀ r ∈ rows, r.length = 2 ^ k) ∧
        Authenticated h.H h.C b path rows.flatten root ∧
        virtual x (2 ^ k) (rows.map (List.map h.cast)) = List.ofFn (o (posOf n b))

/-- **Binding at one source, or a collision.** The first source needs the row widths, which
    Ziren checks when the source is not the last one. -/
theorem binds_or_collision (h : Hashing F) (hl : LimbsInj h) (x : F) (src : Source) (last : Bool)
    (k n : ℕ) (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (raw : Openings F)
    (hc : CommittedAt h x src k n o raw.indices)
    (hsrc : ∀ roots counts, src = .initial roots counts → last = false) :
    Binds h x src last k n o raw ∨ Collision h := by
  by_cases hcol : Collision h
  · exact Or.inr hcol
  refine Or.inl fun qs hp hv q hq => ?_
  have hb : q.bits ∈ raw.indices := by rw [← hp.1]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
  cases src with
  | folded root =>
    obtain ⟨path, ha⟩ := hc q.bits hb
    obtain ⟨leaf, hle, hlen, hau⟩ := hv q hq
    have he : leaf.values.flatMap h.limbs = (List.ofFn (o (posOf n q.bits))).flatMap h.limbs := by
      by_contra ne
      exact hcol (merkle_extract h.H h.C q.bits _ _ _ _ root hau ha ne)
    show q.leaves.flatMap Leaf.values = _
    rw [hle, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact flatMap_limbs_inj h hl _ _ (by simp [hlen]) he
  | initial roots counts =>
    obtain ⟨root, count, rfl, rfl, hc⟩ := hc
    obtain ⟨rows, path, hr1, hr2, ha, hval⟩ := hc q.bits hb
    obtain ⟨-, hle, hall⟩ := hv q hq
    obtain ⟨leaf, hle⟩ : ∃ leaf, q.leaves = [leaf] := by
      match q.leaves, hle with
      | [leaf], _ => exact ⟨leaf, rfl⟩
    obtain ⟨g1, g2, g3⟩ := hall ((root, count), leaf) (by simp [hle])
    have he : leaf.rows.flatten = rows.flatten := by
      by_contra ne
      exact hcol (merkle_extract h.H h.C q.bits _ _ _ _ root g3 ha ne)
    have hrows : leaf.rows = rows :=
      flatten_inj (2 ^ k) _ _ (g1.trans hr1.symm) (g2 (hsrc _ _ rfl)) hr2 he
    show virtual x (2 ^ k) ((q.leaves.flatMap Leaf.rows).map (List.map h.cast)) = _
    rw [hle, List.flatMap_cons, List.flatMap_nil, List.append_nil, hrows, hval]

/-- **The words of the run are committed** under the roots of their sources, at the sampled
    indices. -/
def Committed (h : Hashing F) (tr : Schedule F) : {k c n : ℕ} → (P : IParams F k c n) →
    List (Whir.Layer F) → Words P → Source → (Fin (2 ^ n) → Fin (2 ^ k) → F) → Prop
  | k, _, n, .close _ _, _, _, src, o => CommittedAt h tr.lambda src k n o tr.openings.indices
  | _, _, _, @IParams.level _ _ k _ _ n _ _ _ rest, ls, w, src, o =>
    CommittedAt h tr.lambda src k n o (ls.headD emptyLayer).openings.indices ∧
    Committed h tr rest ls.tail w.2 (.folded (ls.headD emptyLayer).nextRoot) w.1

/-- The parameters have at least one level. -/
def HasLevel : {k c n : ℕ} → IParams F k c n → Prop
  | _, _, _, .close _ _ => False
  | _, _, _, .level _ _ _ => True

/-- **Merkle binding for the run, or a collision.** If the words are committed under the roots,
    the limb encoding is injective, and the first source is not opened by the closing stage,
    then `Binding` holds or the hash or the compression function has a collision. -/
theorem binding_or_collision (h : Hashing F) (hl : LimbsInj h) (tr : Schedule F) :
    ∀ {k c n : ℕ} (P : IParams F k c n) (ls : List (Whir.Layer F)) (w : Words P) (src : Source)
      (o : Fin (2 ^ n) → Fin (2 ^ k) → F),
      Committed h tr P ls w src o → (∀ roots counts, src = .initial roots counts → HasLevel P) →
      Binding h tr P ls w src o ∨ Collision h
  | k, c, n, .close D t, ls, w, src, o, hc, hsrc =>
    binds_or_collision h hl tr.lambda src true k n o tr.openings hc
      (fun roots counts e => (hsrc roots counts e).elim)
  | _, _, _, @IParams.level _ _ k k' c' n n' D p rest, ls, w, src, o, hc, _ => by
    rcases binds_or_collision h hl tr.lambda src false k n o (ls.headD emptyLayer).openings hc.1
      (fun _ _ _ => rfl) with h1 | h1
    · rcases binding_or_collision h hl tr rest ls.tail w.2 _ w.1 hc.2
        (fun _ _ e => by cases e) with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h2
    · exact Or.inr h1

end Composition.Ziren.Ark.Single
