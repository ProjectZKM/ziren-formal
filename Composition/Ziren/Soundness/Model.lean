module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Query

/-!
# An idealized model for the transcript, the Merkle tree and grinding

This is a simplified version of leanPCS's random-permutation game (`formal/Security/Rpm.lean`).
Here the permutation of `Spec/Duplex.lean` is a uniformly random **function** from states to
states. A state is a rate part `R` (8 lanes) and a capacity part `K` (8 lanes). The output on a
query `x` is `(ρ x, σ x)` for independent uniform `ρ : X → R` and `σ : X → K`. The adversary's
queries are a fixed finite set `T`. The file proves:

* `squeeze_uniform`: the rate part of the output on any input, which is a squeezed challenge, takes
  each value for exactly a `1 / |R|` fraction of `ρ`, whatever `σ` is.
* `capacity_collision`: some two distinct queries of `T` collide in the capacity for at most
  `choose |T| 2 · |K| ^ (|X| - 1)` capacity functions, a probability of `choose |T| 2 / |K|`.
* `merkle_extract`: two different leaves authenticated at one index against one root give a
  collision of the leaf hash or of the compression function. This part is deterministic and
  holds for every hash.
* `grind_count`: for a fixed prefix and `Q` tried nonces, a uniform `bits`-bit grind passes on at
  most a `Q / 2 ^ bits` fraction of hash functions.

How this differs from the full state-restoration game:
1. It uses a random function, not a permutation with inverse queries. The switching lemma would
   add about `Q² / (2 |R × K|)`.
2. The query set `T` is fixed in advance, not adaptive.
3. The chain lemma is stated per query (uniformity of a fresh output and the collision event).
   It is not stated as conditional uniformity given an adaptively built transcript.
4. Merkle and grinding collisions are bounded for fixed query sets in the same way.

Over KoalaBear, `|K| = p ^ 8 > 2 ^ 247`, so the capacity collision costs about
`Q² / 2 ^ 248`.
-/

@[expose] public section
open Finset

namespace Composition.Ziren.Soundness

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A fixed input of a uniform function takes each value on exactly `|Y| ^ (|X| - 1)` functions. -/
theorem squeeze_uniform (x : X) (v : Y) :
    #{ρ : X → Y | ρ x = v} = Fintype.card Y ^ (Fintype.card X - 1) := by
  have := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset Y) x (mem_univ v)
  simpa [Fintype.piFinset_univ] using this

/-- Two distinct fixed inputs collide on at most `|Y| ^ (|X| - 1)` functions. -/
theorem pair_collision [Nonempty Y] {a b : X} (ne : a ≠ b) :
    #{σ : X → Y | σ a = σ b} ≤ Fintype.card Y ^ (Fintype.card X - 1) := by
  obtain ⟨c⟩ := ‹Nonempty Y›
  rw [← squeeze_uniform a c]
  apply card_le_card_of_injOn (fun σ => Function.update σ a c)
  · intro σ _; simp
  · intro σ hσ τ hτ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ hτ
    funext j
    by_cases hj : j = a
    · subst hj; rw [hσ, hτ]
      have := congrFun h b; simpa [Function.update_of_ne ne.symm] using this
    · have := congrFun h j; simpa [Function.update_of_ne hj] using this

/-- **Capacity collisions.** Some two distinct inputs of `T` collide for at most
    `choose |T| 2 · |Y| ^ (|X| - 1)` functions. -/
theorem capacity_collision [Nonempty Y] (T : Finset X) :
    #{σ : X → Y | ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ σ a = σ b} ≤
      (#T).choose 2 * Fintype.card Y ^ (Fintype.card X - 1) := by
  have sub : (univ.filter fun σ : X → Y => ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ σ a = σ b) ⊆
      (powersetCard 2 T).biUnion fun t => univ.filter fun σ : X → Y =>
        ∀ a ∈ t, ∀ b ∈ t, σ a = σ b := by
    intro σ hσ
    obtain ⟨a, ha, b, hb, ab, h⟩ := (mem_filter.mp hσ).2
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    refine ⟨{a, b}, ⟨by simp [insert_subset_iff, ha, hb], card_pair ab⟩, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) <;> simp [h]
  calc _ ≤ _ := card_le_card sub
    _ ≤ ∑ t ∈ powersetCard 2 T, #{σ : X → Y | ∀ a ∈ t, ∀ b ∈ t, σ a = σ b} := card_biUnion_le
    _ ≤ ∑ _t ∈ powersetCard 2 T, Fintype.card Y ^ (Fintype.card X - 1) := by
      gcongr with t ht
      obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
      exact (card_le_card fun σ hσ => by
        simp only [mem_filter, mem_univ, true_and] at hσ ⊢
        exact hσ a (by simp) b (by simp)).trans (pair_collision ab)
    _ = _ := by rw [sum_const, card_powersetCard, smul_eq_mul]

/-- **Grinding.** For `Q` fixed nonces `W` of a fixed prefix, a hash `g` into `Fin (2 ^ k)`
    passes the grind `g w < 2 ^ (k - bits)` for some nonce on at most
    `#W · 2 ^ (k - bits) · (2 ^ k) ^ (|X| - 1)` functions, a fraction `#W / 2 ^ bits`. -/
theorem grind_count (k bits : Nat) (W : Finset X) :
    #{g : X → Fin (2 ^ k) | ∃ w ∈ W, (g w).val < 2 ^ (k - bits)} ≤
      #W * (2 ^ (k - bits) * (2 ^ k) ^ (Fintype.card X - 1)) := by
  have sub : (univ.filter fun g : X → Fin (2 ^ k) => ∃ w ∈ W, (g w).val < 2 ^ (k - bits)) ⊆
      W.biUnion fun w => (univ.filter fun v : Fin (2 ^ k) => v.val < 2 ^ (k - bits)).biUnion
        fun v => univ.filter fun g : X → Fin (2 ^ k) => g w = v := by
    intro g hg
    obtain ⟨w, hw, h⟩ := (mem_filter.mp hg).2
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨w, hw, g w, h, rfl⟩
  have small : #(univ.filter fun v : Fin (2 ^ k) => v.val < 2 ^ (k - bits)) ≤ 2 ^ (k - bits) := by
    calc _ ≤ #(range (2 ^ (k - bits))) :=
          card_le_card_of_injOn (fun v => v.val)
            (fun v hv => by simpa using (mem_filter.mp hv).2) (fun a _ b _ h => Fin.ext h)
      _ = _ := card_range _
  calc _ ≤ _ := card_le_card sub
    _ ≤ ∑ w ∈ W, ∑ v ∈ univ.filter (fun v : Fin (2 ^ k) => v.val < 2 ^ (k - bits)),
          #{g : X → Fin (2 ^ k) | g w = v} :=
        card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
    _ = ∑ _w ∈ W, #(univ.filter fun v : Fin (2 ^ k) => v.val < 2 ^ (k - bits)) *
          (2 ^ k) ^ (Fintype.card X - 1) := by
        refine sum_congr rfl fun w _ => ?_
        rw [sum_congr rfl fun v _ => squeeze_uniform w v, sum_const, smul_eq_mul, Fintype.card_fin]
    _ ≤ ∑ _w ∈ W, 2 ^ (k - bits) * (2 ^ k) ^ (Fintype.card X - 1) := by gcongr
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- **Over KoalaBear capacity** (`8` lanes, `|K| = p ^ 8`): capacity collisions among `T` cost
    at least 247 bits per pair. -/
theorem capacity_collision_koalabear [Nonempty X] [Nonempty Y]
    (card : Fintype.card Y = 2130706433 ^ 8) (T : Finset X) :
    #{σ : X → Y | ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ σ a = σ b} * 2 ^ 247 ≤
      (#T).choose 2 * Fintype.card Y ^ Fintype.card X := by
  have h := capacity_collision (Y := Y) T
  have big : 2 ^ 247 ≤ Fintype.card Y := by rw [card]; decide
  have hX : 0 < Fintype.card X := Fintype.card_pos
  calc _ ≤ (#T).choose 2 * Fintype.card Y ^ (Fintype.card X - 1) * 2 ^ 247 :=
        Nat.mul_le_mul_right _ h
    _ ≤ (#T).choose 2 * Fintype.card Y ^ (Fintype.card X - 1) * Fintype.card Y :=
        Nat.mul_le_mul_left _ big
    _ = _ := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hX]

/-! ## Merkle extraction -/

open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged

theorem foldr_parent_collision (C : CompressPair Base) :
    ∀ (zs zs' : List (Bool × Digest Base)) (a a' : Digest Base),
      zs.map Prod.fst = zs'.map Prod.fst →
      zs.foldr (parent C) a = zs'.foldr (parent C) a' →
      a = a' ∨ ∃ x y x' y', (x, y) ≠ (x', y') ∧ C x y = C x' y'
  | [], [], a, a', _, h => Or.inl h
  | [], _ :: _, _, _, hm, _ => by simp at hm
  | _ :: _, [], _, _, hm, _ => by simp at hm
  | (b, s) :: zs, (b', s') :: zs', a, a', hm, h => by
    simp only [List.map_cons, List.cons.injEq] at hm
    obtain ⟨rfl, hm⟩ := hm
    simp only [List.foldr_cons, parent] at h
    set u := zs.foldr (parent C) a
    set u' := zs'.foldr (parent C) a'
    by_cases hu : u = u' ∧ s = s'
    · obtain ⟨hu, -⟩ := hu
      exact foldr_parent_collision C zs zs' a a' hm hu
    · right
      cases b
      · exact ⟨u, s, u', s', fun e => hu (by simp_all), by simpa using h⟩
      · exact ⟨s, u, s', u', fun e => hu (by simp_all), by simpa using h⟩

/-- **Merkle extraction.** Two different leaves authenticated at the same index against the
    same root give a collision of the leaf hash or of the compression function. -/
theorem merkle_extract (H : HashWords Base) (C : CompressPair Base) (bits : List Bool)
    (path path' : List (Digest Base)) (w w' : List Base) (root : Digest Base)
    (h : Authenticated H C bits path w root) (h' : Authenticated H C bits path' w' root)
    (ne : w ≠ w') :
    (∃ u u', u ≠ u' ∧ H u = H u') ∨ ∃ x y x' y', (x, y) ≠ (x', y') ∧ C x y = C x' y' := by
  have hm : ((bits.zip path).reverse).map Prod.fst = ((bits.zip path').reverse).map Prod.fst := by
    rw [List.map_reverse, List.map_reverse, List.map_fst_zip (by have := h.1; omega),
      List.map_fst_zip (by have := h'.1; omega)]
  rcases foldr_parent_collision C _ _ _ _ hm (h.2.trans h'.2.symm) with e | e
  · exact Or.inl ⟨w, w', ne, e⟩
  · exact Or.inr e

/-! ## Cases -/

/-- The collision bound is attained: two inputs of `Fin 2` into `Bool` collide on two of the four
    functions, the bound `|Y| ^ (|X| - 1) = 2`. -/
example : #{σ : Fin 2 → Bool | σ 0 = σ 1} = 2 := by decide

/-- A constant compression function makes every pair of roots collide, so `merkle_extract` really
    needs a collision of `C` or `H` and not more. -/
example : (fun _ _ => (0 : Digest Base) : CompressPair Base) 0 1 =
    (fun _ _ => (0 : Digest Base) : CompressPair Base) 1 0 := rfl

end Composition.Ziren.Soundness
