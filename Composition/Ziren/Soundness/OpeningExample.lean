module

public import Composition.Ziren.Soundness.ShardOpening

/-!
# The premises of `shard_pcs_count` hold together

Over the KoalaBear field, for every LogUp-GKR and zerocheck prover: one chip with one constraint
and one column, no zerocheck rounds after the skip, one jagged column of height one, one stripe
of two entries, no stacked samples, and a WHIR predicate that accepts exactly the true stripe
values, so that `Bp = 0`. The committed column and the claimed opening are `1`. The summand and
the constraint are zero, so the example says nothing about constraints; it shows only that the
premises are not contradictory. It does not exhibit a challenge on which the verifier accepts.
-/

@[expose] public section
open Finset

namespace Composition.Ziren.Soundness.OpeningExample
open Composition.Ziren.Soundness Spec.Ziren Spec.Ziren.Jagged

abbrev F := Base

/-- One chip, one constraint, one column, zerocheck summand zero. -/
noncomputable def shard (k R : ℕ) (L : Table F) : Shard F where
  n := 1
  q := 1
  w := 1
  M := 0
  ω := 0
  Ctab := fun _ _ _ => 0
  Vz := fun _ _ _ => 0
  Ψ := fun _ _ _ _ _ _ => 0
  recon := fun z _ => (cubeExt (k + R) (fun y => (L y).1) z, cubeExt (k + R) (fun y => (L y).2) z)

def Φ : Recompute F 1 1 := fun _ _ _ _ _ _ _ => 0

def fin {K : ℕ} : SChal F K 0 → Fin 1 → Fin 1 → F := fun _ _ _ => 1

def rows : F → (ℕ → F) → List F := fun _ _ => [0, 0, 0, 0]

def bits : List (List Bool) := [[false], [true]]

def cols {K : ℕ} : SChal F K 0 → List (Columns F) := fun _ => [⟨[1], 0⟩]

def prover : Prover 0 1 1 F := ⟨fun _ _ _ _ => [], fun _ _ _ _ => [], fun _ _ => 0⟩

def red : JChal F 0 1 1 → Reduction F := fun c =>
  ⟨List.ofFn c.1, ⟨0, 0, [], List.ofFn fun i => ⟨[], c.2.1 i⟩⟩,
    ⟨0, 0, [], List.ofFn fun i => ⟨[], c.2.2 i⟩⟩, 0⟩

def U : ℕ → ℕ → F := fun j i => if j = 0 ∧ i = 0 then 1 else 0

def col : ℕ → ℕ → F := fun j r => if j = 0 ∧ r = 0 then 1 else 0

def stk {K : ℕ} : SChal F K 0 → JChal F 0 1 1 → (Fin 0 → F) → Stack F :=
  fun _ _ e => ⟨1, [[0]], List.ofFn e⟩

/-- The ideal WHIR predicate: it accepts exactly the evaluations of the committed stripe. -/
def ob {K : ℕ} : SChal F K 0 → JChal F 0 1 1 × (Fin 0 → F) → Unit → OpenBatches F :=
  fun _ _ _ _ pt bv => bv.flatten = stripeValues 1 U pt

theorem cubeExt_zero (m : ℕ) (z : ℕ → F) : cubeExt m (fun _ => (0 : F)) z = 0 := by
  simp [cubeExt]

open scoped Classical in
/-- **The example.** Every premise of `shard_pcs_count` for this data, with `κ = 0`, `m = n = 1`,
    no stacked samples, one WHIR challenge value, stripes of height `2 ^ 1` and the column layout
    `idx = 0`. The premises `hk` and `hR` are the positivity of `k` and `R`. -/
theorem premises (k R K : ℕ) (L : Table F) :
    (0 < 1) ∧
    (∀ z, (shard k R L).recon z ((shard k R L).Vz z) =
      (cubeExt (k + R) (fun y => (L y).1) z, cubeExt (k + R) (fun y => (L y).2) z)) ∧
    (∀ z a b l (y : Fin (shard k R L).M → Bool), ∃ p : Polynomial F, p.natDegree ≤ 60 ∧
      ∀ X, (shard k R L).Ψ z a b l X (emb y) = p.eval X) ∧
    (∀ z a b l r0 j, j < (shard k R L).M → ∀ w, ∃ p : Polynomial F, p.natDegree ≤ 4 ∧
      ∀ t, (shard k R L).Ψ z a b l r0 (Function.update w j t) = p.eval t) ∧
    (∀ z o a b l (p : Polynomial F),
      (∀ X, p.eval X = ∑ y : Fin (shard k R L).M → Bool, (shard k R L).Ψ z a b l X (emb y)) →
      ((shard k R L).zc k R z o).skipSum p = ((shard k R L).zc k R z o).truth a b l) ∧
    (∀ (x : SChal F K 0) (_ _ : Fin 1), 0 < (entries (cols x)).length) ∧
    (∀ (x : SChal F K 0) (i j : Fin 1), (entries (cols x)).getD 0 0 = fin x i j) ∧
    (∀ (x : SChal F K 0) r0 w,
      Geometry (rows r0 w).reverse (fun k => bits.getD k []) (entries (cols x)).length 1 1) ∧
    prover.Fair ∧ Transcript prover red ∧
    (∀ x : SChal F K 0, StackShape 1 (stk x)) ∧
    PcsSound (fun i : SChal F K 0 × (JChal F 0 1 1 × (Fin 0 → F)) => ob i.1 i.2) [] 1 U 0 ∧
    (∀ x : SChal F K 0, Stacks (fun k => bits.getD k []) (entries (cols x)).length (dense 1 1 U) col) ∧
    (∀ z al be la r0 w, Φ z al be la r0 w (fun _ _ =>
      ∑ r ∈ range (bitsVal (bits.getD (0 + 1) []) - bitsVal (bits.getD 0 [])),
        rowWeight 0 (rows r0 w).reverse r * col 0 r) = (shard k R L).Ψ z al be la r0 w) := by
  refine ⟨by decide, fun _ => rfl, fun _ _ _ _ _ => ⟨0, by simp, fun _ => by simp [shard]⟩,
    fun _ _ _ _ _ j hj => absurd hj (by simp [shard]), fun z o a b l p hp => ?honest,
    fun _ _ _ => by simp [cols, entries], fun _ _ _ => by simp [cols, entries, fin],
    fun _ _ _ => ?geo, ?fair, ?tr, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?pcs,
    fun _ => ?layout, fun _ _ _ _ _ _ => rfl⟩
  case honest =>
    have h0 : ∀ X, p.eval X = 0 := fun X => by simpa [shard] using hp X
    simp [Zc.skipSum, Zc.truth, Zc.P, Shard.zc, shard, openBatch, h0, cubeExt_zero]
  case geo =>
    exact { row := by simp [rows]
            len := fun k hk => by
              rcases Nat.lt_or_ge k 1 with h | h
              · obtain rfl : k = 0 := by omega
                rfl
              · obtain rfl : k = 1 := by simp [cols, entries] at hk; omega
                rfl
            bits := by simp [rows]
            order := fun k hk => by
              obtain rfl : k = 0 := by simpa [cols, entries] using hk
              decide
            height := fun k hk => by
              obtain rfl : k = 0 := by simpa [cols, entries] using hk
              simp [rows, bits, bitsVal]
            fits := fun k hk => by
              obtain rfl : k = 0 := by simpa [cols, entries] using hk
              decide }
  case fair =>
    exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => by simp [prover],
      fun _ _ _ _ _ => rfl, fun _ _ _ _ => by simp [prover]⟩
  case tr =>
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  case pcs =>
    intro i pt bv
    have : badPcs ((fun i : SChal F K 0 × (JChal F 0 1 1 × (Fin 0 → F)) => ob i.1 i.2) i) [] 1 U
        pt bv = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => (mem_badPcs.mp h).2 (mem_badPcs.mp h).1
    rw [this]; simp
  case layout =>
    intro j hj r hr
    obtain rfl : j = 0 := by simpa [cols, entries] using hj
    obtain rfl : r = 0 := by
      have : r < 1 := by simpa [bits, bitsVal] using hr
      omega
    simp [dense, U, col, bits, bitsVal]

open scoped Classical in
/-- The premises are exactly the arguments `shard_pcs_count` takes for this data. -/
example (k R K : ℕ) (hk : 0 < k) (hR : 0 < R) (T L : Table F) (proverG : List F → Msg F)
    (opening : (Fin K → F) → Fin 1 → Fin 1 → F) (proverZ : (Fin K → F) → List F → List F) :
    True := by
  obtain ⟨hn, recon, deg60, deg4, honest, idx_lt, claims, geo, fair, tr, shape, pcs, layout,
    summand⟩ := premises k R K L
  have := shard_pcs_count (κ := 0) (m := 1) (n := 1) (k' := 0) (W := Unit) hn (shard k R L) k R K
    hk hR T L proverG opening proverZ recon deg60 deg4 honest Φ fin (RingHom.id F) false 0 [] rows
    cols bits (fun _ _ => 0) idx_lt claims geo (fun _ => prover) (fun _ => fair) (fun _ => red)
    (fun _ => tr) 1 1 U stk shape ob 0 pcs col layout summand
  trivial

end Composition.Ziren.Soundness.OpeningExample
