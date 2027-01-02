import Composition.Ziren.KeccakLayers.Sponge

/-! Claims about the layered sumchecks that prove the rounds of the Keccak worker chip. The
layer maps (`Projects/Ziren/ZkmCoreMachine/Hash/Layers.lean`) and the verifier
(`Composition/Ziren/KeccakLayers/Verifier.lean`) are reviewed hand models of the pinned
Rust. The model and its limits are in `Projects/Ziren/ZkmCoreMachine/Hash/README.md`. -/
open Composition.Ziren.Soundness Composition.Ziren.KeccakLayers Ziren.Hash Ziren.Hash.Layers
open Spec.Ziren.Core Lib.Memory Finset

namespace Formal

/-- On state bits `c` and flags one-hot at `i`, the twelve layer maps compute rounds `4 i`
to `4 i + 3` of the reviewed Keccak-f of `Keccak.lean`. -/
theorem keccak_layer_rounds {K : Type} [Field K] (c : Nat → Bool) {i : Nat} (hi : i < 6)
    (u : Nat → K) (hu : ∀ o < 1606, u o = enc1 c i o) :
    (∀ o < 1606, above 12 u o = enc1 (roundsB (4 * i) 4 c) i o) ∧
      bitsState (roundsB (4 * i) 4 c) = Keccak.rounds (4 * i) 4 (bitsState c) :=
  ⟨above_rounds c hi u hu 4 le_rfl, (rounds_bits _ _ _).symm⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open scoped Classical in
/-- From output limbs at the LogUp point that are not the limbs of the true first layer, the
layered verifier ends with true claims about the committed columns on at most
`20114·|F|^228` of the `|F|^229` challenge vectors, for every adaptive prover. -/
theorem keccak_layers_count (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F)
    (prover : List F → KMsg F) (start : kWrong C N ζ out .start) :
    #{r : Fin 229 → F | ∃ st, (kProto C N ζ out).run prover .start (seq r) 229 = some st ∧
      kAccept C st} ≤ 20114 * Fintype.card F ^ 228 :=
  layers_count C N ζ out prover start

open scoped Classical in
/-- The bad set of the layered verifier, where some step turns a false claim into a true
one, has at most `20114·|F|^228` of the `|F|^229` challenge vectors. -/
theorem keccak_layers_bad (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F)
    (prover : List F → KMsg F) :
    #{r : Fin 229 → F | LayersBad C N ζ out prover r} ≤ 20114 * Fintype.card F ^ 228 :=
  layers_bad_count C N ζ out prover

/-- Off the bad set, an accepting run of the layered verifier with true final claims starts
from output limbs that are the limbs of the true first layer at the LogUp point. -/
theorem keccak_layers_sound (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F)
    (prover : List F → KMsg F) (r : Fin 229 → F)
    (acc : ∃ st, (kProto C N ζ out).run prover .start (seq r) 229 = some st ∧ kAccept C st)
    (good : ¬ LayersBad C N ζ out prover r) :
    ∀ j < 100, out j = highScale N ζ * cubeExt 18 (fun y => limb (tab C 0 y) j) ζ :=
  layers_sound C N ζ out prover r acc good

omit [DecidableEq F] in
/-- Over the KoalaBear quintic extension `20114·|F|^228` is less than a `2^-140` fraction of
the challenge vectors. -/
theorem keccak_layers_quintic (card : Fintype.card F = 2130706433 ^ 5) (n : ℕ)
    (h : n ≤ 20114 * Fintype.card F ^ 228) : n * 2 ^ 140 < Fintype.card F ^ 229 :=
  layers_quintic card n h

open scoped Classical in
/-- The zerocheck with the Keccak slot accepts from a nonzero constraint extension, a false
GKR opening or a false slot claim on at most `(q+w+1+n+1605+60+4M)·|F|^(M+4)` of the
`|F|^(M+5)` challenge vectors, given a summand of the stated degrees with the true sum. -/
theorem keccak_slot_count (K : ZcK F)
    (deg60 : ∀ a b l g (y : Fin K.Z.M → Bool), ∃ p : Polynomial F, p.natDegree ≤ 60 ∧
      ∀ X, K.Ψ a b l g X (emb y) = p.eval X)
    (deg4 : ∀ a b l g r0 j, j < K.Z.M → ∀ w, ∃ p : Polynomial F, p.natDegree ≤ 4 ∧
      ∀ t, K.Ψ a b l g r0 (Function.update w j t) = p.eval t)
    (honest : ∀ a b l g (p : Polynomial F),
      (∀ X, p.eval X = ∑ y : Fin K.Z.M → Bool, K.Ψ a b l g X (emb y)) →
      K.Z.skipSum p = l * K.Z.truth a b l + slot g K.Ĉ)
    (prover : List F → List F) :
    #{r : Fin (K.Z.M + 5) → F | (zkProto K).Bad prover .alpha (K.Z.M + 5) r} ≤
      (K.Z.q + (K.Z.w + 1) + K.Z.n + 1605 + 60 + 4 * K.Z.M) * Fintype.card F ^ (K.Z.M + 4) :=
  zk_bad_count K deg60 deg4 honest prover

/-- Off its bad set an accepting zerocheck with the Keccak slot has true GKR openings, true
slot claims and vanishing constraint extensions. -/
theorem keccak_slot_sound (K : ZcK F) (prover : List F → List F) (r : Fin (K.Z.M + 5) → F)
    (acc : ∃ st, (zkProto K).run prover .alpha (seq r) (K.Z.M + 5) = some st ∧ zkAccept K st)
    (good : ¬ (zkProto K).Bad prover .alpha (K.Z.M + 5) r) :
    (∀ i, (∀ c, K.Z.Cz i c = 0) ∧ ∀ k, K.Z.Vz i k = K.Z.o i k) ∧ ∀ j < 1606, K.v j = K.Ĉ j :=
  zk_sound K prover r acc good

open scoped Classical in
/-- For a uniform LogUp point at most `18·|F|^17` of the `|F|^18` low coordinates are bad. -/
theorem keccak_zeta_count (C : (ℕ → Bool) → ℕ → F) :
    #{ζ : Fin 18 → F | ZetaBad C (seq ζ)} ≤ 18 * Fintype.card F ^ 17 :=
  zeta_count C

/-- **`Layered` from the layered verifier and the zerocheck.** With at most `2^18` worker
rows, challenges off the bad sets of both verifiers, a LogUp point off `ZetaBad`, and true
values of the zerocheck model that are the extensions of the committed worker table, every
worker row with flag `i` holds the limbs of rounds `4 i` to `4 i + 3` of its state bits. -/
theorem keccak_layered {s : Shard} (v : s.Valid) (ι : Base →+* F)
    (short : (s.rows .keccakSponge).length ≤ 2 ^ 18) {N : ℕ} (hN : 18 ≤ N) (ζ out : ℕ → F)
    (prover : List F → KMsg F) (r : Fin 229 → F) (p vals : ℕ → F)
    (run : (kProto (workerTable s ι 18) N ζ out).run prover .start (seq r) 229 = some (.done p vals))
    (good : ¬ LayersBad (workerTable s ι 18) N ζ out prover r)
    (point : ¬ ZetaBad (workerTable s ι 18) ζ)
    (K : ZcK F) (kc : Fin K.Z.n) (wide : 1706 ≤ K.Z.w)
    (claims : ∀ j < 1606, K.v j = vals j)
    (truthC : ∀ j < 1606, K.Ĉ j = cubeExt N (fun y => workerTable s ι N y j) (pad p))
    (limbs : ∀ j (hj : j < 100), out j = K.Z.o kc ⟨1606 + j, by omega⟩)
    (truthV : ∀ j (hj : j < 100),
      K.Z.Vz kc ⟨1606 + j, by omega⟩ = cubeExt N (fun y => workerTable s ι N y (1606 + j)) ζ)
    (proverZ : List F → List F) (rz : Fin (K.Z.M + 5) → F)
    (zacc : ∃ st, (zkProto K).run proverZ .alpha (seq rz) (K.Z.M + 5) = some st ∧ zkAccept K st)
    (zgood : ¬ (zkProto K).Bad proverZ .alpha (K.Z.M + 5) rz) : s.Layered :=
  layered_of_shard v ι short hN ζ out prover r p vals run good point K kc wide claims truthC limbs
    truthV proverZ rz zacc zgood

/-- **A KECCAK_SPONGE call with the layered verifier.** `keccak_sponge_call` with `Layered`
replaced by acceptance of the layered verifier off its bad set, a LogUp point off `ZetaBad`,
true openings of the output limbs at the LogUp point, true final claims at the verifier's
point and at most `2^18` worker rows. -/
theorem keccak_sponge_call_layers {s : Shard} (v : s.Valid) (b : s.Balanced) (ι : Base →+* F)
    (short : (s.rows .keccakSponge).length ≤ 2 ^ 18) {N : ℕ} (hN : 18 ≤ N) (ζ out : ℕ → F)
    (prover : List F → KMsg F) (r : Fin 229 → F)
    (acc : ∃ st, (kProto (workerTable s ι 18) N ζ out).run prover .start (seq r) 229 = some st ∧
      kAccept (workerTable s ι 18) st)
    (good : ¬ LayersBad (workerTable s ι 18) N ζ out prover r)
    (point : ¬ ZetaBad (workerTable s ι 18) ζ)
    (openings : ∀ j < 100, out j = cubeExt N (fun y => workerTable s ι N y (1606 + j)) ζ)
    (calls : s.OneCall) {xs : List (Access Base (List Base) Time)}
    {init final : List (Cell Base (List Base) Time)} (history : Consistent xs init final)
    (recorded : s.Recorded xs) {c : Row} (hc : c ∈ s.rows .keccakSpongeControl) (first : c 4 = 1)
    (clock : (c 1).val + 1 < 2130706433) :
    ∃ (n : Nat) (M : Nat → Nat), 0 < n ∧ (c 8).val + 144 * n ≤ 2130706432 ∧
      Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 9) 16) (36 * n) ∧
      (∀ i < 36 * n, Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 8) i) (M i)) ∧
      ∀ j < 16, Stored xs init (time (c 0).val ((c 1).val + 2)) (wordAddr (c 9) j)
        (Keccak.stateWord (Keccak.sponge ((List.range n).map fun k =>
          (List.range 36).map fun w => M (36 * k + w))) j) :=
  sponge_call_accepted v b ι short hN ζ out prover r acc good point openings calls history
    recorded hc first clock

end Formal
