import Composition.Ziren.KeccakLayers.Binding
import Projects.Ziren.ZkmCoreMachine.Hash.LayerRounds
import Projects.Ziren.ZkmCoreMachine.Hash.SpongeCall

/-! # `Layered` from the layered verifier

The rows of the worker chip in a `Shard` are the committed trace of the chip: row `n` at the
Boolean point whose coordinate `k` is bit `k` of `n` (`rowIndex`), and zero past the last
row (`workerTable`). This is the order in which the LogUp-GKR point, the layers and the
zerocheck slot read the rows: all three use the point with coordinate `k` for row bit `k`
(`Points are LSB first` in `keccak_layers/mod.rs`, the reversed anchors of the zerocheck,
`docs/shard-verifier.md`).

`layered_of_accept` derives `Layered` from

* acceptance of the layered verifier, with final values that are the extensions of the
  state-bit and flag columns at its point (what the zerocheck slot binds, `zk_sound`),
* challenges outside `LayersBad` and a LogUp point outside `ZetaBad`,
* LogUp openings of the output limbs that are the extensions of the output columns at the
  LogUp point over the whole row cube (what the zerocheck binds, `zk_sound`),
* at most `2^18` rows, which the shard verifier checks.

`keccak_sponge_call_layers` is `sponge_call` with these premises in place of `Layered`. -/
namespace Composition.Ziren.KeccakLayers
open Composition.Ziren.Soundness Ziren.Hash Ziren.Hash.Layers Finset Spec.Ziren.Core
open Lib.Memory Proofs.Ziren.ZkmRecursionCore.Hash

variable {F : Type} [Field F]

/-! ## The committed table -/

/-- The row at a Boolean point of `n` coordinates, low bit first. -/
def rowIndex (n : ℕ) (y : ℕ → Bool) : ℕ := ∑ k ∈ range n, 2 ^ k * (y k).toNat

/-- The committed columns of the worker chip over `n` row variables, in `F`. -/
def workerTable (s : Shard) (ι : Base →+* F) (n : ℕ) (y : ℕ → Bool) (i : ℕ) : F :=
  ι (((s.rows .keccakSponge).getD (rowIndex n y) fun _ => 0) i)

theorem ext_snoc_false {m : ℕ} (y : Fin m → Bool) :
    ext (Fin.snoc y false : Fin (m + 1) → Bool) = ext y := by
  funext k
  simp only [Soundness.ext]
  by_cases hk : k < m
  · rw [dif_pos (by omega), dif_pos hk]
    exact Fin.snoc_castSucc (α := fun _ => Bool) false y ⟨k, hk⟩
  · rw [dif_neg hk]
    by_cases hk' : k < m + 1
    · rw [dif_pos hk']
      have : (⟨k, hk'⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
      rw [this, Fin.snoc_last]
    · rw [dif_neg hk']

theorem ext_snoc_true {m : ℕ} (y : Fin m → Bool) :
    ext (Fin.snoc y true : Fin (m + 1) → Bool) m = true := by
  simp only [Soundness.ext, show m < m + 1 by omega, dite_true]
  exact Fin.snoc_last (α := fun _ => Bool) true y

theorem emb_snoc {m : ℕ} (y : Fin m → Bool) (b : Bool) (k : ℕ) :
    (emb (Fin.snoc y b : Fin (m + 1) → Bool) : ℕ → F) k =
      if k < m then emb y k else if k = m then Soundness.bit b else 0 := by
  by_cases hk : k < m
  · simp only [emb, show k < m + 1 by omega, hk, dite_true, if_true]
    rw [show (⟨k, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨k, hk⟩ from rfl,
      Fin.snoc_castSucc (α := fun _ => Bool)]
  · by_cases hk' : k = m
    · subst hk'
      simp only [emb, show k < k + 1 by omega, lt_irrefl, dite_true, if_false, if_true]
      rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from rfl, Fin.snoc_last (α := fun _ => Bool)]
    · simp only [emb, show ¬ k < m + 1 by omega, hk, hk', dite_false, if_false]

theorem eqF_snoc {m : ℕ} (y : Fin m → Bool) (b : Bool) (z : ℕ → F) :
    eqF (m + 1) (emb (Fin.snoc y b : Fin (m + 1) → Bool)) z =
      eqF m (emb y) z * ((1 - Soundness.bit b) * (1 - z m) + Soundness.bit b * z m) := by
  rw [eqF, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.coe_castSucc, emb_snoc, if_pos i.2]
  · rw [Fin.val_last, emb_snoc, if_neg (lt_irrefl m), if_pos rfl]

/-- Splitting off the last coordinate. -/
theorem cubeExt_last (m : ℕ) (f g : (ℕ → Bool) → F) (z : ℕ → F)
    (h0 : ∀ y : Fin m → Bool, f (ext (Fin.snoc y false : Fin (m + 1) → Bool)) = g (ext y))
    (h1 : ∀ y : Fin m → Bool, f (ext (Fin.snoc y true : Fin (m + 1) → Bool)) = 0) :
    cubeExt (m + 1) f z = (1 - z m) * cubeExt m g z := by
  rw [cubeExt, ← Fintype.sum_equiv (Fin.snocEquiv fun _ => Bool)
    (fun q => eqF (m + 1) (emb (Fin.snoc q.2 q.1 : Fin (m + 1) → Bool)) z *
      f (ext (Fin.snoc q.2 q.1 : Fin (m + 1) → Bool))) _ (fun q => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [eqF_snoc, h0, h1, mul_zero, sum_const_zero, zero_add, cubeExt, mul_sum, Soundness.bit]
  refine sum_congr rfl fun y _ => ?_
  simp
  ring

theorem rowIndex_succ (n : ℕ) (y : ℕ → Bool) :
    rowIndex (n + 1) y = rowIndex n y + 2 ^ n * (y n).toNat := by
  simp [rowIndex, sum_range_succ]

/-- The extension over the whole cube is the extension over the 18 row variables times the
weight of the low rows. -/
theorem cubeExt_pad (s : Shard) (ι : Base →+* F) (short : (s.rows .keccakSponge).length ≤ 2 ^ 18)
    (i : ℕ) (z : ℕ → F) : ∀ N, 18 ≤ N →
    cubeExt N (fun y => workerTable s ι N y i) z =
      highScale N z * cubeExt 18 (fun y => workerTable s ι 18 y i) z := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp [highScale]
  | succ N hN ih =>
    rw [cubeExt_last N _ (fun y => workerTable s ι N y i) z, ih]
    · simp only [highScale]
      rw [prod_Ico_succ_top hN]
      ring
    · intro y
      simp only [workerTable, ext_snoc_false, rowIndex_succ]
      simp [Soundness.ext, show ¬ N < N by omega]
    · intro y
      simp only [workerTable, rowIndex_succ, ext_snoc_true]
      have : 2 ^ 18 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      simp

theorem rowIndex_bits {n : ℕ} (hn : n < 2 ^ 18) :
    rowIndex 18 (ext (fun k : Fin 18 => n.testBit k)) = n := by
  have : bitsNat (fun k => n.testBit k) 18 = n := Nat.eq_of_testBit_eq fun z => by
    rw [testBit_bitsNat]
    by_cases hz : z < 18
    · simp [hz]
    · simp only [hz, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hn
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  conv_rhs => rw [← this]
  rw [bitsNat_sum, rowIndex]
  refine sum_congr rfl fun k hk => ?_
  simp [Soundness.ext, mem_range.mp hk]

/-! ## The bad LogUp points -/

/-- The difference between an output limb of a row and the limb of the first layer's
outputs there. -/
def D (C : (ℕ → Bool) → ℕ → F) (j : ℕ) (y : ℕ → Bool) : F := C y (1606 + j) - limb (tab C 0 y) j

/-- The LogUp point is bad when some row has a wrong limb and yet every difference has a
zero extension there. -/
def ZetaBad (C : (ℕ → Bool) → ℕ → F) (ζ : ℕ → F) : Prop :=
  (∃ j < 100, ∃ y : Fin 18 → Bool, D C j (ext y) ≠ 0) ∧ ∀ j < 100, cubeExt 18 (D C j) ζ = 0

open scoped Classical in
/-- For a uniform point, at most `18 · |F| ^ 17` of the `|F| ^ 18` low coordinates are bad. -/
theorem zeta_count [Fintype F] [DecidableEq F] (C : (ℕ → Bool) → ℕ → F) :
    #{ζ : Fin 18 → F | ZetaBad C (seq ζ)} ≤ 18 * Fintype.card F ^ 17 := by
  by_cases h : ∃ j < 100, ∃ y : Fin 18 → Bool, D C j (ext y) ≠ 0
  · obtain ⟨j, hj, y, hy⟩ := h
    exact (card_le_card fun ζ hζ => by
      simp only [mem_filter, mem_univ, true_and] at hζ ⊢; exact hζ.2 j hj).trans
      (constraint_point_count 18 (D C j) y hy)
  · have : (univ.filter fun ζ : Fin 18 → F => ZetaBad C (seq ζ)) = ∅ := by
      ext ζ; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun b => h b.1
    simp [this]

theorem cubeExt_sub (m : ℕ) (f g : (ℕ → Bool) → F) (z : ℕ → F) :
    cubeExt m (fun y => f y - g y) z = cubeExt m f z - cubeExt m g z := by
  simp only [cubeExt, mul_sub, sum_sub_distrib]

/-! ## Rows of the worker chip -/

set_option maxRecDepth 100000 in
theorem sponge_bools (v : Nat → Base) (m : Row) :
    (Chip.keccakSponge.constraints v m).take 1607 =
      (List.range 1606).map (fun k => m k * (m k - 1)) ++ [workerReal m * (workerReal m - 1)] := by
  kernel_refl

theorem row_bool {v : Nat → Base} {m : Row} (h : ∀ x ∈ Chip.keccakSponge.constraints v m, x = 0)
    {k : ℕ} (hk : k < 1606) : m k = 0 ∨ m k = 1 := by
  apply flag_of
  apply h
  have hmem : m k * (m k - 1) ∈ (Chip.keccakSponge.constraints v m).take 1607 := by
    rw [sponge_bools]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  exact List.mem_of_mem_take hmem

theorem row_real {v : Nat → Base} {m : Row} (h : ∀ x ∈ Chip.keccakSponge.constraints v m, x = 0) :
    workerReal m = 0 ∨ workerReal m = 1 := by
  apply flag_of
  apply h
  have hmem : workerReal m * (workerReal m - 1) ∈ (Chip.keccakSponge.constraints v m).take 1607 := by
    rw [sponge_bools]; simp
  exact List.mem_of_mem_take hmem

/-- A row with flag `i` has no other flag. -/
theorem row_flags {v : Nat → Base} {m : Row} (h : ∀ x ∈ Chip.keccakSponge.constraints v m, x = 0)
    {i : ℕ} (hi : i < 6) (one : m (1600 + i) = 1) :
    ∀ j < 6, m (1600 + j) = if j = i then 1 else 0 := by
  have nat : ∀ k < 6, ∃ n : ℕ, n ≤ 1 ∧ m (1600 + k) = (n : Base) := by
    intro k hk
    rcases row_bool h (show 1600 + k < 1606 by omega) with e | e
    · exact ⟨0, by norm_num, by simp [e]⟩
    · exact ⟨1, le_rfl, by simp [e]⟩
  have real : workerReal m = 1 := by
    rcases row_real h with r | r
    · exfalso
      obtain ⟨n0, h0, e0⟩ := nat 0 (by norm_num)
      obtain ⟨n1, h1, e1⟩ := nat 1 (by norm_num)
      obtain ⟨n2, h2, e2⟩ := nat 2 (by norm_num)
      obtain ⟨n3, h3, e3⟩ := nat 3 (by norm_num)
      obtain ⟨n4, h4, e4⟩ := nat 4 (by norm_num)
      obtain ⟨n5, h5, e5⟩ := nat 5 (by norm_num)
      norm_num at e0 e1 e2 e3 e4 e5
      have sum : ((n0 + n1 + n2 + n3 + n4 + n5 : ℕ) : Base) = ((0 : ℕ) : Base) := by
        push_cast; rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5]; simpa [workerReal] using r
      have := cast_eq (by omega) (by norm_num) sum
      have pos : 1 ≤ n0 + n1 + n2 + n3 + n4 + n5 := by
        interval_cases i <;> norm_num at one
        · rw [one] at e0; have := cast_eq (x := 1) (y := n0) (by norm_num) (by omega) (by simpa using e0); omega
        · rw [one] at e1; have := cast_eq (x := 1) (y := n1) (by norm_num) (by omega) (by simpa using e1); omega
        · rw [one] at e2; have := cast_eq (x := 1) (y := n2) (by norm_num) (by omega) (by simpa using e2); omega
        · rw [one] at e3; have := cast_eq (x := 1) (y := n3) (by norm_num) (by omega) (by simpa using e3); omega
        · rw [one] at e4; have := cast_eq (x := 1) (y := n4) (by norm_num) (by omega) (by simpa using e4); omega
        · rw [one] at e5; have := cast_eq (x := 1) (y := n5) (by norm_num) (by omega) (by simpa using e5); omega
      omega
    · exact r
  obtain ⟨i', hi', o⟩ := one_hot (n := 6) (fun k => m (1600 + k)) (by omega)
    (fun k hk => by
      rcases row_bool h (show 1600 + k < 1606 by omega) with e | e <;> simp [e])
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; exact real)
  have : i' = i := by
    have := o i hi
    rw [one] at this
    by_contra ne
    rw [if_neg (Ne.symm ne)] at this
    exact one_ne_zero this
  subst this
  exact o

theorem map_toF (ι : Base →+* F) (b : Bool) : ι (toF b) = toF b := by cases b <;> simp [toF]

theorem limb_enc1 (c : ℕ → Bool) (i : ℕ) {j : ℕ} (hj : j < 100) :
    limb (enc1 c i : ℕ → F) j = ((bitsNat (fun z => c (16 * j + z)) 16 : ℕ) : F) := by
  rw [bitsNat_sum, limb]
  push_cast
  refine sum_congr rfl fun b hb => ?_
  simp only [mem_range] at hb
  simp [enc1, show 16 * j + b < 1600 by omega, cast_toNat]

/-! ## The theorem -/

/-- **`Layered` from the layered verifier.** -/
theorem layered_of_accept [Fintype F] [DecidableEq F] {s : Shard} (v : s.Valid) (ι : Base →+* F)
    (short : (s.rows .keccakSponge).length ≤ 2 ^ 18) {N : ℕ} (hN : 18 ≤ N) (ζ out : ℕ → F)
    (prover : List F → KMsg F) (r : Fin 229 → F)
    (acc : ∃ st, (kProto (workerTable s ι 18) N ζ out).run prover .start (seq r) 229 = some st ∧
      kAccept (workerTable s ι 18) st)
    (good : ¬ LayersBad (workerTable s ι 18) N ζ out prover r)
    (point : ¬ ZetaBad (workerTable s ι 18) ζ)
    (openings : ∀ j < 100, out j = cubeExt N (fun y => workerTable s ι N y (1606 + j)) ζ) :
    s.Layered := by
  set C := workerTable s ι 18
  have S := scale_ne C N ζ out prover r acc
  have ls := layers_sound C N ζ out prover r acc good
  have zero : ∀ j < 100, cubeExt 18 (D C j) ζ = 0 := by
    intro j hj
    have e := (openings j hj).symm.trans (ls j hj)
    rw [cubeExt_pad s ι short _ ζ N hN] at e
    have hd : D C j = fun y => C y (1606 + j) - limb (tab C 0 y) j := rfl
    rw [hd, cubeExt_sub, mul_left_cancel₀ S e, sub_self]
  have rows : ∀ j < 100, ∀ y : Fin 18 → Bool, D C j (ext y) = 0 := by
    intro j hj y
    by_contra ne
    exact point ⟨⟨j, hj, y, ne⟩, zero⟩
  intro m hm i hi flag j hj
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm
  have hrow := v.zero _ _ hm
  set y : Fin 18 → Bool := fun k => n.testBit k
  have idx := rowIndex_bits (lt_of_lt_of_le hn short)
  have Cy : ∀ o, C (ext y) o = ι ((s.rows .keccakSponge)[n] o) := by
    intro o
    simp only [C, workerTable, y, idx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn,
      Option.getD_some]
  set c : ℕ → Bool := fun o => decide ((s.rows .keccakSponge)[n] o = 1)
  have bits : ∀ o < 1600, (s.rows .keccakSponge)[n] o = toF (c o) := by
    intro o ho
    rcases row_bool hrow (show o < 1606 by omega) with e | e <;> simp [c, toF, e]
  have fl := row_flags hrow hi flag
  have agree : ∀ o < 1606, C (ext y) o = enc1 c i o := by
    intro o ho
    rw [Cy]
    by_cases h1 : o < 1600
    · simp only [enc1, h1, if_true, bits o h1, map_toF]
    · have := fl (o - 1600) (by omega)
      rw [show 1600 + (o - 1600) = o by omega] at this
      simp only [enc1, h1, if_false, this]
      split_ifs with h2 <;> simp [toF, h2]
  have out12 := above_rounds c hi (C (ext y)) agree 4 le_rfl
  have hD := rows j hj y
  simp only [D, sub_eq_zero] at hD
  have hlimb : limb (tab C 0 (ext y)) j = limb (enc1 (roundsB (4 * i) 4 c) i : ℕ → F) j := by
    simp only [limb, tab]
    refine sum_congr rfl fun b hb => ?_
    rw [show 12 - 0 = 3 * 4 from rfl, out12 _ (by simp at hb; omega)]
  rw [hlimb, limb_enc1 _ _ hj, Cy] at hD
  apply RingHom.injective ι
  rw [hD, limbState_bits _ c bits, rounds_bits, stateLimb_bits _ hj, bitLimb_bits, map_natCast]

/-- **A KECCAK_SPONGE call with the layered verifier.** `keccak_sponge_call` with the
premise `Layered` replaced by acceptance of the layered verifier off its bad set, a LogUp
point off `ZetaBad`, true openings of the output limbs at the LogUp point and of the state
bits and flags at the verifier's point, and at most `2^18` worker rows. -/
theorem sponge_call_accepted [Fintype F] [DecidableEq F] {s : Shard} (v : s.Valid)
    (b : s.Balanced) (ι : Base →+* F) (short : (s.rows .keccakSponge).length ≤ 2 ^ 18) {N : ℕ}
    (hN : 18 ≤ N) (ζ out : ℕ → F) (prover : List F → KMsg F) (r : Fin 229 → F)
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
  sponge_call v b (layered_of_accept v ι short hN ζ out prover r acc good point openings) calls
    history recorded hc first clock

/-! ## With the zerocheck -/

/-- The point of the slot: `r_K` followed by zeros (`anchor_hi` in `binding.rs`). -/
def pad (p : ℕ → F) : ℕ → F := fun k => if k < 18 then p k else 0

/-- Values that are the extensions of the committed columns at the padded point are the
extensions over the 18 row variables at the point. -/
theorem accept_of_slot (s : Shard) (ι : Base →+* F) (short : (s.rows .keccakSponge).length ≤ 2 ^ 18)
    {N : ℕ} (hN : 18 ≤ N) (p v : ℕ → F)
    (slot : ∀ j < 1606, v j = cubeExt N (fun y => workerTable s ι N y j) (pad p)) :
    kAccept (workerTable s ι 18) (.done p v) := by
  intro j hj
  rw [slot j hj, cubeExt_pad s ι short j _ N hN]
  have one : highScale N (pad p) = 1 :=
    prod_eq_one fun k hk => by simp [pad, show ¬ k < 18 by simp at hk; omega]
  rw [one, one_mul, hat]
  exact cubeExt_congr _ fun i hi => by simp [pad, hi]

/-- **`Layered` from the layered verifier and the zerocheck.** The zerocheck `K` holds the
worker chip at position `kc`. Its slot claims are the values with which the layered
verifier ends, its GKR openings of columns `1606` to `1705` of the chip are the output limbs
`out`, and the true values of the model are the extensions of the committed table: `Ĉ` at
the padded point of the verifier, `Vz` at `ζ`. -/
theorem layered_of_shard [Fintype F] [DecidableEq F] {s : Shard} (v : s.Valid) (ι : Base →+* F)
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
    (zgood : ¬ (zkProto K).Bad proverZ .alpha (K.Z.M + 5) rz) : s.Layered := by
  obtain ⟨hz, hv⟩ := zk_sound K proverZ rz zacc zgood
  refine layered_of_accept v ι short hN ζ out prover r ⟨_, run, ?_⟩ good point fun j hj => ?_
  · exact accept_of_slot s ι short hN p vals fun j hj => by rw [← claims j hj, hv j hj, truthC j hj]
  · rw [limbs j hj, ← (hz kc).2, truthV j hj]

end Composition.Ziren.KeccakLayers
