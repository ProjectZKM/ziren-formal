module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Permutation
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Extension
public import Projects.Ziren.ZkmRecursionCore.Spec.Hash
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The width-16 permutation of the outer circuit computes the permutation of the recursion
machine on the field elements. -/
namespace zkm_recursion_gnark.chip
open Spec.Ziren.Machine

variable {r : Nat} [NeZero r] [Fact (Nat.Prime modulus)]

set_option linter.unusedSectionVars false

/-- The field elements of a state. -/
def State.felts (s : State r) : Hash.State (ZMod modulus) := fun i => (s i).felt

def State.Stored (s : State r) : Prop := ∀ i, (s i).Stored

variable (hr : 2 ^ 253 ≤ r)
include hr

theorem const_stored {n : Nat} (h : n ≤ 2 ^ 32) :
    (const n : Variable r).Stored ∧ (const n : Variable r).felt = (n : ZMod modulus) := by
  have small : n < r := lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) hr)
  have v : ((n : ZMod r)).val = n := val_cast small
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show ((n : ZMod r)).val ≤ n; omega
  · show n < 2 ^ 243
    exact lt_of_le_of_lt h (by norm_num)
  · show ((((n : ZMod r)).val : Nat) : ZMod modulus) = _
    rw [v]

theorem mix4_sound {s o : Fin 4 → Variable r} (hs : ∀ i, (s i).Stored) (h : Mix4 s o) :
    (∀ i, (o i).Stored) ∧ ∀ i, (o i).felt =
      Hash.mix (s 0).felt (s 1).felt (s 2).felt (s 3).felt i := by
  obtain ⟨t01, t23, t0123, t01123, t01233, d0, d2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  obtain ⟨s1, e1⟩ := addF_sound hr (hs 0) (hs 1) h1
  obtain ⟨s2, e2⟩ := addF_sound hr (hs 2) (hs 3) h2
  obtain ⟨s3, e3⟩ := addF_sound hr s1 s2 h3
  obtain ⟨s4, e4⟩ := addF_sound hr s3 (hs 1) h4
  obtain ⟨s5, e5⟩ := addF_sound hr s3 (hs 3) h5
  obtain ⟨s6, e6⟩ := mulFConst_sound hr (hs 0) (by norm_num) h6
  obtain ⟨s7, e7⟩ := addF_sound hr s5 s6 h7
  obtain ⟨s8, e8⟩ := mulFConst_sound hr (hs 2) (by norm_num) h8
  obtain ⟨s9, e9⟩ := addF_sound hr s4 s8 h9
  obtain ⟨s10, e10⟩ := addF_sound hr s4 s1 h10
  obtain ⟨s11, e11⟩ := addF_sound hr s5 s2 h11
  refine ⟨fun i => by fin_cases i <;> assumption, fun i => ?_⟩
  have r0 : (o 0).felt = 2 * (s 0).felt + 3 * (s 1).felt + (s 2).felt + (s 3).felt := by
    rw [e10, e4, e3, e2, e1]; ring
  have r1 : (o 1).felt = (s 0).felt + 2 * (s 1).felt + 3 * (s 2).felt + (s 3).felt := by
    rw [e9, e8, e4, e3, e2, e1]; push_cast; ring
  have r2 : (o 2).felt = (s 0).felt + (s 1).felt + 2 * (s 2).felt + 3 * (s 3).felt := by
    rw [e11, e5, e3, e2, e1]; ring
  have r3 : (o 3).felt = 3 * (s 0).felt + (s 1).felt + (s 2).felt + 2 * (s 3).felt := by
    rw [e7, e6, e5, e3, e2, e1]; push_cast; ring
  fin_cases i <;> assumption

theorem lane_cases (P : Fin 16 → Prop) (h : ∀ b j, P (lane b j)) (i : Fin 16) : P i := by
  have := h ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩
  have e : lane ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩ = i := by
    apply Fin.ext; show 4 * (i.val / 4) + i.val % 4 = i.val; omega
  rwa [e] at this

theorem external_sound {s o : State r} (hs : s.Stored) (h : External s o) :
    o.Stored ∧ o.felts = Hash.external s.felts := by
  obtain ⟨m, u, v, w, mix, hu, hv, hw, ho⟩ := h
  have M := fun b => mix4_sound hr (fun j => hs (lane b j)) (mix b)
  have U := fun j => addF_sound hr ((M 0).1 j) ((M 1).1 j) (hu j)
  have V := fun j => addF_sound hr (U j).1 ((M 2).1 j) (hv j)
  have W := fun j => addF_sound hr (V j).1 ((M 3).1 j) (hw j)
  have O := fun b j => addF_sound hr ((M b).1 j) (W j).1 (ho b j)
  refine ⟨lane_cases hr (fun i => (o i).Stored) fun b j => (O b j).1, ?_⟩
  have key : ∀ b j, (o (lane b j)).felt = Hash.external s.felts (lane b j) := by
    intro b j
    rw [(O b j).2, (W j).2, (V j).2, (U j).2, (M b).2, (M 0).2, (M 1).2, (M 2).2, (M 3).2]
    fin_cases b <;> fin_cases j <;> rfl
  exact funext (lane_cases hr _ key)

theorem cube_sound {x o : Variable r} (hx : x.Stored) (h : Cube x o) :
    o.Stored ∧ o.felt = Hash.cube x.felt := by
  obtain ⟨a, b, add, red, cube⟩ := h
  obtain ⟨z, fz⟩ := const_stored (r := r) hr (show 0 ≤ 2 ^ 32 by norm_num)
  obtain ⟨sa, fa⟩ := addF_sound hr hx z add
  obtain ⟨-, fb, lt, -, -⟩ := reduceSlow_sound hr sa.1 (le_trans (stored_size sa) (by norm_num)) red
  have m3 : modulus ^ 3 < 2 ^ 93 := by norm_num [modulus]
  have l2 : b.value.val * b.value.val ≤ modulus * modulus := Nat.mul_le_mul lt.le lt.le
  have l3 : b.value.val * b.value.val * b.value.val ≤ modulus ^ 3 := by
    have := Nat.mul_le_mul l2 lt.le
    calc _ ≤ modulus * modulus * modulus := this
      _ = modulus ^ 3 := by ring
  have small : b.value.val * b.value.val * b.value.val < r := by omega
  have e : (b.value * b.value * b.value).val = b.value.val * b.value.val * b.value.val := by
    have : b.value * b.value * b.value =
        ((b.value.val * b.value.val * b.value.val : Nat) : ZMod r) := by
      simp only [Nat.cast_mul, cast_val]
    rw [this, val_cast small]
  have bd : (⟨b.value * b.value * b.value, modulus ^ 3⟩ : Variable r).Bounded := by
    show (b.value * b.value * b.value).val ≤ modulus ^ 3
    omega
  obtain ⟨bo, fo, -, uo, -⟩ := reduceSlow_sound hr bd
    (le_trans (Nat.size_le.mpr m3) (by norm_num)) cube
  refine ⟨⟨bo, lt_trans uo (by norm_num [modulus])⟩, ?_⟩
  rw [fo]
  show (((b.value * b.value * b.value).val : Nat) : ZMod modulus) = _
  have : ((b.value.val : Nat) : ZMod modulus) = x.felt := by
    have := fb.trans fa
    rw [fz] at this
    simpa [Variable.felt] using this
  rw [e, Nat.cast_mul, Nat.cast_mul, this]; rfl

theorem externalRound_sound {rc : Fin 16 → Nat} {s o : State r} (hc : ∀ i, rc i ≤ 2 ^ 32)
    (hs : s.Stored) (h : ExternalRound rc s o) :
    o.Stored ∧ o.felts = Hash.externalRound (fun i => (rc i : ZMod modulus)) s.felts := by
  obtain ⟨a, c, add, cube, ext⟩ := h
  have A := fun i => addF_sound hr (hs i) (const_stored hr (hc i)).1 (add i)
  have C := fun i => cube_sound hr (A i).1 (cube i)
  obtain ⟨so, fo⟩ := external_sound hr (fun i => (C i).1) ext
  refine ⟨so, ?_⟩
  rw [fo]
  unfold Hash.externalRound
  congr 1
  funext i
  show (c i).felt = _
  rw [(C i).2, (A i).2, (const_stored hr (hc i)).2]; rfl

theorem internal_sound {d : Fin 16 → Nat} {s o : State r} (hd : ∀ i, d i ≤ 2 ^ 32) (hs : s.Stored)
    (h : Internal d s o) :
    o.Stored ∧ ∀ i, (o i).felt = (s i).felt * (d i : ZMod modulus) + ∑ j, (s j).felt := by
  obtain ⟨sums, start, step, out⟩ := h
  have S : ∀ n (hn : n ≤ 16), (sums ⟨n, by omega⟩).Stored ∧
      (sums ⟨n, by omega⟩).felt = ∑ j : Fin n, (s (j.castLE hn)).felt := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨z, fz⟩ := const_stored (r := r) hr (show 0 ≤ 2 ^ 32 by norm_num)
      have : sums ⟨0, by omega⟩ = const 0 := start
      rw [this]
      exact ⟨z, by simpa using fz⟩
    | succ n ih =>
      intro hn
      obtain ⟨st, e⟩ := ih (by omega)
      obtain ⟨st', e'⟩ := addF_sound hr st (hs ⟨n, by omega⟩) (step ⟨n, by omega⟩)
      refine ⟨st', ?_⟩
      have : (sums (Fin.succ ⟨n, by omega⟩)).felt = _ := e'
      rw [Fin.sum_univ_castSucc]
      show (sums (Fin.succ ⟨n, by omega⟩)).felt = _
      rw [this, e]; rfl
  obtain ⟨sl, el⟩ := S 16 (le_refl _)
  have O : ∀ i, (o i).Stored ∧
      (o i).felt = (s i).felt * (d i : ZMod modulus) + ∑ j, (s j).felt := by
    intro i
    obtain ⟨p, mul, add⟩ := out i
    obtain ⟨c, fc⟩ := const_stored (r := r) hr (hd i)
    obtain ⟨sp, ep⟩ := mulF_sound hr (hs i).1 c.1 (le_trans (stored_size (hs i)) (by norm_num))
      (le_trans (stored_size c) (by norm_num)) mul
    obtain ⟨so, eo⟩ := addF_sound hr sp sl add
    exact ⟨so, by rw [eo, ep, fc]; congr 1⟩
  exact ⟨fun i => (O i).1, fun i => (O i).2⟩

theorem internalRound_sound {d : Fin 16 → Nat} {rc : Nat} {s o : State r}
    (hd : ∀ i, d i ≤ 2 ^ 32) (same : ∀ i, d i = Hash.diagonal i) (hc : rc ≤ 2 ^ 32) (hs : s.Stored)
    (h : InternalRound d rc s o) :
    o.Stored ∧ o.felts = Hash.internalRound (rc : ZMod modulus) s.felts := by
  obtain ⟨a, c, add, cube, int⟩ := h
  obtain ⟨cs, cf⟩ := const_stored (r := r) hr hc
  obtain ⟨sa, fa⟩ := addF_sound hr (hs 0) cs add
  obtain ⟨sc, fc⟩ := cube_sound hr sa cube
  have su : State.Stored (Function.update s 0 c) := by
    intro i
    by_cases h : i = 0
    · subst h; simpa using sc
    · simpa [Function.update_of_ne h] using hs i
  have fu : State.felts (Function.update s 0 c) =
      Function.update s.felts 0 (Hash.cube (s.felts 0 + (rc : ZMod modulus))) := by
    funext i
    by_cases h : i = 0
    · subst h; simp only [State.felts, Function.update_self]; rw [fc, fa, cf]
    · simp only [State.felts, Function.update_of_ne h]
  obtain ⟨so, fo⟩ := internal_sound hr hd su int
  refine ⟨so, funext fun i => ?_⟩
  show (o i).felt = _
  rw [fo i, Hash.internalRound, ← fu, same i]; rfl

omit hr in
theorem chain_append {α : Type} (fs gs : List (α → α → Prop)) (s o : α) :
    Chain (fs ++ gs) s o ↔ ∃ t, Chain fs s t ∧ Chain gs t o := by
  induction fs generalizing s with
  | nil => simp [Chain]
  | cons f fs ih =>
    simp only [List.cons_append, Chain, ih]
    constructor
    · rintro ⟨t, h, u, h1, h2⟩; exact ⟨u, ⟨t, h, h1⟩, h2⟩
    · rintro ⟨u, ⟨t, h, h1⟩, h2⟩; exact ⟨t, h, u, h1, h2⟩

omit hr in
theorem chain_sound (l : List Nat) (f : Nat → State r → State r → Prop)
    (g : Hash.State (ZMod modulus) → Nat → Hash.State (ZMod modulus)) {s o : State r}
    (step : ∀ k ∈ l, ∀ s o : State r, s.Stored → f k s o → o.Stored ∧ o.felts = g s.felts k)
    (hs : s.Stored) (h : Chain (l.map f) s o) : o.Stored ∧ o.felts = l.foldl g s.felts := by
  induction l generalizing s with
  | nil => cases h; exact ⟨hs, rfl⟩
  | cons k l ih =>
    obtain ⟨t, h1, h2⟩ := h
    obtain ⟨st, e⟩ := step k List.mem_cons_self s t hs h1
    obtain ⟨so, e'⟩ := ih (fun k' h' => step k' (List.mem_cons_of_mem _ h')) st h2
    exact ⟨so, by rw [e', e]; rfl⟩

/-- On stored variables `PermuteMut` of the emulated field computes the permutation with the same
round constants, if the constants have 32 bits and the diagonal is the one of the permutation. -/
theorem permute_sound {rc : List (List Nat)} {d : List Nat} {s o : State r}
    (hc : ∀ k i, entry rc k i ≤ 2 ^ 32) (hd : ∀ i : Fin 16, d.getD i 0 = Hash.diagonal i)
    (hs : s.Stored) (h : Permute rc d s o) :
    o.Stored ∧ o.felts =
      Hash.permutation (fun k i => (entry rc k i : ZMod modulus)) s.felts := by
  have dle : ∀ i : Fin 16, d.getD i 0 ≤ 2 ^ 32 := by
    intro i; rw [hd]; revert i; decide
  unfold Permute at h
  simp only [chain_append] at h
  obtain ⟨t, ⟨u, ⟨v, ⟨_, h0, rfl⟩, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨s0, e0⟩ := external_sound hr hs h0
  obtain ⟨s1, e1⟩ := chain_sound _ _
    (fun s k => Hash.externalRound (fun i => (entry rc k i : ZMod modulus)) s)
    (fun k _ s o hs h => externalRound_sound hr (fun i => hc k i) hs h) s0 h1
  obtain ⟨s2, e2⟩ := chain_sound _ _
    (fun s k => Hash.internalRound (entry rc (k + 4) 0 : ZMod modulus) s)
    (fun k _ s o hs h => internalRound_sound hr dle hd (hc (k + 4) 0) hs h) s1 h2
  obtain ⟨s3, e3⟩ := chain_sound _ _
    (fun s k => Hash.externalRound (fun i => (entry rc (k + 24) i : ZMod modulus)) s)
    (fun k _ s o hs h => externalRound_sound hr (fun i => hc (k + 24) i) hs h) s2 h3
  exact ⟨s3, by rw [e3, e2, e1, e0]; rfl⟩

end zkm_recursion_gnark.chip
