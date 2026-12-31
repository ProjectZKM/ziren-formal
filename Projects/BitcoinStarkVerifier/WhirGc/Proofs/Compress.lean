import Projects.BitcoinStarkVerifier.WhirGc.Model.Library
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Mixer
import Mathlib.Tactic.IntervalCases

/-! The assembled compression function agrees with the Blake3 specification on
all chaining values, blocks, counters, lengths and flags. -/
open BitcoinTape BitcoinTape.Blake3
open Proofs.BitcoinStarkVerifier.WhirGc.Gates (apply_match)
open Proofs.BitcoinStarkVerifier.WhirGc.Mixer (held mixer_match mix_spec schedule_match)

namespace BitcoinTape

/-- The wires carry a word, lowest bit first. -/
abbrev Holds {n : Nat} (s : Build) (ws : List Nat) (x : BitVec n) : Prop := Rds s ws (bitsOf x)

abbrev HoldAll (s : Build) : List (List Nat) → List Word → Prop := List.Forall₂ (Holds s)

theorem Holds.mono {n : Nat} {s t : Build} {ws : List Nat} {x : BitVec n} (h : Holds s ws x)
    (le : s ≤ t) : Holds t ws x := Rds.mono h le

theorem HoldAll.mono {s t : Build} {ws : List (List Nat)} {xs : List Word} (h : HoldAll s ws xs)
    (le : s ≤ t) : HoldAll t ws xs := List.Forall₂.imp (fun _ _ h => Holds.mono h le) h

theorem HoldAll.getD {s : Build} {ws : List (List Nat)} {xs : List Word} (h : HoldAll s ws xs)
    {i : Nat} (hi : i < xs.length) : Holds s (ws.getD i []) (xs.getD i 0) := by
  have hw : i < ws.length := by rw [h.length_eq]; exact hi
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hw]
  exact h.get hw hi

theorem forall₂_set {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} {y : β} (hxy : R x y) (i : Nat) :
    List.Forall₂ R (xs.set i x) (ys.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h t ih =>
    cases i with
    | zero => exact .cons hxy t
    | succ i => exact .cons h (ih i)

/-- A fold keeps an invariant that every step keeps. -/
theorem fold_does {α σ τ : Type} {f : σ → α → M σ} {g : τ → α → τ} {R : Build → σ → τ → Prop}
    (l : List α) (step : ∀ a ∈ l, ∀ s x y, R s x y → Does (f x a) s fun t z => R t z (g y a))
    {s : Build} {x : σ} {y : τ} (h : R s x y) :
    Does (foldWires f x l) s fun t z => R t z (l.foldl g y) := by
  induction l generalizing s x y with
  | nil => exact .pure h
  | cons a l ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp step
    exact .bind (here s x y h) fun _ _ _ hz => ih rest hz

/-! ### Mixing -/

private theorem split_map (v : Nat → Bool) {a m n : Nat} {xs ys : List Bool} (hx : xs.length = m)
    (h : (List.range' a (m + n)).map v = xs ++ ys) :
    (List.range' a m).map v = xs ∧ (List.range' (a + m) n).map v = ys := by
  rw [← List.range'_append_1, List.map_append] at h
  exact List.append_inj h (by simp [hx])

theorem mixer_ordered : Ordered mixer := ordered_of (by decide +kernel)

theorem mixer_does {s : Build} {wa wb wc wd wx wy : List Nat} {a b c d x y : Word}
    (ha : Holds s wa a) (hb : Holds s wb b) (hc : Holds s wc c) (hd : Holds s wd d)
    (hx : Holds s wx x) (hy : Holds s wy y) :
    Does (place mixer (wa ++ wb ++ wc ++ wd ++ wx ++ wy)) s fun t out =>
      Holds t (out.take 32) (quarter a b c d x y).1 ∧
      Holds t ((out.drop 32).take 32) (quarter a b c d x y).2.1 ∧
      Holds t ((out.drop 64).take 32) (quarter a b c d x y).2.2.1 ∧
      Holds t (out.drop 96) (quarter a b c d x y).2.2.2 := by
  have all := List.rel_append (R := Rd s)
  refine (place_does mixer mixer_ordered (all (all (all (all (all ha hb) hc) hd) hx) hy)
    (by simp; rfl)).mono fun out t _ ⟨v, hv, input, r⟩ => ?_
  have input : (List.range' 2 (32 + (32 + (32 + (32 + (32 + 32)))))).map v = bitsOf a ++ (bitsOf b ++
    (bitsOf c ++ (bitsOf d ++ (bitsOf x ++ bitsOf y)))) := by
    rw [show mixer.inputs = 32 + (32 + (32 + (32 + (32 + 32)))) from rfl] at input
    simp only [List.append_assoc] at input
    exact input
  obtain ⟨ia, input⟩ := split_map v (by simp) input
  obtain ⟨ib, input⟩ := split_map v (by simp) input
  obtain ⟨ic, input⟩ := split_map v (by simp) input
  obtain ⟨id, input⟩ := split_map v (by simp) input
  obtain ⟨ix, iy⟩ := split_map v (by simp) input
  obtain ⟨p, q, r', u, e, lp, lq, lr, lu, value⟩ := apply_match mixer_match hv
    (mix_spec hv.1 (by simp) (by simp) (by simp) (by simp))
  have word {ws : List Nat} {z : Word} (h : ws.map v = bitsOf z) : held v ws = z := by
    rw [held, h, ofBits_bits]
  rw [word ia, word ib, word ic, word id, word ix, word iy] at value
  simp only [Prod.ext_iff] at value
  obtain ⟨ep, eq, er, eu⟩ := value
  have back {ws : List Nat} {z : Word} (l : ws.length = 32) (h : held v ws = z) : bitsOf z = ws.map v := by
    rw [← h, held, bits_ofBits (by simpa using l)]
  rw [e] at r
  simp only [List.map_append, ← back lp ep, ← back lq eq, ← back lr er, ← back lu eu] at r
  have t1 := List.forall₂_take 32 r
  have t2 := List.forall₂_take 32 (List.forall₂_drop 32 r)
  have t3 := List.forall₂_take 32 (List.forall₂_drop 64 r)
  have t4 := List.forall₂_drop 96 r
  simp only [List.append_assoc] at t1 t2 t3 t4
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [List.take_append, List.take_of_length_le] using t1
  · simpa [List.take_append, List.drop_append, List.take_of_length_le] using t2
  · simpa [List.take_append, List.drop_append, List.take_of_length_le] using t3
  · simpa [List.drop_append] using t4

/-! ### The compression function -/

theorem turn_does {s : Build} {wb : List (List Nat)} {block : List Word} (hb : HoldAll s wb block)
    (len : block.length = 16) (p : Nat × Nat × Nat × Nat × Nat × Nat)
    (hp : p.1 < 16 ∧ p.2.1 < 16 ∧ p.2.2.1 < 16 ∧ p.2.2.2.1 < 16 ∧ p.2.2.2.2.1 < 16 ∧ p.2.2.2.2.2 < 16)
    {ws : List (List Nat)} {v : List Word} (h : HoldAll s ws v) (hv : v.length = 16) :
    Does (turnWires wb ws p) s fun t out => HoldAll t out (turn block v p) ∧
      (turn block v p).length = 16 := by
  obtain ⟨a, b, c, d, i, j⟩ := p
  simp only at hp
  obtain ⟨ha, hb', hc, hd, hi, hj⟩ := hp
  refine .bind (mixer_does (h.getD (by omega)) (h.getD (by omega)) (h.getD (by omega))
    (h.getD (by omega)) (hb.getD (by omega)) (hb.getD (by omega))) fun out t le ⟨h1, h2, h3, h4⟩ =>
    .pure ⟨?_, by simp [turn, hv]⟩
  exact forall₂_set (forall₂_set (forall₂_set (forall₂_set (h.mono le) h1 a) h2 b) h3 c) h4 d

theorem finish_does {s : Build} {ws : List (List Nat)} {v : List Word} (h : HoldAll s ws v)
    (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.1 < v.length ∧ p.2 < v.length) :
    Does (finishWires ws l) s fun t out =>
      HoldAll t out (l.map fun p => v.getD p.1 0 ^^^ v.getD p.2 0) := by
  induction l generalizing s with
  | nil => exact .pure .nil
  | cons p l ih =>
    obtain ⟨⟨hi, hj⟩, rest⟩ := List.forall_mem_cons.mp hl
    refine .bind (xor_does (h.getD hi) (h.getD hj)) fun w t le hw =>
      .bind (ih (h.mono le) rest) fun out u le' r => .pure (.cons ?_ r)
    rw [← bits_xor] at hw
    exact Holds.mono hw le'

private theorem entry_state {s : Build} (wf : s.WF) {wc : List (List Nat)} {cv : List Word}
    (hc : HoldAll s wc cv) (len : cv.length = 8) (counter n flags : Nat) :
    HoldAll s (entries.map (Entry.wires wc counter n flags)) (cv ++ iv.take 4 ++
      [BitVec.ofNat 32 counter, BitVec.ofNat 32 (counter / 2^32), BitVec.ofNat 32 n, BitVec.ofNat 32 flags]) := by
  have lit (x : Word) : Holds s (constant x) x := constant_rds x wf
  have chain (i : Nat) (hi : i < 8) := hc.getD (i := i) (by omega)
  have split : cv = (List.range 8).map (cv.getD · 0) := by
    refine List.ext_getElem (by simp [len]) fun i hi hi' => ?_
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
  rw [split]
  refine .cons (chain 0 (by decide)) (.cons (chain 1 (by decide)) (.cons (chain 2 (by decide))
    (.cons (chain 3 (by decide)) (.cons (chain 4 (by decide)) (.cons (chain 5 (by decide))
    (.cons (chain 6 (by decide)) (.cons (chain 7 (by decide)) ?_)))))))
  exact .cons (lit _) (.cons (lit _) (.cons (lit _) (.cons (lit _) (.cons (lit _) (.cons (lit _)
    (.cons (lit _) (.cons (lit _) .nil)))))))

theorem compress_does {s : Build} {wc wb : List (List Nat)} {cv block : List Word}
    (hc : HoldAll s wc cv) (hb : HoldAll s wb block) (lc : cv.length = 8) (lb : block.length = 16)
    (counter n flags : Nat) :
    Does (compressWires wc wb counter n flags) s fun t out =>
      HoldAll t out (compress cv block counter n flags) := by
  refine .wf fun wf => ?_
  refine .bind (P := fun t out => HoldAll t out (mixes.foldl (turn block) (cv ++ iv.take 4 ++
    [BitVec.ofNat 32 counter, BitVec.ofNat 32 (counter / 2^32), BitVec.ofNat 32 n, BitVec.ofNat 32 flags])) ∧
    (mixes.foldl (turn block) (cv ++ iv.take 4 ++ [BitVec.ofNat 32 counter,
      BitVec.ofNat 32 (counter / 2^32), BitVec.ofNat 32 n, BitVec.ofNat 32 flags])).length = 16) ?_ ?_
  · have range : ∀ p ∈ mixes, p.1 < 16 ∧ p.2.1 < 16 ∧ p.2.2.1 < 16 ∧ p.2.2.2.1 < 16 ∧
        p.2.2.2.2.1 < 16 ∧ p.2.2.2.2.2 < 16 := by decide +kernel
    refine (fold_does (R := fun t out v => HoldAll t out v ∧ HoldAll t wb block ∧ v.length = 16)
      mixes ?_ ⟨entry_state wf hc lc counter n flags, hb, by simp [lc, iv]⟩).mono
      fun _ _ _ h => ⟨h.1, h.2.2⟩
    intro p hp t x y ⟨h, hb, l⟩
    exact (turn_does hb lb p (range p hp) h l).mono fun _ _ le r => ⟨r.1, hb.mono le, r.2⟩
  · intro state t le ⟨h, len⟩
    rw [schedule_match] at h len
    unfold compress
    simp only
    generalize schedule.foldl (turn block) _ = v at h len ⊢
    refine .bind (finish_does (List.rel_append h (hc.mono le)) finishes (by
      rw [List.length_append, len, lc]; decide)) fun out u _ r => .pure ?_
    have at' (i : Nat) (hi : i < 16) := r.getD (i := i) (by rw [List.length_map]; exact hi)
    have low (i : Nat) (hi : i < 16) : (v ++ cv).getD i 0 = v.getD i 0 := by
      rw [List.getD_append _ _ _ _ (by omega)]
    have high (i : Nat) : (v ++ cv).getD (16+i) 0 = cv.getD i 0 := by
      rw [List.getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left]
    have first (i : Nat) (hi : i < 8) : Holds u (out.getD (2*i) []) (v.getD i 0 ^^^ v.getD (i+8) 0) := by
      have := at' (2*i) (by omega)
      rw [← low i (by omega), ← low (i+8) (by omega)]
      interval_cases i <;> exact this
    have second (i : Nat) (hi : i < 8) : Holds u (out.getD (2*i+1) []) (v.getD (i+8) 0 ^^^ cv.getD i 0) := by
      have := at' (2*i+1) (by omega)
      rw [← low (i+8) (by omega), ← high i]
      interval_cases i <;> exact this
    have map {f : Nat → List Nat} {g : Nat → Word} (h : ∀ i < 8, Holds u (f i) (g i)) :
        HoldAll u ((List.range 8).map f) ((List.range 8).map g) := by
      unfold HoldAll
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun i hi => h i (List.mem_range.mp hi)
    exact List.rel_append (map first) (map second)

end BitcoinTape
