module

public import Projects.Ziren.ZkmRecursionCore.Model.Equations.Shard
public import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Zerocheck
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Leaves
import Mathlib.Tactic.Ring

@[expose] public section

/-! A program in which `logup` finds its steps satisfies the LogUp equations on the native
fractions of the lookups. -/
namespace Proofs.Ziren.ZkmRecursionCore.Equations
open Spec.Ziren Spec.Ziren.Logup zkm_recursion_core zkm_recursion_core.equations
open zkm_recursion_core.fraction zkm_recursion_circuit.machine zkm_recursion_circuit.logup

variable {E : Type} [Field E] {e : Env} {v : Nat → E} (h : Valued e v)
include h

/-! The equality table -/

theorem expand_sound (x : Nat) (lo hi ws : List Nat) :
    Sound (equations.expand x lo hi ws : Look e (List Nat)) fun r =>
      r.map v = (lo.reverse.map v ++ (ws.map v).map fun w => w - w * v x) ++
        (hi.reverse.map v ++ (ws.map v).map fun w => w * v x) := by
  induction ws generalizing lo hi with
  | nil => exact Sound.pure (by simp)
  | cons w ws ih =>
    refine Sound.bind (sound_mul h _ _) fun p hp => Sound.bind (sound_sub h _ _) fun l hl =>
      (ih (l :: lo) (p :: hi)).mono fun r hr => ?_
    rw [hr]
    simp [hl, hp]

theorem table_sound (ws xs : List Nat) :
    Sound (equations.table ws xs : Look e (List Nat)) fun r =>
      r.map v = (xs.map v).foldl zkm_recursion_circuit.logup.expand (ws.map v) := by
  induction xs generalizing ws with
  | nil => exact Sound.pure rfl
  | cons x xs ih =>
    refine Sound.bind (expand_sound h _ _ _ _) fun ws' hw => (ih ws').mono fun r hr => ?_
    rw [hr, hw]
    simp [zkm_recursion_circuit.logup.expand]

theorem ones_sound {one : Nat} (h1 : v one = 1) (xs : List Nat) :
    Sound (equations.table [one] xs : Look e (List Nat)) fun r =>
      r.map v = zkm_recursion_circuit.logup.weights (xs.map v) :=
  (table_sound h _ _).mono fun r hr => by rw [hr, zkm_recursion_circuit.logup.weights]; simp [h1]

theorem dot_sound (acc : Nat) (vs ws : List Nat) :
    Sound (dot acc vs ws : Look e Nat) fun r =>
      v r = ((vs.map v).zip (ws.map v)).foldl (fun a (v, w) => a + v * w) (v acc) := by
  induction vs generalizing acc ws with
  | nil => cases ws <;> exact Sound.pure rfl
  | cons x vs ih =>
    cases ws with
    | nil => exact Sound.pure rfl
    | cons w ws =>
      refine Sound.bind (sound_mul h _ _) fun t ht => Sound.bind (sound_add h _ _) fun a ha =>
        (ih a ws).mono fun r hr => ?_
      rw [hr, ha, ht]
      rfl

/-! The output -/

theorem fractions_sound {nul : Nat} (h0 : v nul = 0) (acc : Nat) (ns ds : List Nat) :
    Sound (fractions nul acc ns ds : Look e Nat) fun r =>
      v r = ((ns.map v).zip (ds.map v)).foldl (fun a (n, d) => a + n / d) (v acc) ∧
        ∀ p ∈ (ns.map v).zip (ds.map v), p.2 ≠ 0 := by
  induction ns generalizing acc ds with
  | nil => cases ds <;> exact Sound.pure ⟨rfl, by simp⟩
  | cons n ns ih =>
    cases ds with
    | nil => exact Sound.pure ⟨rfl, by simp⟩
    | cons d ds =>
      refine Sound.bind (sound_ne h _ _) fun _ hd => Sound.bind (sound_quot h _ _) fun q hq =>
        Sound.bind (sound_add h _ _) fun a ha => (ih a ds).mono fun r hr => ?_
      rw [h0] at hd
      have hq : v q = v n / v d := by rw [eq_div_iff hd, mul_comm]; exact hq
      refine ⟨by rw [hr.1, ha, hq]; rfl, ?_⟩
      rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.forall_mem_cons]
      exact ⟨hd, hr.2⟩

omit h in
theorem sums_local (cols n : Nat) (xs : List (E × E)) (i : Nat) (a : E) :
    (xs.zipIdx i).foldl (fun (a, b) ((m, d), i) =>
      if (List.replicate n false)[i % cols]?.getD false then (a, b + m / d) else (a + m / d, b)) (a, 0) =
      (xs.foldl (fun a (m, d) => a + m / d) a, 0) := by
  induction xs generalizing i a with
  | nil => rfl
  | cons x xs ih =>
    have no : ∀ j, (List.replicate n false)[j]?.getD false = false := fun j => by
      rw [List.getElem?_replicate]; split <;> rfl
    rw [List.zipIdx_cons, List.foldl_cons, List.foldl_cons, ← ih (i + 1)]
    simp [no]

/-! The layers -/

theorem layers_sound (k : Nat) {one : Nat} (h1 : v one = 1) (s : State Nat) (rs : List (Layer Nat)) :
    Sound (layers k one s rs : Look e (State Nat)) fun out =>
      verifyLayers k (mapState v s) (rs.map (mapLayer v)) (mapState v out) := by
  induction rs generalizing s with
  | nil => exact Sound.pure rfl
  | cons r rs ih =>
    refine Sound.bind (sound_guard _) fun _ hg => Sound.bind (sound_mul h _ _) fun t ht =>
      Sound.bind (sound_add h _ _) fun c hc => Sound.bind (sound_eq h _ _) fun _ hclaim =>
      Sound.bind (rounds_sound h _ _ _) fun _ hr => Sound.bind (equal_sound h _ _) fun _ hp =>
      Sound.bind (eqFrom_sound h h1 _ _ _) fun q hq => Sound.bind (sound_mul h _ _) fun a ha =>
      Sound.bind (sound_mul h _ _) fun b hb => Sound.bind (sound_add h _ _) fun n hn =>
      Sound.bind (sound_mul h _ _) fun n' hn' => Sound.bind (sound_mul h _ _) fun d hd =>
      Sound.bind (sound_add h _ _) fun u hu => Sound.bind (sound_mul h _ _) fun w hw =>
      Sound.bind (sound_eq h _ _) fun _ hv => Sound.bind (sound_sub h _ _) fun n1 hn1 =>
      Sound.bind (sound_mul h _ _) fun n2 hn2 => Sound.bind (sound_add h _ _) fun n3 hn3 =>
      Sound.bind (sound_sub h _ _) fun d1 hd1 => Sound.bind (sound_mul h _ _) fun d2 hd2 =>
      Sound.bind (sound_add h _ _) fun d3 hd3 => (ih _).mono fun out hout => ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hg
    refine ⟨⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · exact hclaim.trans (by rw [hc, ht]; rfl)
    · intro z
      have : r.rounds = [] := by simpa [mapLayer] using z
      rw [this] at g1
      exact absurd g1 (by simp)
    · simpa [mapLayer] using g2
    · refine replay_of hr ?_
      change _ = r.point.map v
      rw [List.append_nil, ← hp]
      simp [mapLayer, mapRound, Function.comp_def]
    · simpa [mapLayer, mapState] using g3
    · change v r.value = _
      rw [hv, hw, hq, hu, hn', hn, ha, hb, hd, h1]
      rfl
    · simpa [mapLayer] using g4
    · have step : mapState v ⟨n3, d3, r.point.take k ++ (r.t :: r.point.drop k)⟩ =
          advance k (mapLayer v r) := by
        simp [mapState, advance, mapLayer, hn3, hn2, hn1, hd3, hd2, hd1]
      rw [step] at hout
      exact hout

/-! The lookups -/

theorem formFrom_sound (read : Col → Nat) (acc : Nat) (ts : List (Col × Nat)) :
    Sound (formFrom read acc ts : Look e Nat) fun r =>
      v r = v acc + (ts.map fun t => v (read t.1) * (t.2 : E)).sum := by
  induction ts generalizing acc with
  | nil => exact Sound.pure (by simp)
  | cons t ts ih =>
    obtain ⟨c, w⟩ := t
    refine Sound.bind (sound_con h _) fun k hk => Sound.bind (sound_mul h _ _) fun t ht =>
      Sound.bind (sound_add h _ _) fun a ha => (ih a).mono fun r hr => ?_
    rw [hr, ha, ht, hk, List.map_cons, List.sum_cons, add_assoc]

theorem form_sound (read : Col → Nat) (x : Form Col) :
    Sound (equations.form read x : Look e Nat) fun r => v r = (x.map (v ∘ read)).value := by
  refine Sound.bind (sound_con h _) fun k hk => (formFrom_sound h _ _ _).mono fun r hr => ?_
  rw [hr, hk, Form.value, Form.map, List.map_map]
  rfl

theorem message_sound (read : Col → Nat) (acc : Nat) (xs : List (Form Col)) (bs : List Nat) :
    Sound (equations.message read acc xs bs : Look e Nat) fun r => xs.length ≤ bs.length ∧
      v r = v acc + (((xs.map fun x => (x.map (v ∘ read)).value).zip (bs.map v)).map
        fun p => p.1 * p.2).sum := by
  induction xs generalizing acc bs with
  | nil => exact Sound.pure (by simp)
  | cons x xs ih =>
    cases bs with
    | nil => exact Sound.bind (sound_guard false) fun _ f => absurd f (by simp)
    | cons b bs =>
      refine Sound.bind (form_sound h _ _) fun w hw => Sound.bind (sound_mul h _ _) fun t ht =>
        Sound.bind (sound_add h _ _) fun a ha => (ih a bs).mono fun r hr => ?_
      refine ⟨by simpa using hr.1, ?_⟩
      rw [hr.2, ha, ht, hw]
      simp [add_assoc]

omit h in
theorem weights_table (p : List E) :
    zkm_recursion_circuit.logup.weights p = (List.range (2 ^ p.length)).map (Lib.LogUp.eqWeight p) := by
  rw [← Lib.LogUp.eqTable_eq, zkm_recursion_circuit.logup.weights, Lib.LogUp.eqTable]
  congr 1
  funext ws x
  rw [zkm_recursion_circuit.logup.expand]
  congr 1
  exact List.map_congr_left fun w _ => by ring

omit h in
theorem sum_zip (ws xs : List E) (le : xs.length ≤ ws.length) :
    ∑ i ∈ Finset.range ws.length, ws[i]?.getD 0 * xs[i]?.getD 0 =
      ((xs.zip ws).map fun p => p.1 * p.2).sum := by
  induction ws generalizing xs with
  | nil => cases xs <;> simp at le ⊢
  | cons w ws ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    cases xs with
    | nil => simp
    | cons x xs =>
      have := ih xs (by simpa using le)
      simp only [List.getElem?_cons_succ, this, List.getElem?_cons_zero, Option.getD_some,
        List.zip_cons_cons, List.map_cons, List.sum_cons]
      ring

omit h in
/-- The denominator from the equality table of the seeds. -/
theorem denominator_zip (α : E) (seeds : List E) (x : fraction.Lookup E)
    (le : x.values.length + 1 ≤ 2 ^ seeds.length) :
    x.denominator α seeds = α + ((((x.kind : E) :: x.values.map Form.value).zip
      (zkm_recursion_circuit.logup.weights seeds)).map fun p => p.1 * p.2).sum := by
  have len : (zkm_recursion_circuit.logup.weights seeds).length = 2 ^ seeds.length := by
    rw [weights_table]; simp
  rw [Lookup.denominator, Lib.LogUp.fingerprint, ← sum_zip _ _ (by rw [len]; simpa using le), len]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [weights_table]
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  cases i <;> simp [Lookup.slots]

theorem fraction_sound (α : Nat) (βs : List Nat) (read : Col → Nat) (x : fraction.Lookup Col)
    (seeds : List E) (hβ : βs.map v = zkm_recursion_circuit.logup.weights seeds) :
    Sound (equations.fraction α βs read x : Look e (Nat × Nat)) fun r =>
      (v r.1, v r.2) = (x.map (v ∘ read)).native (v α) seeds := by
  refine Sound.bind (form_sound h _ _) fun n hn => ?_
  cases βs with
  | nil => exact Sound.bind (sound_guard false) fun _ f => absurd f (by simp)
  | cons b bs =>
    refine Sound.bind (sound_con h _) fun k hk => Sound.bind (sound_mul h _ _) fun t ht =>
      Sound.bind (sound_add h _ _) fun a ha => Sound.bind (message_sound h _ _ _ _) fun d hd =>
      Sound.pure ?_
    have len : (b :: bs).length = 2 ^ seeds.length := by
      have := congrArg List.length hβ
      rw [weights_table] at this
      simpa using this
    rw [Lookup.native, denominator_zip _ _ _ (by
      have := hd.1
      simp only [List.length_cons] at len
      simp only [Lookup.map, List.length_map]; omega), ← hβ]
    refine Prod.ext hn ?_
    change v d = _
    rw [hd.2, ha, ht, hk]
    simp only [Lookup.map, List.map_cons, List.zip_cons_cons, List.sum_cons, List.map_map,
      Function.comp_def]
    ring

/-! The leaves -/

theorem signed_sound (b : Bool) (n : Nat) :
    Sound (signed b n : Look e Nat) fun r => v r = if b then v n else -v n := by
  cases b
  · exact sound_neg h _ _
  · exact Sound.pure rfl

theorem chipLeaves_sound (α : Nat) (βs : List Nat) {nul one geq : Nat} (h0 : v nul = 0) (h1 : v one = 1)
    (read : Col → Nat) (ns ds : List Nat) (xs : List (fraction.Lookup Col)) (seeds degree point : List E)
    (hβ : βs.map v = zkm_recursion_circuit.logup.weights seeds) (hg : v geq = fullGeq degree point) :
    Sound (chipLeaves α βs one geq read (fun _ => nul) ns ds xs : Look e (List Nat × List Nat)) fun r =>
      let ps := xs.map fun x => adjust point (leaf (v α) seeds degree (v ∘ read) x)
      r.1.map v = (ps.map Prod.fst).reverse ++ ns.map v ∧
        r.2.map v = (ps.map Prod.snd).reverse ++ ds.map v := by
  induction xs generalizing ns ds with
  | nil => exact Sound.pure ⟨rfl, rfl⟩
  | cons x xs ih =>
    refine Sound.bind (fraction_sound h α βs read x seeds hβ) fun r hr => ?_
    refine Sound.bind (fraction_sound h α βs (fun _ => nul) x seeds hβ) fun p hp => ?_
    have zero : (v ∘ fun _ : Col => nul) = fun _ => (0 : E) := by funext c; exact h0
    rw [zero] at hp
    refine Sound.bind (sound_mul h _ _) fun t ht => Sound.bind (sound_sub h _ _) fun n hn =>
      Sound.bind (signed_sound h _ _) fun n' hn' => Sound.bind (sound_sub h _ _) fun d hd =>
      Sound.bind (sound_mul h _ _) fun d' hd' => Sound.bind (sound_add h _ _) fun d'' hd'' =>
      (ih (n' :: ns) (d'' :: ds)).mono fun res hres => ?_
    have pair : (v n', v d'') = adjust point (leaf (v α) seeds degree (v ∘ read) x) := by
      have r1 := congrArg Prod.fst hr
      have r2 := congrArg Prod.snd hr
      have p1 := congrArg Prod.fst hp
      have p2 := congrArg Prod.snd hp
      simp only at r1 r2 p1 p2
      rw [hn', hn, ht, hd'', hd', hd, hg, h1, r1, r2, p1, p2]
      rfl
    have f := congrArg Prod.fst pair
    have s := congrArg Prod.snd pair
    simp only at f s
    refine ⟨?_, ?_⟩
    · rw [hres.1]; simp [f]
    · rw [hres.2]; simp [s]

omit h in
theorem read_cells {nul : Nat} (h0 : v nul = 0) (s : Source) :
    v ∘ s.read nul = Col.read (cells (s.prep.map v)) (cells (s.main.map v)) := by
  have get : ∀ (xs : List Nat) (i : Nat), v (xs.getD i nul) = (xs.map v).getD i 0 := fun xs i => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases xs[i]? <;> simp [h0]
  funext c
  cases c with
  | prep i => exact get _ _
  | main i => exact get _ _

theorem leaves_sound (α : Nat) (βs : List Nat) {nul one : Nat} (h0 : v nul = 0) (h1 : v one = 1)
    (rpoint ns ds : List Nat) (ss : List Source) (seeds : List E)
    (hβ : βs.map v = zkm_recursion_circuit.logup.weights seeds) :
    Sound (equations.leaves α βs nul one rpoint ns ds ss : Look e (List Nat × List Nat)) fun r =>
      let es := ss.flatMap (Source.leaves v (v α) seeds)
      let ps := es.map (adjust (rpoint.map v).reverse)
      r.1.map v = (ps.map Prod.fst).reverse ++ ns.map v ∧
        r.2.map v = (ps.map Prod.snd).reverse ++ ds.map v ∧
        ∀ x ∈ es, x.degree.length = rpoint.length := by
  induction ss generalizing ns ds with
  | nil => exact Sound.pure ⟨rfl, rfl, by simp⟩
  | cons s ss ih =>
    refine Sound.bind (sound_guard _) fun _ hlen => Sound.bind (geqFrom_sound h h1 _ _ _) fun g hg => ?_
    have hg : v g = fullGeq (s.degree.map v) (rpoint.map v).reverse := by
      rw [hg, fullGeq, h1, List.reverse_reverse, List.map_reverse]
    refine Sound.bind (chipLeaves_sound h α βs h0 h1 (s.read nul) ns ds s.lookups seeds
      (s.degree.map v) _ hβ hg) fun r hr => (ih r.1 r.2).mono fun res hres => ?_
    rw [read_cells h0] at hr
    have split : (s :: ss).flatMap (Source.leaves v (v α) seeds) =
        s.leaves v (v α) seeds ++ ss.flatMap (Source.leaves v (v α) seeds) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hres.1, hr.1, split]; simp [Source.leaves, Function.comp_def]
    · rw [hres.2.1, hr.2, split]; simp [Source.leaves, Function.comp_def]
    · intro x hx
      rw [split, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        simpa [leaf] using hlen
      · exact hres.2.2 x hx

omit h in
theorem leaves_length (α : E) (seeds : List E) (ss : List Source) :
    (ss.flatMap (Source.leaves v α seeds)).length = (ss.map fun s => s.lookups.length).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [Source.leaves, ih]

omit [Field E] h in
theorem zip_self (xs : List E) : ∀ p ∈ xs.zip xs, p.1 = p.2 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa using ih

/-! The public values -/

theorem publics_sound (α : Nat) (βs : List Nat) {nul : Nat} (h0 : v nul = 0) (read : Col → Nat)
    (acc : Nat) (xs : List (fraction.Lookup Col)) (seeds : List E)
    (hβ : βs.map v = zkm_recursion_circuit.logup.weights seeds) :
    Sound (publics α βs nul read acc xs : Look e Nat) fun r =>
      v r = v acc + (xs.map fun x =>
        let f := (x.map (v ∘ read)).native (v α) seeds
        (if x.send then 1 else -1) * (f.1 / f.2)).sum := by
  induction xs generalizing acc with
  | nil => exact Sound.pure (by simp)
  | cons x xs ih =>
    refine Sound.bind (fraction_sound h α βs read x seeds hβ) fun f hf => ?_
    refine Sound.bind (sound_ne h _ _) fun _ hd => Sound.bind (sound_quot h _ _) fun q hq =>
      Sound.bind (sound_op h _ _ _) fun a ha => (ih a).mono fun r hr => ?_
    rw [h0] at hd
    have hq : v q = v f.1 / v f.2 := by rw [eq_div_iff hd, mul_comm]; exact hq
    have h1 := congrArg Prod.fst hf
    have h2 := congrArg Prod.snd hf
    simp only at h1 h2
    rw [hr, ha, List.map_cons, List.sum_cons]
    dsimp only
    rw [← h1, ← h2, ← hq]
    cases x.send
    · simp only [Bool.false_eq_true, ↓reduceIte, Lib.StraightLine.apply]; ring
    · simp only [↓reduceIte, Lib.StraightLine.apply]; ring

theorem digest_sound (α : Nat) (seeds values : List Nat) (xs : List (fraction.Lookup Col)) (d : Nat) :
    Sound (equations.digest α seeds values xs d : Look e Unit) fun _ =>
      v d = publicDigest (v α) (seeds.map v) (values.map v) xs := by
  refine Sound.bind (sound_zero h) fun nul h0 => Sound.bind (sound_one h) fun one h1 =>
    Sound.bind (ones_sound h h1 _) fun βs hβ =>
    Sound.bind (publics_sound h α βs h0 _ _ xs _ hβ) fun r hr => (sound_guard _).mono fun _ hg => ?_
  have same : r = d := by simpa using hg
  rw [← same, hr, h0, zero_add, publicDigest, read_cells h0]
  have none : equations.cells ((Source.mk [] [] values []).prep.map v) = fun _ => (0 : E) := by
    funext i; simp [equations.cells]
  rw [none]

/-- The steps of `logup` are the LogUp equations on the native fractions. -/
theorem logup_sound (k height : Nat) (α : Nat) (seeds : List Nat) (t : Logup.Table Nat)
    (rs : List (Layer Nat)) (row : List Nat) (ss : List Source) :
    Sound (equations.logup k height α seeds t rs row ss : Look e Unit) fun _ =>
      Local k height (mapTable v t) (rs.map (mapLayer v)) (row.map v)
        (ss.flatMap (Source.leaves v (v α) (seeds.map v))) := by
  refine Sound.bind (sound_guard _) fun _ hg => ?_
  generalize hc : (ss.map fun s => s.lookups.length).sum = count at hg ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := hg
  refine Sound.bind (sound_zero h) fun nul h0 => Sound.bind (sound_one h) fun one h1 =>
    Sound.bind (fractions_sound h h0 _ _ _) fun f hf => Sound.bind (sound_neg h _ _) fun d hd =>
    Sound.bind (sound_eq h _ _) fun _ hfd => Sound.bind (ones_sound h h1 _) fun ws hws =>
    Sound.bind (dot_sound h _ _ _) fun n hn => Sound.bind (dot_sound h _ _ _) fun d' hd' =>
    Sound.bind (layers_sound h k h1 _ _) fun s hs => Sound.bind (sound_guard _) fun _ hl =>
    Sound.bind (equal_sound h _ _) fun _ hrow => Sound.bind (ones_sound h h1 _) fun βs hβ =>
    Sound.bind (leaves_sound h α βs h0 h1 _ _ _ ss _ hβ) fun r hr =>
    Sound.bind (ones_sound h h1 _) fun ws' hws' => Sound.bind (dot_sound h _ _ _) fun n' hn' =>
    Sound.bind (dot_sound h _ _ _) fun d'' hd'' => Sound.bind (sound_eq h _ _) fun _ hen =>
    (sound_eq h _ _).mono fun _ hed => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨l1, l2⟩, l3⟩ := hl
  have lens := leaves_length (v := v) (v α) (seeds.map v) ss
  rw [hc] at lens
  have split : sums ((mapTable v t).nums.length / 2) (mapTable v t).flags (mapTable v t).entries =
      (((t.nums.map v).zip (t.dens.map v)).foldl (fun a (n, d) => a + n / d) 0, 0) := by
    have flags : (mapTable v t).flags = List.replicate count false := g3
    rw [flags]
    exact sums_local _ count _ 0 0
  have run : runTable k (mapTable v t) 0 (rs.map (mapLayer v)) (mapState v s) := by
    refine ⟨⟨?_, .inr ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [mapTable, g3, List.length_replicate, List.length_map, g5]
      rw [Nat.pow_succ]; omega
    · simp [mapTable, g3, List.mem_replicate]
    · exact hf.2
    · refine (congrArg Prod.fst split).trans ?_
      change _ = -v t.digest
      rw [← hd, ← hfd, hf.1, h0]
    · simpa [mapTable] using g4
    · simpa [mapTable, g4] using g5
    · simpa [mapTable, g4] using g6
    · exact congrArg Prod.snd split
    · have start : mapState v ⟨n, d', t.point⟩ = ⟨evaluate (mapTable v t).nums (mapTable v t).point,
          evaluate (mapTable v t).dens (mapTable v t).point, (mapTable v t).point⟩ := by
        simp only [mapState, mapTable, evaluate, hn, hd', h0, hws]
      rw [start] at hs
      exact hs
  have leaf : checkLeaves k height (mapState v s) (row.map v)
      (ss.flatMap (Source.leaves v (v α) (seeds.map v))) := by
    have hp : ((s.point.map v).take k).length = k := by rw [← List.map_take, List.length_map]; exact l3
    have ht : ((s.point.map v).drop k).length = height := by
      rw [← List.map_drop, List.length_map]; exact l1
    have ext : (((s.point.drop k) ++ [nul]).map v).reverse = 0 :: ((s.point.map v).drop k).reverse := by
      simp [h0]
    have width : ((ss.flatMap (Source.leaves v (v α) (seeds.map v))).map
        (adjust (0 :: ((s.point.map v).drop k).reverse))).length = count := by
      rw [List.length_map, lens]
    have side : ∀ (pad : Nat) (f : E × E → E) (xs : List Nat), xs.map v =
        (((ss.flatMap (Source.leaves v (v α) (seeds.map v))).map
          (adjust (0 :: ((s.point.map v).drop k).reverse))).map f).reverse →
        (xs.reverse ++ List.replicate (2 ^ k - count) pad).map v =
          resize (2 ^ ((s.point.map v).take k).length) (((ss.flatMap (Source.leaves v (v α)
            (seeds.map v))).map (adjust (0 :: ((s.point.map v).drop k).reverse))).map f) (v pad) := by
      intro pad f xs hx
      rw [List.map_append, List.map_reverse, hx, List.reverse_reverse, resize, hp, List.length_map,
        width, List.take_of_length_le (by rw [List.length_map, width]; exact g7), List.map_replicate]
    rw [ext] at hr
    refine ⟨?_, ht, ?_, ?_, ?_, ?_, ?_⟩
    · change (s.point.map v).length = _
      rw [← List.take_append_drop k (s.point.map v), List.length_append, hp, ht]
    · change (row.map v).length = ((s.point.map v).drop k).length
      rw [ht, List.length_map]; exact l2
    · change ∀ pair ∈ (row.map v).zip ((s.point.map v).drop k), _
      rw [hrow, List.map_drop]
      exact zip_self _
    · intro x hx
      rw [hr.2.2 x hx]
      simp [mapState]
    · change v s.num = _
      rw [hen, hn', hws', h0, side nul Prod.fst r.1 (by rw [hr.1]; simp), h0]
      simp only [mapState, List.map_take, evaluate]
    · change v s.den = _
      rw [hed, hd'', hws', h0, side one Prod.snd r.2 (by rw [hr.2.1]; simp), h1]
      simp only [mapState, List.map_take, evaluate]
  obtain ⟨bal, red⟩ := (Proofs.Ziren.ZkmRecursionCircuit.run_table_iff ..).mp run
  refine ⟨?_, g2, by simpa using g1.symm, bal, mapState v s, red, ?_⟩
  · change t.flags = _
    rw [g3, ← lens]
    have all : ∀ x ∈ ss.flatMap (Source.leaves v (v α) (seeds.map v)), x.isGlobal = false := by
      intro x hx
      obtain ⟨y, -, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
      rfl
    exact (List.eq_replicate_iff.mpr ⟨by simp, fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      exact all x hx⟩).symm
  · exact (Proofs.Ziren.ZkmRecursionCircuit.leaves_iff k height _ _ _ (by rw [lens]; exact g7)
      leaf.1).mp leaf

end Proofs.Ziren.ZkmRecursionCore.Equations
