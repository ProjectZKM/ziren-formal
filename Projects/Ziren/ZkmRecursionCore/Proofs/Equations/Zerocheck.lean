module

public import Projects.Ziren.ZkmRecursionCore.Model.Equations.Values
public import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Look
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Zerocheck
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A program in which `zerocheck` finds its steps makes the assertions of the reviewed zerocheck. -/
namespace Proofs.Ziren.ZkmRecursionCore.Equations
open Spec.Ziren Spec.Ziren.Zero zkm_recursion_core zkm_recursion_core.equations
open zkm_recursion_circuit.machine zkm_recursion_circuit.logup zkm_recursion_circuit.skip
open zkm_recursion_circuit.zerocheck

variable {E : Type} [Field E] {e : Env} {v : Nat → E} (h : Valued e v)
include h

/-! Polynomials and points -/

theorem total_sound (acc : Nat) (xs : List Nat) :
    Sound (total acc xs : Look e Nat) fun r => v r = v acc + (xs.map v).sum := by
  induction xs generalizing acc with
  | nil => exact Sound.pure (by simp)
  | cons x xs ih =>
    refine Sound.bind (sound_add h _ _) fun a ha => (ih a).mono fun r hr => ?_
    rw [hr, ha, List.map_cons, List.sum_cons, add_assoc]

theorem hornerFrom_sound (x acc : Nat) (cs : List Nat) :
    Sound (hornerFrom x acc cs : Look e Nat) fun r =>
      v r = (cs.map v).foldl (fun a c => a * v x + c) (v acc) := by
  induction cs generalizing acc with
  | nil => exact Sound.pure rfl
  | cons c cs ih =>
    refine Sound.bind (sound_mul h _ _) fun t ht => Sound.bind (sound_add h _ _) fun a ha =>
      (ih a).mono fun r hr => ?_
    rw [hr, ha, ht, List.map_cons, List.foldl_cons]

theorem evalAt_sound (x : Nat) (cs : List Nat) :
    Sound (evalAt x cs : Look e Nat) fun r => v r = horner (v x) (cs.map v) := by
  refine Sound.bind (sound_zero h) fun z hz => (hornerFrom_sound h x z _).mono fun r hr => ?_
  rw [hr, hz, horner, List.map_reverse]

theorem ends_sound (cs : List Nat) :
    Sound (ends cs : Look e Nat) fun r => v r = endpoints (cs.map v) := by
  refine Sound.bind (sound_zero h) fun z hz => Sound.bind (total_sound h _ _) fun s hs =>
    (sound_add h _ _).mono fun r hr => ?_
  rw [hr, hs, hz, endpoints, zero_add]
  cases cs <;> simp [hz]

omit h in
/-- The equations of `rounds`. -/
def Chain (y : E) : E → List (Round E) → Prop
  | claim, [] => claim = y
  | claim, r :: rs => endpoints r.coeffs = claim ∧ Chain y (horner r.alpha r.coeffs) rs

theorem rounds_sound (y claim : Nat) (rs : List (Round Nat)) :
    Sound (rounds y claim rs : Look e Unit) fun _ => Chain (v y) (v claim) (rs.map (mapRound v)) := by
  induction rs generalizing claim with
  | nil => exact sound_eq h _ _
  | cons r rs ih =>
    refine Sound.bind (ends_sound h _) fun a ha => Sound.bind (sound_eq h _ _) fun _ hb =>
      Sound.bind (evalAt_sound h _ _) fun c hc => (ih c).mono fun _ hr => ?_
    exact ⟨ha.symm.trans hb, hc ▸ hr⟩

omit h in
theorem replay_of {y claim : E} {point acc : List E} {rs : List (Round E)}
    (hc : Chain y claim rs) (hp : (rs.map Round.alpha).reverse ++ acc = point) :
    replay true point y acc claim rs := by
  induction rs generalizing acc claim with
  | nil => exact ⟨by simpa using hp, hc⟩
  | cons r rs ih => exact ⟨hc.1, ih hc.2 (by simpa using hp)⟩

theorem equal_sound (xs ys : List Nat) :
    Sound (equal xs ys : Look e Unit) fun _ => xs.map v = ys.map v := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Sound.pure rfl
    | cons y ys => exact (sound_guard false).mono fun _ f => absurd f (by simp)
  | cons x xs ih =>
    cases ys with
    | nil => exact (sound_guard false).mono fun _ f => absurd f (by simp)
    | cons y ys =>
      refine Sound.bind (sound_eq h _ _) fun _ hx => (ih ys).mono fun _ hs => ?_
      rw [List.map_cons, List.map_cons, hx, hs]

theorem eqFrom_sound {one : Nat} (h1 : v one = 1) (acc : Nat) (xs ys : List Nat) :
    Sound (eqFrom one acc xs ys : Look e Nat) fun r =>
      v r = ((xs.map v).zip (ys.map v)).foldl (fun z (x, y) => z * ((1 - x) * (1 - y) + x * y)) (v acc) := by
  induction xs generalizing acc ys with
  | nil => cases ys <;> exact Sound.pure rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact Sound.pure rfl
    | cons y ys =>
      refine Sound.bind (sound_sub h _ _) fun a ha => Sound.bind (sound_sub h _ _) fun b hb =>
        Sound.bind (sound_mul h _ _) fun ab hab => Sound.bind (sound_mul h _ _) fun xy hxy =>
        Sound.bind (sound_add h _ _) fun f hf => Sound.bind (sound_mul h _ _) fun c hc =>
        (ih c ys).mono fun r hr => ?_
      rw [hr, hc, hf, hab, hxy, ha, hb, h1]
      rfl

theorem geqFrom_sound {one : Nat} (h1 : v one = 1) (acc : Nat) (hs xs : List Nat) :
    Sound (geqFrom one acc hs xs : Look e Nat) fun r =>
      v r = ((hs.map v).zip (xs.map v)).foldl
        (fun acc (h, x) => ((1 - x) * (1 - h) + x * h) * acc + x * (1 - h)) (v acc) := by
  induction hs generalizing acc xs with
  | nil => cases xs <;> exact Sound.pure rfl
  | cons b hs ih =>
    cases xs with
    | nil => exact Sound.pure rfl
    | cons x xs =>
      refine Sound.bind (sound_sub h _ _) fun a ha => Sound.bind (sound_sub h _ _) fun b hb =>
        Sound.bind (sound_mul h _ _) fun ab hab => Sound.bind (sound_mul h _ _) fun xh hxh =>
        Sound.bind (sound_add h _ _) fun f hf => Sound.bind (sound_mul h _ _) fun fa hfa =>
        Sound.bind (sound_mul h _ _) fun xb hxb => Sound.bind (sound_add h _ _) fun c hc =>
        (ih c xs).mono fun r hr => ?_
      rw [hr, hc, hfa, hxb, hf, hab, hxh, ha, hb, h1]
      rfl

/-! The univariate skip -/

theorem squares_sound (z n : Nat) :
    Sound (squares z n : Look e Nat) fun r => v r = v z ^ 2 ^ n := by
  induction n generalizing z with
  | zero => exact Sound.pure (by simp)
  | succ n ih =>
    refine Sound.bind (sound_mul h _ _) fun y hy => (ih y).mono fun r hr => ?_
    rw [hr, hy, ← pow_two, ← pow_mul, pow_succ']

theorem weights_sound (z vanish : Nat) (domain : List (Nat × Nat))
    (off : ∀ p ∈ domain, v z - (p.1 : E) ≠ 0) :
    Sound (weights z vanish domain : Look e (List Nat)) fun qs =>
      qs.map v = domain.map fun p => v vanish * (p.2 : E) / (v z - p.1) := by
  induction domain with
  | nil => exact Sound.pure rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at off
    refine Sound.bind (sound_con h _) fun k hk => Sound.bind (sound_mul h _ _) fun n hn =>
      Sound.bind (sound_con h _) fun w hw => Sound.bind (sound_sub h _ _) fun d hd =>
      Sound.bind (sound_quot h _ _) fun q hq => Sound.bind (ih off.2) fun qs hqs => Sound.pure ?_
    rw [List.map_cons, List.map_cons, hqs]
    congr 1
    rw [hd, hn, hk, hw] at hq
    rw [eq_div_iff off.1, mul_comm]
    exact hq

theorem suffixes_sound (ws : List Nat) :
    Sound (suffixes ws : Look e (List Nat)) fun r => r.map v = suffix (ws.map v) := by
  induction ws with
  | nil => exact Sound.pure rfl
  | cons w ws ih =>
    refine Sound.bind ih fun s hs => ?_
    rw [List.map_cons, suffix, ← hs]
    cases s with
    | nil => exact Sound.pure (by simp)
    | cons a t =>
      refine Sound.bind (sound_add h _ _) fun b hb => Sound.pure ?_
      simp [hb]

theorem halve_sound (b : Nat) (n : Nat) (t : List Nat) (len : t.length = 2 * n) :
    Sound (halve b t : Look e (List Nat)) fun r => r.length = n ∧ ∀ i,
      (r.map v)[i]?.getD 0 = (t.map v)[2 * i]?.getD 0 +
        v b * ((t.map v)[2 * i + 1]?.getD 0 - (t.map v)[2 * i]?.getD 0) := by
  induction n generalizing t with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero len
    exact Sound.pure ⟨rfl, fun i => by simp⟩
  | succ n ih =>
    match t, len with
    | x :: y :: t, len =>
      refine Sound.bind (sound_sub h _ _) fun d hd => Sound.bind (sound_mul h _ _) fun p hp =>
        Sound.bind (sound_add h _ _) fun a ha =>
        Sound.bind (ih t (by simp only [List.length_cons] at len; omega)) fun s hs => Sound.pure ?_
      refine ⟨by rw [List.length_cons, hs.1], fun i => ?_⟩
      cases i with
      | zero => simp [ha, hp, hd]
      | succ i => simpa [Nat.mul_add] using hs.2 i
    | [_], len => simp at len; omega
    | [], len => simp at len

theorem select_sound (bs t : List Nat) (len : t.length = 2 ^ bs.length) :
    Sound (equations.select bs t : Look e Nat) fun r =>
      v r = zkm_recursion_circuit.skip.select (fun i => (t.map v)[i]?.getD 0) (bs.map v) 0 := by
  induction bs generalizing t with
  | nil =>
    refine Sound.bind (sound_zero h) fun z hz => Sound.pure ?_
    cases t with
    | nil => simp at len
    | cons a t => simp [zkm_recursion_circuit.skip.select]
  | cons b bs ih =>
    refine Sound.bind (halve_sound h b (2 ^ bs.length) t (by rw [len, List.length_cons, pow_succ']))
      fun s hs => (ih s hs.1).mono fun r hr => ?_
    rw [hr, List.map_cons, zkm_recursion_circuit.skip.select]
    congr 1
    funext i
    exact hs.2 i

theorem factor_sound {one : Nat} (h1 : v one = 1) (b : Bool) (x : Nat) :
    Sound (factor one b x : Look e Nat) fun f => v f = if b then v x else 1 - v x := by
  cases b
  · exact (sound_sub h _ _).mono fun f hf => by rw [hf, h1]; rfl
  · exact Sound.pure rfl

theorem vertex_sound {one : Nat} (h1 : v one = 1) (j i acc : Nat) (xs : List Nat) :
    Sound (vertex one j i acc xs : Look e Nat) fun r =>
      v r = ((xs.map v).zipIdx i).foldl (fun p (x, i) => p * if j.testBit i then x else 1 - x) (v acc) := by
  induction xs generalizing i acc with
  | nil => exact Sound.pure rfl
  | cons x xs ih =>
    refine Sound.bind (factor_sound h h1 _ _) fun f hf => Sound.bind (sound_mul h _ _) fun a ha =>
      (ih (i + 1) a).mono fun r hr => ?_
    rw [hr, ha, hf, List.map_cons, List.zipIdx_cons, List.foldl_cons]

theorem sharp_sound {one : Nat} (h1 : v one = 1) (xs : List Nat) (j acc : Nat) (ws : List Nat) :
    Sound (equations.sharp one xs j acc ws : Look e Nat) fun r =>
      v r = ((List.range' j ws.length).zip (ws.map v)).foldl (fun a (j, w) =>
        a + (xs.map v).zipIdx.foldl (fun p (x, i) => p * if j.testBit i then x else 1 - x) 1 * w)
        (v acc) := by
  induction ws generalizing j acc with
  | nil => exact Sound.pure rfl
  | cons w ws ih =>
    refine Sound.bind (vertex_sound h h1 _ _ _ _) fun a ha => Sound.bind (sound_mul h _ _) fun t ht =>
      Sound.bind (sound_add h _ _) fun b hb => (ih (j + 1) b).mono fun r hr => ?_
    rw [hr, hb, ht, ha, h1, List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons,
      List.foldl_cons]

/-! The zerocheck -/

theorem batch_sound (b pow acc : Nat) (xs : List Nat) :
    Sound (equations.batch b pow acc xs : Look e Nat) fun r =>
      v r = v acc + zkm_recursion_circuit.zerocheck.batch (v b) (v pow) (xs.map v) := by
  induction xs generalizing pow acc with
  | nil => exact Sound.pure (by simp [zkm_recursion_circuit.zerocheck.batch])
  | cons x xs ih =>
    refine Sound.bind (sound_mul h _ _) fun t ht => Sound.bind (sound_add h _ _) fun a ha =>
      Sound.bind (sound_mul h _ _) fun p hp => (ih p a).mono fun r hr => ?_
    rw [hr, ha, ht, hp, List.map_cons, zkm_recursion_circuit.zerocheck.batch, add_assoc]

theorem bits_sound {nul one : Nat} (h0 : v nul = 0) (h1 : v one = 1) (xs : List Nat) :
    Sound (equations.bits nul one xs : Look e Unit) fun _ => ∀ x ∈ xs.map v, x * (x - 1) = 0 := by
  induction xs with
  | nil => exact Sound.pure (by simp)
  | cons x xs ih =>
    refine Sound.bind (sound_sub h _ _) fun t ht => Sound.bind (sound_mul h _ _) fun u hu =>
      Sound.bind (sound_eq h _ _) fun _ hz => ih.mono fun _ hs => ?_
    rw [List.map_cons, List.forall_mem_cons]
    exact ⟨by rw [← h1, ← ht, ← hu, hz, h0], hs⟩

theorem top_sound {nul : Nat} (h0 : v nul = 0) (head : Nat) (xs : List Nat) :
    Sound (equations.top nul head xs : Look e Unit) fun _ => ∀ x ∈ xs.map v, x * v head = 0 := by
  induction xs with
  | nil => exact Sound.pure (by simp)
  | cons x xs ih =>
    refine Sound.bind (sound_mul h _ _) fun u hu => Sound.bind (sound_eq h _ _) fun _ hz =>
      ih.mono fun _ hs => ?_
    rw [List.map_cons, List.forall_mem_cons]
    exact ⟨by rw [← hu, hz, h0], hs⟩

omit h in
theorem headD_map {z : Nat} (hz : v z = 0) (xs : List Nat) : v (xs.headD z) = (xs.map v).headD 0 := by
  cases xs <;> simp [hz]

theorem chip_sound (height : Nat) (c : Zero.Chip Nat) :
    Sound (equations.chip height c : Look e Unit) fun _ => checkChip height (mapChip v c) := by
  refine Sound.bind (sound_guard _) fun _ hg => Sound.bind (sound_zero h) fun nul h0 =>
    Sound.bind (sound_one h) fun one h1 => Sound.bind (bits_sound h h0 h1 _) fun _ hb =>
    (top_sound h h0 _ _).mono fun _ ht => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  refine ⟨by simpa [mapChip] using hg.1.1, by simpa [mapChip] using hg.1.2, hb, ?_,
    by simpa [mapChip] using hg.2⟩
  rw [headD_map h0, List.map_tail] at ht
  exact ht

theorem chips_sound (height : Nat) (cs : List (Zero.Chip Nat)) :
    Sound (equations.chips height cs : Look e Unit) fun _ =>
      ∀ c ∈ cs.map (mapChip v), checkChip height c := by
  induction cs with
  | nil => exact Sound.pure (by simp)
  | cons c cs ih =>
    refine Sound.bind (chip_sound h _ _) fun _ hc => ih.mono fun _ hs => ?_
    rw [List.map_cons, List.forall_mem_cons]
    exact ⟨hc, hs⟩

theorem contribution_sound (cap weight : Nat) (suf hi : List Nat) (b : Nat) (c : Zero.Chip Nat)
    (ws row : List E) (hs : suf.map v = suffix ws) (len : suf.length = 16)
    (deg : 4 ≤ c.degree.length)
    (hw : v weight = zkm_recursion_circuit.skip.sharp ws (row.take 4) *
      eqEval (row.drop 4).reverse (hi.map v)) :
    Sound (contribution cap weight suf hi b c : Look e Nat) fun r =>
      v r = term cap ws row (hi.map v) (v b) (mapChip v c) := by
  refine Sound.bind (sound_zero h) fun nul h0 => Sound.bind (sound_one h) fun one h1 =>
    Sound.bind (select_sound h _ _ ?_) fun ρ hρ => Sound.bind (geqFrom_sound h h1 _ _ _) fun g hg =>
    Sound.bind (eqFrom_sound h h1 _ _ _) fun q hq => Sound.bind (sound_sub h _ _) fun r hr =>
    Sound.bind (sound_mul h _ _) fun re hre => Sound.bind (sound_sub h _ _) fun mask hmask =>
    Sound.bind (sound_mul h _ _) fun pad hpad => Sound.bind (sound_sub h _ _) fun air hair =>
    Sound.bind (batch_sound h _ _ _ _) fun o ho => Sound.bind (sound_add h _ _) fun s hsum =>
    (sound_mul h _ _).mono fun res hres => ?_
  · rw [len, List.length_reverse, List.length_drop]
    have : c.degree.length - (c.degree.length - 4) = 4 := by omega
    rw [this]
    rfl
  · rw [hres, hsum, hair, hpad, hmask, hre, hr, hρ, hg, hq, ho, h0, h1, hw, hs]
    simp only [term, skipGeq, fullGeq, eqEval, mapChip, Zero.low, Zero.high, List.map_reverse, List.map_take,
      List.map_drop, List.map_cons, List.map_append, List.length_map, h0, zero_add]

theorem contributions_sound (cap weight : Nat) (suf hi : List Nat) (b mix acc : Nat)
    (cs : List (Zero.Chip Nat)) (ws row : List E) (hs : suf.map v = suffix ws) (len : suf.length = 16)
    (deg : ∀ c ∈ cs, 4 ≤ c.degree.length)
    (hw : v weight = zkm_recursion_circuit.skip.sharp ws (row.take 4) *
      eqEval (row.drop 4).reverse (hi.map v)) :
    Sound (contributions cap weight suf hi b mix acc cs : Look e Nat) fun r =>
      v r = ((cs.map (mapChip v)).map (term cap ws row (hi.map v) (v b))).foldl
        (fun a c => a * v mix + c) (v acc) := by
  induction cs generalizing acc with
  | nil => exact Sound.pure rfl
  | cons c cs ih =>
    rw [List.forall_mem_cons] at deg
    refine Sound.bind (contribution_sound h cap weight suf hi b c ws row hs len deg.1 hw) fun t ht =>
      Sound.bind (sound_mul h _ _) fun a ha => Sound.bind (sound_add h _ _) fun a' ha' =>
      (ih a' deg.2).mono fun r hr => ?_
    rw [hr, ha', ha, ht]
    rfl

theorem claims_sound (cap b mix nul acc : Nat) (h0 : v nul = 0) (cs : List (Zero.Chip Nat)) :
    Sound (claims cap b mix nul acc cs : Look e Nat) fun r =>
      v r = ((cs.map (mapChip v)).map fun c => zkm_recursion_circuit.zerocheck.batch (v b) (v b)
        ((c.fullMain ++ c.fullPrep).take cap)).foldl (fun a c => a * v mix + c) (v acc) := by
  induction cs generalizing acc with
  | nil => exact Sound.pure rfl
  | cons c cs ih =>
    refine Sound.bind (batch_sound h _ _ _ _) fun t ht => Sound.bind (sound_mul h _ _) fun a ha =>
      Sound.bind (sound_add h _ _) fun a' ha' => (ih a').mono fun r hr => ?_
    rw [hr, ha', ha, ht, h0, zero_add, List.map_take, List.map_append]
    rfl

omit h in
theorem every_sum (i : Nat) (cs : List Nat) : ((every i cs).map v).sum = stride i (cs.map v) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [every, List.map_cons, stride]
    split <;> simp [ih]

theorem skip_sound (claim y : Nat) (point : List Nat) (s : Round Nat) (rs : List (Round Nat)) :
    Sound (equations.skip claim y point s rs : Look e Unit) fun _ =>
      verifySkip (v claim) (v y) (point.map v) (mapRound v s) (rs.map (mapRound v)) := by
  refine Sound.bind (sound_guard _) fun _ hg => Sound.bind (sound_zero h) fun nul h0 =>
    Sound.bind (total_sound h _ _) fun t ht => Sound.bind (sound_con h _) fun k hk =>
    Sound.bind (sound_mul h _ _) fun d hd => Sound.bind (sound_eq h _ _) fun _ hc =>
    Sound.bind (evalAt_sound h _ _) fun c hv => Sound.bind (rounds_sound h _ _ _) fun _ hr =>
    (equal_sound h _ _).mono fun _ hp => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hg
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hg
  refine ⟨by simpa using g1, by simp [g2], by simpa [mapRound] using g3, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨r, m, rfl⟩ := List.mem_map.mp hr
    simpa [mapRound] using g4 r m
  · rw [← hc, hd, hk, ht, h0, zero_add, every_sum]
    simp [mapRound]
  · refine replay_of (by rw [hv] at hr; exact hr) ?_
    rw [← hp]
    simp [mapRound, Function.comp_def]

/-- The steps of `zerocheck` are the assertions of the reviewed verifier, for a list of the subgroup
of sixteen elements and their sixteenths. -/
theorem zerocheck_sound (ω : E) (root : IsPrimitiveRoot ω 16) (domain : List (Nat × Nat))
    (hd : (domain.map fun p => ((p.1 : E), (p.2 : E))) =
      (List.range 16).map fun j => (ω ^ j, ω ^ j * (16 : E)⁻¹))
    (height : Nat) (row : List Nat) (cs : List (Zero.Chip Nat)) (p : Zero.Proof Nat) :
    Sound (equations.zerocheck domain height row cs p : Look e Unit) fun _ =>
      verifyZero ω height (capacity cs) (row.map v) (cs.map (mapChip v)) (mapProof v p) := by
  refine Sound.bind (sound_guard _) fun _ hg => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none] at hg
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hg
  refine Sound.bind (sound_zero h) fun nul h0 =>
    Sound.bind (sound_one h) fun one h1 => Sound.bind (squares_sound h _ _) fun s hs =>
    Sound.bind (sound_ne h _ _) fun _ hne => Sound.bind (sound_sub h _ _) fun van hvan => ?_
  have hz : v (p.point.getLastD nul) = ((p.point.map v).getLast?.getD 0) := by
    rcases List.eq_nil_or_concat p.point with e | ⟨xs, x, e⟩ <;> rw [e] <;> simp [h0]
  rw [hz] at hs
  rw [hs, h1] at hne
  rw [hs, h1] at hvan
  generalize hzz : (p.point.map v).getLast?.getD 0 = z at hs hne hvan hz
  have size : domain.length = 16 := by simpa using congrArg List.length hd
  have mem : ∀ q ∈ domain, ∃ j, (q.1 : E) = ω ^ j ∧ (q.2 : E) = ω ^ j * (16 : E)⁻¹ := by
    intro q hq
    have := List.mem_map_of_mem (f := fun p : Nat × Nat => ((p.1 : E), (p.2 : E))) hq
    rw [hd] at this
    obtain ⟨j, -, e⟩ := List.mem_map.mp this
    exact ⟨j, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
  refine Sound.bind (weights_sound h _ _ domain fun q hq => ?_) fun ws hws => ?_
  · obtain ⟨j, e, -⟩ := mem q hq
    rw [hz, e]
    exact sub_ne_zero.mpr (Proofs.Ziren.ZkmRecursionCircuit.lagrange_eq ω z root
      (by rw [Proofs.Ziren.ZkmRecursionCircuit.square_eq]; exact hne) j).1
  have tab : ws.map v = zkm_recursion_circuit.skip.table ω z := by
    rw [hws, hvan, hz]
    have := congrArg (List.map fun q : E × E => (z ^ 2 ^ 4 - 1) * q.2 / (z - q.1)) hd
    rw [List.map_map, List.map_map] at this
    refine Eq.trans this (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp_apply, lagrange, Proofs.Ziren.ZkmRecursionCircuit.square_eq]
    norm_num
  have wlen : ws.length = 16 := by simpa [zkm_recursion_circuit.skip.table] using congrArg List.length tab
  refine Sound.bind (suffixes_sound h _) fun ss hss => Sound.bind (sharp_sound h h1 _ _ _ _) fun sh hsh =>
    Sound.bind (eqFrom_sound h h1 _ _ _) fun q hq => Sound.bind (sound_mul h _ _) fun weight hweight =>
    Sound.bind (chips_sound h _ _) fun _ hchips => ?_
  have slen : ss.length = 16 := by
    have := congrArg List.length hss
    have suf : ∀ l : List E, (suffix l).length = l.length := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => simp [suffix, ih]
    rw [List.length_map, suf, List.length_map, wlen] at this
    exact this
  have hw : v weight = zkm_recursion_circuit.skip.sharp (ws.map v) ((row.map v).take 4) *
      eqEval ((row.map v).drop 4).reverse ((p.point.take (p.point.length - 4)).map v) := by
    rw [hweight, hsh, hq, h0, h1, wlen, zkm_recursion_circuit.skip.sharp, eqEval, List.range_eq_range']
    simp only [List.map_take, List.map_drop, List.map_reverse]
  have deg : ∀ c ∈ cs, 4 ≤ c.degree.length := fun c hc => by
    have := (hchips _ (List.mem_map_of_mem hc)).2.2.2.2
    simp only [mapChip, List.length_map] at this
    omega
  refine Sound.bind (contributions_sound h _ _ _ _ _ _ _ cs (ws.map v) (row.map v) hss slen deg hw)
    fun value hvalue => Sound.bind (sound_eq h _ _) fun _ hval =>
    Sound.bind (claims_sound h _ _ _ _ _ h0 _) fun claim hclaim =>
    Sound.bind (sound_eq h _ _) fun _ hcl => (skip_sound h _ _ _ _ _).mono fun _ hskip => ?_
  refine ⟨by simpa using g1, by simpa [mapProof] using g2, hchips, hskip, ?_, ?_, ?_⟩
  · change square4 ((p.point.map v).getLast?.getD 0) ≠ 1
    rw [hzz, Proofs.Ziren.ZkmRecursionCircuit.square_eq]
    exact hne
  · simp only [mapProof, g3, Option.map_none, foldClaims]
    rw [hcl, hclaim, h0]
  · simp only [mapProof, g3, Option.map_none, foldClaims]
    rw [← hval, hvalue, h0, hzz, tab, List.length_map, List.map_take]

end Proofs.Ziren.ZkmRecursionCore.Equations
