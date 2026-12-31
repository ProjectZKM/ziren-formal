import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Liveness

/-! The translated circuit accepts exactly the inputs on which the tape
succeeds. -/
open BitcoinTape
open whir_gc.binary_tape
open Plonky3Lean.Spec.KoalaBear

namespace BitcoinTape

/-- The low bits of a value. The circuit has input wires for these bits only. -/
def Elt.low (w : Nat) (x : Elt) : Elt := ofBits 128 ((bitsOf x).take w)

section
variable {s : Build}

theorem fresh_wires_does (bs : List Bool) : Does (freshWires bs) s fun t ws => Rds t ws bs := by
  induction bs generalizing s with
  | nil => exact .pure .nil
  | cons b bs ih =>
    exact .bind (fresh_does b) fun w t _ hw => .bind ih fun ws u le r => .pure (.cons (hw.1.mono le) r)

/-- The wires of each variable carry a value. Canonical flags are correct as
long as every earlier operation succeeded. -/
private structure Carries (s : Build) (e : Env) (vals : List Elt) (b : Bool) : Prop where
  vars : List.Forall₂ (Holds s) e.vars vals
  flags : e.known.length = vals.length
  known : b = true → ∀ v, e.known.getD v false = true → (vals.getD v 0).toNat < KoalaBear.fieldSize
  ok : Rd s e.ok b

private theorem operand_wires (wf : s.WF) {vars : List (List Nat)} {vals : List Elt}
    (h : List.Forall₂ (Holds s) vars vals) {os : List Opd} (below : os.all (·.below vals.length) = true) :
    List.Forall₂ (Holds s) (os.map (·.wires vars)) (os.map (·.read vals)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro o ho
  cases o with
  | const c => exact constant_rds c wf
  | var v =>
    have hv : v < vals.length := of_decide_eq_true (List.all_eq_true.mp below _ ho)
    have hw : v < vars.length := by rw [h.length_eq]; exact hv
    simp only [Opd.wires, Opd.read]
    rw [List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ hw]
    exact h.get hw hv

private theorem zeros_hold (wf : s.WF) (n : Nat) :
    List.Forall₂ (Holds s) (List.replicate n (pad [])) (List.replicate n (0 : Elt)) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons (pad_nil wf) ih

private theorem known_append {vals ys : List Elt} {ks : List Bool} {b : Bool} {n : Nat}
    (len : ks.length = vals.length) (hy : ys.length = n)
    (h : ∀ v, ks.getD v false = true → (vals.getD v 0).toNat < KoalaBear.fieldSize)
    (h' : b = true → ∀ y ∈ ys, y.toNat < KoalaBear.fieldSize) (v : Nat)
    (hv : (ks ++ List.replicate n b).getD v false = true) :
    ((vals ++ ys).getD v 0).toNat < KoalaBear.fieldSize := by
  by_cases lt : v < vals.length
  · rw [List.getD_append _ _ _ _ lt]
    rw [List.getD_append _ _ _ _ (by omega)] at hv
    exact h v hv
  · rw [List.getD_append_right _ _ _ _ (by omega)] at hv ⊢
    by_cases lt' : v - ks.length < n
    · rw [List.getD_eq_getElem _ _ (by simpa using lt'), List.getElem_replicate] at hv
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact h' hv _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hv
      cases hv

/-- KoalaBear results are canonical. -/
private theorem kb_canonical {inputs : Nat → Elt} {op : TOp} {xs ys : List Elt} (hk : op.isKb = true)
    (h : op.meaning inputs xs = some ys) : ∀ y ∈ ys, y.toNat < KoalaBear.fieldSize := by
  cases op with
  | kb k a b =>
    change binary xs _ = _ at h
    unfold binary at h
    split at h
    · obtain ⟨_, h⟩ := of_ite_some h
      subst h
      intro y hy
      rw [List.mem_singleton.mp hy, BitVec.toNat_ofNat]
      refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
      cases k <;> exact Nat.mod_lt _ (by decide)
    · cases h
  | _ => cases hk

variable {L : Library} (hL : L.Good)
include hL

private theorem gates_does (inputs : Nat → Elt) {op : TOp} (gate : ∀ n, op ≠ .input n) {e : Env}
    {vals : List Elt} {b : Bool} (h : Carries s e vals b) (fits : op.fits = true)
    (below : op.operands.all (·.below vals.length) = true) :
    Does (op.gates L e) s fun t e => ∃ c ys, Carries t e (vals ++ ys) (b && c) ∧ ys.length = op.defines ∧
      (b = true → op.meaning inputs (op.operands.map (·.read vals)) = if c then some ys else none) := by
  refine .wf fun wf => ?_
  refine .bind (emit_does hL inputs op fits gate (operand_wires wf h.vars below) (by simp) (by simp))
    fun r t le ⟨c, ys, ⟨bs, checks, all⟩, outs, len, value⟩ => ?_
  refine .bind (conjoin_does (h.ok.mono le) checks) fun ok u le' hok => .pure ?_
  rw [all] at hok
  have value' (hb : b = true) := value (by
    rw [Flags, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro o ho hk
    cases o with
    | var v => exact h.known hb v hk
    | const c => exact of_decide_eq_true hk)
  refine ⟨c, ys, ⟨?_, by simp [h.flags, len], fun hbc => ?_, hok⟩, len, value'⟩
  · exact List.rel_append (h.vars.imp fun _ _ h => (Holds.mono h le).mono le')
      (outs.imp fun _ _ h => Holds.mono h le')
  · obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp hbc
    have m := value' hb
    rw [hc, ite_eq_left rfl] at m
    exact fun v hv => known_append h.flags len (h.known hb) (fun hk => kb_canonical hk m) v hv

/-- From wires for the values so far, the output wire is one exactly when it
was one before and the remaining live operations succeed. -/
private theorem translate_from (inputs : Nat → Elt) (width : Nat → Nat) (ops : List TOp)
    (live : List Bool) {e : Env} {vals : List Elt} {b : Bool} (h : Carries s e vals b)
    (hw : wellFormedFrom vals.length ops = true) :
    Does (translateFrom L inputs width ops live e) s fun t e =>
      Rd t e.ok (b && (runLive (fun n => (inputs n).low (width n)) ops live vals).isSome) := by
  induction ops generalizing s live e vals b with
  | nil => exact .pure (by simpa [runLive] using h.ok)
  | cons op ops ih =>
    cases live with
    | nil => exact .pure (by simpa [runLive] using h.ok)
    | cons here live =>
      rw [wellFormedFrom, Bool.and_eq_true, Bool.and_eq_true] at hw
      obtain ⟨⟨fits, below⟩, hw⟩ := hw
      refine .wf fun wf => ?_
      cases here with
      | false =>
        have next : Carries s ⟨e.vars ++ List.replicate op.defines (pad []),
            e.known ++ List.replicate op.defines false, e.ok⟩
            (vals ++ List.replicate op.defines 0) b :=
          ⟨List.rel_append h.vars (zeros_hold wf _), by simp [h.flags],
            fun hb v hv => known_append h.flags (by simp) (h.known hb) (fun h => by cases h) v hv, h.ok⟩
        have r := ih live next (by simpa using hw)
        rw [runLive, ite_eq_right (by decide)]
        exact r
      | true =>
        rw [runLive, ite_eq_left rfl]
        by_cases gate : ∀ n, op ≠ .input n
        · have step : op.step L inputs width true e = op.gates L e := by
            cases op with
            | input n => exact absurd rfl (gate n)
            | _ => rfl
          rw [translateFrom, step]
          refine .bind (gates_does hL (fun n => (inputs n).low (width n)) gate h fits below)
            fun e t _ ⟨c, ys, carries, len, value⟩ => ?_
          refine (ih live carries (by simpa [len] using hw)).mono fun e u _ r => ?_
          cases b with
          | false => exact r
          | true =>
            rw [value rfl]
            cases c with
            | false => exact r
            | true => exact r
        · obtain ⟨n, e'⟩ : ∃ n, op = .input n := by
            by_contra hn
            exact gate fun n e => hn ⟨n, e⟩
          subst e'
          refine .bind (P := fun t e => Carries t e (vals ++ [(inputs n).low (width n)]) b) ?_
            fun e t _ carries => ih live carries (by simpa [TOp.defines] using hw)
          refine .bind (fresh_wires_does _) fun ws t le hws => .wf fun wf => .pure ?_
          refine ⟨List.rel_append (h.vars.imp fun _ _ h => Holds.mono h le)
              (.cons (pad_holds wf hws (by simp)) .nil), by simp [h.flags], fun hb v hv => ?_, h.ok.mono le⟩
          exact known_append (n := 1) h.flags rfl (h.known hb) (fun h => by cases h) v hv

/-- The output wire of the circuit is one exactly when the tape accepts the
values on the input wires. -/
theorem translate_does (tape : List TOp) (hw : WellFormed tape) (inputs : Nat → Elt) :
    Does (translate L tape inputs) .empty fun t w =>
      Rd t w (runLive (fun n => (inputs n).low (inputWidth tape n)) tape (liveFrom 0 tape).1 []).isSome := by
  refine .wf fun wf => .bind (translate_from hL inputs (inputWidth tape) tape (liveFrom 0 tape).1
    (e := ⟨[], [], 1⟩) (vals := []) (b := true) ⟨.nil, rfl, fun _ v hv => by simp at hv, one_rd wf⟩ hw)
    fun e t _ r => .pure (by simpa using r)

/-- Every assignment that satisfies the circuit puts the verdict of the tape on
the output wire. -/
theorem translate_sound (tape : List TOp) (hw : WellFormed tape) (inputs : Nat → Elt)
    {v : Nat → Bool} (h : (translate L tape inputs .empty).2.Holds v) :
    v (translate L tape inputs .empty).1 = true ↔
      Accepts tape fun n => (inputs n).low (inputWidth tape n) := by
  obtain ⟨wf, _, lt, value⟩ := translate_does hL tape hw inputs (rfl : Build.empty.WF)
  rw [wf.unique h _ lt, value, accepts_live]

/-- Such an assignment exists. -/
theorem translate_satisfiable (tape : List TOp) (hw : WellFormed tape) (inputs : Nat → Elt) :
    ∃ v, (translate L tape inputs .empty).2.Holds v :=
  ⟨_, (translate_does hL tape hw inputs (rfl : Build.empty.WF)).1.holds⟩

end

end BitcoinTape
