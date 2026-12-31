import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Operations

/-! Omitting dead operations does not change whether a tape accepts. -/
open BitcoinTape
open Plonky3Lean.Spec.KoalaBear

namespace BitcoinTape

/-- Run the live operations only. A dead one defines zeros. -/
noncomputable def runLive (inputs : Nat → Elt) : List TOp → List Bool → List Elt → Option (List Elt)
  | op :: ops, live :: rest, vals =>
    if live then
      match op.meaning inputs (op.operands.map (·.read vals)) with
      | none => none
      | some out => runLive inputs ops rest (vals ++ out)
    else runLive inputs ops rest (vals ++ List.replicate op.defines 0)
  | _, _, vals => some vals

/-- One operation of a run with the values it defines. -/
theorem run_step {inputs : Nat → Elt} {op : TOp} {ops : List TOp} {vals out : List Elt}
    {r : Option (List Elt)} (h : op.meaning inputs (op.operands.map (·.read vals)) = some out)
    (rest : runFrom inputs ops (vals ++ out) = r) : runFrom inputs (op :: ops) vals = r := by
  rw [runFrom, h]; exact rest

theorem run_fail {inputs : Nat → Elt} {op : TOp} {ops : List TOp} {vals : List Elt}
    (h : op.meaning inputs (op.operands.map (·.read vals)) = none) :
    runFrom inputs (op :: ops) vals = none := by rw [runFrom, h]

private theorem unary_some {α : Type} {xs : List Elt} {f : Elt → Option α} {y : α}
    (h : unary xs f = some y) : ∃ x, xs = [x] ∧ f x = some y := by
  unfold unary at h
  split at h
  · exact ⟨_, rfl, h⟩
  · cases h

private theorem binary_some {α : Type} {xs : List Elt} {f : Elt → Elt → Option α} {y : α}
    (h : binary xs f = some y) : ∃ a b, xs = [a, b] ∧ f a b = some y := by
  unfold binary at h
  split at h
  · exact ⟨_, _, rfl, h⟩
  · cases h

private theorem ternary_some {α : Type} {xs : List Elt} {f : Elt → Elt → Elt → Option α} {y : α}
    (h : ternary xs f = some y) : ∃ a b c, xs = [a, b, c] ∧ f a b c = some y := by
  unfold ternary at h
  split at h
  · exact ⟨_, _, _, rfl, h⟩
  · cases h

private theorem quinary_some {α : Type} {xs : List Elt} {f : Elt → Elt → Elt → Elt → Elt → Option α}
    {y : α} (h : quinary xs f = some y) : ∃ s a b c d, xs = [s, a, b, c, d] ∧ f s a b c d = some y := by
  unfold quinary at h
  split at h
  · exact ⟨_, _, _, _, _, rfl, h⟩
  · cases h

theorem of_ite_some {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  split at h
  · exact ⟨‹_›, Option.some.inj h⟩
  · cases h

theorem of_ite_none {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : (if p then none else some a) = some b) : ¬p ∧ a = b := by
  split at h
  · cases h
  · exact ⟨‹_›, Option.some.inj h⟩

/-- What a successful operation says about its operands and results. -/
def Facts (inputs : Nat → Elt) (op : TOp) (xs out : List Elt) : Prop :=
  match op with
  | .input n => out = [inputs n]
  | .assertEq _ _ => ∃ x, xs = [x, x]
  | .toBytes _ => ∀ y ∈ out, y.toNat < 256
  | .blake3 _ | .byteBits _ => (∀ y ∈ out, y.toNat < 256) ∧ ∀ x ∈ xs, x.toNat < 256
  | .fromBytes _ => ∀ x ∈ xs, x.toNat < 256
  | .select .. => ∃ s x y, xs = [s, x, y] ∧ s.toNat < 2
  | .merkleNode .. => ∃ s rest, xs = s :: rest ∧ s.toNat < 2
  | .kb .. => ∀ x ∈ xs, x.toNat < 2^31
  | _ => True

theorem meaning_inv {inputs : Nat → Elt} {op : TOp} {xs out : List Elt}
    (h : op.meaning inputs xs = some out) : out.length = op.defines ∧ Facts inputs op xs out := by
  cases op with
  | input n =>
    have h := Option.some.inj h
    subst h; exact ⟨rfl, rfl⟩
  | add a b => obtain ⟨x, y, _, h⟩ := binary_some h; cases h; exact ⟨rfl, trivial⟩
  | mul a b =>
    obtain ⟨x, y, _, h⟩ := binary_some h
    rw [← Option.some.inj h]; exact ⟨rfl, trivial⟩
  | square a =>
    obtain ⟨x, _, h⟩ := unary_some h
    rw [← Option.some.inj h]; exact ⟨rfl, trivial⟩
  | inv a =>
    obtain ⟨x, _, h⟩ := unary_some h
    rw [← (of_ite_none h).2]; exact ⟨rfl, trivial⟩
  | assertEq a b =>
    obtain ⟨x, y, rfl, h⟩ := binary_some h
    obtain ⟨e, h⟩ := of_ite_some h
    rw [← h]; exact ⟨rfl, x, by rw [e]⟩
  | assertNonZero a =>
    obtain ⟨x, _, h⟩ := unary_some h
    rw [← (of_ite_none h).2]; exact ⟨rfl, trivial⟩
  | toBytes a =>
    obtain ⟨x, _, h⟩ := unary_some h
    rw [← Option.some.inj h]
    refine ⟨by simp [length_bytes, TOp.defines], fun y hy => ?_⟩
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt
  | fromBytes rs =>
    obtain ⟨hx, h⟩ := of_ite_some h
    rw [← h]; exact ⟨rfl, hx⟩
  | byteBits a =>
    obtain ⟨x, rfl, h⟩ := unary_some h
    obtain ⟨hx, h⟩ := of_ite_some h
    rw [← h]
    refine ⟨by simp [TOp.defines], fun y hy => ?_, fun z hz => List.mem_singleton.mp hz ▸ hx⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  | blake3 rs =>
    obtain ⟨hx, h⟩ := of_ite_some h
    rw [← h]
    refine ⟨by simp [digestBytes, TOp.defines], fun y hy => ?_, hx⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    rw [show 256 = 2^8 from rfl]
    refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
    change (ofBits 128 _).getLsbD j = false
    by_cases lt : j < 128
    · rw [getLsbD_ofBits _ _ lt, List.getD_eq_default _ _ (by simp; omega)]
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  | transpose rs =>
    have len : (columns xs).length = 128 := by simp [columns]
    exact ⟨(congrArg List.length (Option.some.inj h)).symm.trans len, trivial⟩
  | select a b c =>
    obtain ⟨s, x, y, rfl, h⟩ := ternary_some h
    obtain ⟨hs, h⟩ := of_ite_some h
    rw [← h]; exact ⟨rfl, s, x, y, rfl, hs⟩
  | blake3Slots rs len =>
    obtain ⟨_, h⟩ := of_ite_some h
    rw [← h]; exact ⟨rfl, trivial⟩
  | merkleNode q a b c d =>
    obtain ⟨s, a, b, c, d, rfl, h⟩ := quinary_some h
    obtain ⟨hs, h⟩ := of_ite_some h
    rw [← h]; exact ⟨rfl, s, _, rfl, hs⟩
  | kb k a b =>
    obtain ⟨x, y, rfl, h⟩ := binary_some h
    obtain ⟨⟨hx, hy⟩, h⟩ := of_ite_some h
    have p : KoalaBear.fieldSize < 2^31 := by decide
    rw [← h]
    refine ⟨rfl, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · rw [List.mem_singleton.mp hz]; omega

/-- An operation without a condition succeeds. -/
theorem pure_some (inputs : Nat → Elt) {op : TOp} (hp : op.isPure = true) {xs : List Elt}
    (len : xs.length = op.operands.length) : ∃ out, op.meaning inputs xs = some out := by
  cases op with
  | input | transpose => exact ⟨_, rfl⟩
  | add a b | mul a b => obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp len; exact ⟨_, rfl⟩
  | square a | toBytes a => obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len; exact ⟨_, rfl⟩
  | _ => cases hp

/-! ### Marked variables -/

theorem testBit_set (m v w : Nat) : (m ||| 1 <<< v).testBit w = (m.testBit w || decide (v = w)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem mark_testBit (m : Nat) (os : List Opd) (v : Nat) :
    (mark m os).testBit v = (m.testBit v || decide (.var v ∈ os)) := by
  induction os generalizing m with
  | nil => simp [mark]
  | cons o os ih =>
    cases o with
    | var w => rw [mark, ih, testBit_set]; by_cases h : w = v <;> simp [h, eq_comm (a := v)]
    | const c => rw [mark, ih]; simp

/-- Two lists of values agree on the marked variables. -/
private def Agree (needed : Nat) (vals vals' : List Elt) : Prop :=
  ∀ v, needed.testBit v = true → vals.getD v 0 = vals'.getD v 0

private theorem getD_append_same {xs ys zs : List Elt} (h : xs.length = ys.length) (v : Nat)
    (e : v < xs.length → xs.getD v 0 = ys.getD v 0) :
    (xs ++ zs).getD v 0 = (ys ++ zs).getD v 0 := by
  by_cases lt : v < xs.length
  · rw [List.getD_append _ _ _ _ lt, List.getD_append _ _ _ _ (by omega), e lt]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), h]

theorem live_run (inputs : Nat → Elt) (ops : List TOp) (base : Nat) {vals vals' : List Elt}
    (len : vals.length = base) (len' : vals'.length = base) (h : Agree (liveFrom base ops).2 vals vals') :
    (runFrom inputs ops vals).isSome = (runLive inputs ops (liveFrom base ops).1 vals').isSome := by
  induction ops generalizing base vals vals' with
  | nil => rfl
  | cons op ops ih =>
    unfold liveFrom at h ⊢
    simp only at h ⊢
    generalize hd : (!op.isPure || (List.range op.defines).any fun i =>
      (liveFrom (base + op.defines) ops).2.testBit (base + i)) = here at h ⊢
    rw [runFrom, runLive]
    cases here with
    | true =>
      rw [ite_eq_left rfl] at h ⊢
      have read : op.operands.map (·.read vals) = op.operands.map (·.read vals') := by
        refine List.map_congr_left fun o ho => ?_
        cases o with
        | const c => rfl
        | var v => exact h v (by rw [mark_testBit]; simp [ho])
      rw [read]
      cases hm : op.meaning inputs (op.operands.map (·.read vals')) with
      | none => rfl
      | some out =>
        have lo := (meaning_inv hm).1
        refine ih (base + op.defines) (by simp [len, lo]) (by simp [len', lo]) fun v hv => ?_
        exact getD_append_same (by omega) v fun _ => h v (by rw [mark_testBit, hv]; rfl)
    | false =>
      rw [ite_eq_right (by decide)] at h ⊢
      obtain ⟨hp, unread⟩ := Bool.or_eq_false_iff.mp hd
      obtain ⟨out, hm⟩ := pure_some inputs (op := op) (by simpa using hp)
        (xs := op.operands.map (·.read vals)) (by simp)
      rw [hm]
      have lo := (meaning_inv hm).1
      refine ih (base + op.defines) (by simp [len, lo]) (by simp [len']) fun v hv => ?_
      by_cases lt : v < base
      · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega), h v hv]
      · by_cases lt' : v < base + op.defines
        · have := List.any_eq_false.mp unread (v - base) (List.mem_range.mpr (by omega))
          rw [Nat.add_sub_cancel' (by omega)] at this
          exact absurd hv this
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

/-- A tape accepts exactly when its live operations succeed. -/
theorem accepts_live (tape : List TOp) (inputs : Nat → Elt) :
    Accepts tape inputs ↔ (runLive inputs tape (liveFrom 0 tape).1 []).isSome = true := by
  rw [Accepts, live_run inputs tape 0 rfl rfl (vals' := []) fun _ _ => rfl]

end BitcoinTape
