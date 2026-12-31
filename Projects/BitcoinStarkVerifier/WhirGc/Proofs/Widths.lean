import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Translate

/-! Values on which the tape succeeds fit the inferred input widths. The byte
inference looks through both data operands of a selection, although only one of
them reaches the output. The other operand needs a separate assumption. -/
open BitcoinTape

namespace BitcoinTape

/-- The operations with the number of variables defined before each. -/
def placed (base : Nat) : List TOp → List (Nat × TOp)
  | [] => []
  | op :: ops => (base, op) :: placed (base + op.defines) ops

/-- All operations succeed on the final values and define them. -/
private def Valid (inputs : Nat → Elt) (vals : List Elt) (ops : List (Nat × TOp)) : Prop :=
  ∀ p ∈ ops, ∃ out, p.2.meaning inputs (p.2.operands.map (·.read vals)) = some out ∧
    ∀ i < p.2.defines, vals.getD (p.1 + i) 0 = out.getD i 0

private theorem run_valid (inputs : Nat → Elt) (ops : List TOp) {start vals : List Elt}
    (h : runFrom inputs ops start = some vals) (wf : wellFormedFrom start.length ops = true) :
    (∃ rest, vals = start ++ rest) ∧ Valid inputs vals (placed start.length ops) := by
  induction ops generalizing start with
  | nil => exact ⟨⟨[], by simpa [runFrom, eq_comm] using h⟩, by simp [placed, Valid]⟩
  | cons op ops ih =>
    rw [wellFormedFrom, Bool.and_eq_true, Bool.and_eq_true] at wf
    obtain ⟨⟨_, below⟩, wf⟩ := wf
    rw [runFrom] at h
    split at h
    · cases h
    · rename_i out hm
      have len := (meaning_inv hm).1
      obtain ⟨⟨rest, rfl⟩, valid⟩ := ih h (by simpa [len] using wf)
      rw [List.length_append, len] at valid
      refine ⟨⟨out ++ rest, by simp⟩, ?_⟩
      refine List.forall_mem_cons.mpr ⟨⟨out, ?_, fun i hi => ?_⟩, valid⟩
      · rw [← hm]
        congr 1
        refine List.map_congr_left fun o ho => ?_
        cases o with
        | const c => rfl
        | var v =>
          have lt : v < start.length := of_decide_eq_true (List.all_eq_true.mp below _ ho)
          simp only [Opd.read]
          rw [List.append_assoc, List.getD_append _ _ _ _ lt]
      · simp only at hi ⊢
        rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
          List.getD_append _ _ _ _ (by omega)]

/-! ### Bytes -/

private abbrev Small (vals : List Elt) (o : Opd) : Prop := (o.read vals).toNat < 256

private def Sound (vals : List Elt) (m : Nat) : Prop := ∀ v, m.testBit v = true → Small vals (.var v)

private theorem force_sound {vals : List Elt} {m : Nat} {o : Opd} (h : Sound vals m)
    (ho : Small vals o) : Sound vals (force m o) := by
  cases o with
  | const c => exact h
  | var w =>
    intro v hv
    rw [force, testBit_set, Bool.or_eq_true, decide_eq_true_eq] at hv
    rcases hv with hv | rfl
    · exact h v hv
    · exact ho

private theorem force_mono {m : Nat} (o : Opd) {v : Nat} (h : m.testBit v = true) :
    (force m o).testBit v = true := by
  cases o with
  | const c => exact h
  | var w => rw [force, testBit_set, h]; rfl

private theorem forces_sound {vals : List Elt} {os : List Opd} {m : Nat} (h : Sound vals m)
    (ho : ∀ o ∈ os, Small vals o) : Sound vals (os.foldl force m) := by
  induction os generalizing m with
  | nil => exact h
  | cons o os ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp ho
    exact ih (force_sound h here) rest

private theorem forces_mono {os : List Opd} {m v : Nat} (h : m.testBit v = true) :
    (os.foldl force m).testBit v = true := by
  induction os generalizing m with
  | nil => exact h
  | cons o os ih => exact ih (force_mono o h)

private theorem byte_sound {vals : List Elt} {forced wired : Nat} (h : Sound vals forced)
    (hw : Sound vals wired) {o : Opd} (ho : isByte forced wired o = true) : Small vals o := by
  cases o with
  | const c => exact of_decide_eq_true ho
  | var v =>
    rcases Bool.or_eq_true_iff.mp ho with hv | hv
    · exact h v hv
    · exact hw v hv

/-- Every forced selection has byte operands on both sides. -/
def BothBytes (vals : List Elt) (forced : Nat) (ops : List TOp) : Prop :=
  ∀ v s x y, (v, .select s x y) ∈ placed 0 ops → forced.testBit v = true →
    (x.read vals).toNat < 256 ∧ (y.read vals).toNat < 256

private theorem pass_mono (wired base m : Nat) (ops : List TOp) {v : Nat} (h : m.testBit v = true) :
    (forcePass wired base m ops).testBit v = true := by
  induction ops generalizing base with
  | nil => exact h
  | cons op ops ih =>
    have h := ih (base + op.defines)
    cases op <;> simp only [forcePass] <;>
      first
      | exact h
      | exact forces_mono h
      | exact force_mono _ h
      | (split
         · exact force_mono _ (force_mono _ h)
         · exact h)
      | (split <;> split <;> first | exact force_mono _ (force_mono _ h) | exact force_mono _ h | exact h)

private theorem pass_sound {inputs : Nat → Elt} {vals : List Elt} (wired base m : Nat) (ops : List TOp)
    (hw : Sound vals wired) (valid : Valid inputs vals (placed base ops)) (h : Sound vals m)
    (both : ∀ v s x y, (v, TOp.select s x y) ∈ placed base ops →
      (forcePass wired base m ops).testBit v = true → Small vals x ∧ Small vals y) :
    Sound vals (forcePass wired base m ops) := by
  induction ops generalizing base with
  | nil => exact h
  | cons op ops ih =>
    obtain ⟨⟨out, hm, _⟩, valid⟩ := List.forall_mem_cons.mp valid
    have facts := (meaning_inv hm).2
    have grow {v : Nat} (hv : (forcePass wired (base + op.defines) m ops).testBit v = true) :
        (forcePass wired base m (op :: ops)).testBit v = true := by
      cases op <;> simp only [forcePass] <;>
        first
        | exact hv
        | exact forces_mono hv
        | exact force_mono _ hv
        | (split
           · exact force_mono _ (force_mono _ hv)
           · exact hv)
        | (split <;> split <;> first | exact force_mono _ (force_mono _ hv) | exact force_mono _ hv | exact hv)
    have tail := ih (base + op.defines) valid fun v s x y hp hv =>
      both v s x y (List.mem_cons_of_mem _ hp) (grow hv)
    have mem {o : Opd} (ho : o ∈ op.operands) : o.read vals ∈ op.operands.map (·.read vals) :=
      List.mem_map_of_mem ho
    cases op with
    | fromBytes xs => exact forces_sound tail fun o ho => facts _ (mem ho)
    | blake3 xs => exact forces_sound tail fun o ho => facts.2 _ (mem ho)
    | byteBits x => exact force_sound tail (facts.2 _ (mem (by simp [TOp.operands])))
    | select s x y =>
      have here := both base s x y List.mem_cons_self
      have g := grow (v := base)
      simp only [forcePass] at here g ⊢
      split
      · rename_i hb
        obtain ⟨hx, hy⟩ := here (g hb)
        exact force_sound (force_sound tail hx) hy
      · exact tail
    | assertEq x y =>
      obtain ⟨z, e⟩ := facts
      simp only [TOp.operands, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      have same : x.read vals = y.read vals := e.1.trans e.2.symm
      have step (m : Nat) (h : Sound vals m) : Sound vals
          (let forced := if isByte m wired y then force m x else m
           if isByte forced wired x then force forced y else forced) := by
        have first : Sound vals (if isByte m wired y then force m x else m) := by
          split
          · rename_i hy
            exact force_sound h (by have := byte_sound h hw hy; rwa [Small, same])
          · exact h
        simp only
        generalize (if isByte m wired y then force m x else m) = forced at first ⊢
        split
        · rename_i hx
          exact force_sound first (by have := byte_sound first hw hx; rwa [Small, ← same])
        · exact first
      exact step _ tail
    | _ => exact tail

private theorem loop_mono (wired : Nat) (ops : List TOp) (fuel m : Nat) {v : Nat}
    (h : m.testBit v = true) : (forceLoop wired ops fuel m).testBit v = true := by
  induction fuel generalizing m with
  | zero => exact h
  | succ fuel ih =>
    simp only [forceLoop]
    split
    · exact h
    · exact ih _ (pass_mono wired 0 m ops h)

private theorem loop_sound {inputs : Nat → Elt} {vals : List Elt} (wired : Nat) (ops : List TOp)
    (hw : Sound vals wired) (valid : Valid inputs vals (placed 0 ops)) (fuel m : Nat)
    (h : Sound vals m) (both : BothBytes vals (forceLoop wired ops fuel m) ops) :
    Sound vals (forceLoop wired ops fuel m) := by
  induction fuel generalizing m with
  | zero => exact h
  | succ fuel ih =>
    simp only [forceLoop] at both ⊢
    split
    · exact h
    · rename_i hn
      rw [ite_eq_right hn] at both
      refine ih _ (pass_sound wired 0 m ops hw valid h fun v s x y hp hv => ?_) both
      exact both v s x y hp (loop_mono wired ops fuel _ hv)

private theorem range_bit (d base v : Nat) :
    (((2^d - 1) <<< base).testBit v = true) ↔ base ≤ v ∧ v < base + d := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq]
  omega

private theorem wired_sound {inputs : Nat → Elt} {vals : List Elt} (base : Nat) (ops : List TOp)
    (valid : Valid inputs vals (placed base ops)) : Sound vals (wiredFrom base ops) := by
  induction ops generalizing base with
  | nil => intro v hv; simp [wiredFrom] at hv
  | cons op ops ih =>
    obtain ⟨⟨out, hm, define⟩, valid⟩ := List.forall_mem_cons.mp valid
    have tail := ih (base + op.defines) valid
    obtain ⟨len, facts⟩ := meaning_inv hm
    simp only at len facts define
    have wired (bytes : ∀ y ∈ out, y.toNat < 256) :
        Sound vals (wiredFrom (base + op.defines) ops ||| (2^op.defines - 1) <<< base) := by
      intro v hv
      rw [Nat.testBit_or, Bool.or_eq_true, range_bit] at hv
      rcases hv with hv | ⟨lo, hi⟩
      · exact tail v hv
      · have e := define (v - base) (by omega)
        simp only [Nat.add_sub_cancel' lo] at e
        simp only [Small, Opd.read]
        rw [e, List.getD_eq_getElem _ _ (by omega)]
        exact bytes _ (List.getElem_mem _)
    cases op with
    | toBytes x => exact wired facts
    | byteBits x => exact wired facts.1
    | blake3 xs => exact wired facts.1
    | _ => exact tail

/-! ### KoalaBear operands and selectors -/

private theorem kb_sound {inputs : Nat → Elt} {vals : List Elt} (base : Nat) (ops : List TOp)
    (valid : Valid inputs vals (placed base ops)) (m : Nat)
    (h : ∀ v, m.testBit v = true → (vals.getD v 0).toNat < 2^31) :
    ∀ v, (ops.foldl (fun m op => match op with | .kb .. => mark m op.operands | _ => m) m).testBit v = true →
      (vals.getD v 0).toNat < 2^31 := by
  induction ops generalizing base m with
  | nil => exact h
  | cons op ops ih =>
    obtain ⟨⟨out, hm, _⟩, valid⟩ := List.forall_mem_cons.mp valid
    have facts := (meaning_inv hm).2
    refine ih (base + op.defines) valid _ fun v hv => ?_
    cases op with
    | kb k x y =>
      simp only [mark_testBit, Bool.or_eq_true, decide_eq_true_eq] at hv
      rcases hv with hv | hv
      · exact h v hv
      · exact facts _ (List.mem_map_of_mem (f := (·.read vals)) hv)
    | _ => exact h v hv

private theorem selector_sound {inputs : Nat → Elt} {vals : List Elt} (base : Nat) (ops : List TOp)
    (live : List Bool) (valid : Valid inputs vals (placed base ops)) (m : Nat × Nat)
    (h : ∀ v, m.1.testBit v = true → (vals.getD v 0).toNat < 2) :
    ∀ v, ((ops.zip live).foldl (fun (sel, rest) (op, here) =>
      if here then match op with
        | .select s x y => (mark sel [s], mark rest [x, y])
        | .merkleNode s a b c d => (mark sel [s], mark rest [a, b, c, d])
        | op => (sel, mark rest op.operands)
      else (sel, rest)) m).1.testBit v = true → (vals.getD v 0).toNat < 2 := by
  induction ops generalizing base live m with
  | nil => exact h
  | cons op ops ih =>
    cases live with
    | nil => exact h
    | cons here live =>
      obtain ⟨⟨out, hm, _⟩, valid⟩ := List.forall_mem_cons.mp valid
      have facts := (meaning_inv hm).2
      refine ih (base + op.defines) live valid _ fun v hv => ?_
      obtain ⟨sel, rest⟩ := m
      cases here with
      | false => exact h v hv
      | true =>
        have marked {s : Opd} (hs : (s.read vals).toNat < 2) (hv : (mark sel [s]).testBit v = true) :
            (vals.getD v 0).toNat < 2 := by
          rw [mark_testBit, Bool.or_eq_true, decide_eq_true_eq, List.mem_singleton] at hv
          rcases hv with hv | rfl
          · exact h v hv
          · exact hs
        cases op with
        | select s x y =>
          obtain ⟨_, _, _, e, hs⟩ := facts
          simp only [TOp.operands, List.map_cons, List.cons.injEq] at e
          exact marked (e.1 ▸ hs) hv
        | merkleNode s a b c d =>
          obtain ⟨_, _, e, hs⟩ := facts
          simp only [TOp.operands, List.map_cons, List.cons.injEq] at e
          exact marked (e.1 ▸ hs) hv
        | _ => exact h v hv

private theorem input_values {inputs : Nat → Elt} {vals : List Elt} (base n : Nat) (ops : List TOp)
    (valid : Valid inputs vals (placed base ops)) :
    ∀ v ∈ inputVars base n ops, vals.getD v 0 = inputs n := by
  induction ops generalizing base with
  | nil => simp [inputVars]
  | cons op ops ih =>
    obtain ⟨⟨out, hm, define⟩, valid⟩ := List.forall_mem_cons.mp valid
    have tail := ih (base + op.defines) valid
    cases op with
    | input k =>
      simp only [inputVars]
      split
      · rename_i e
        subst e
        refine List.forall_mem_cons.mpr ⟨?_, tail⟩
        have facts : out = [inputs k] := (meaning_inv hm).2
        have := define 0 (by simp [TOp.defines])
        simpa [facts] using this
      · exact tail
    | _ => exact tail

/-! ### The inferred widths -/

private theorem low_eq {x : Elt} {w : Nat} (h : x.toNat < 2^w) : x.low w = x := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have e := getLsbD_part x 0 w i hi
  rw [List.drop_zero, Nat.zero_add] at e
  rw [Elt.low, e]
  by_cases lt : i < w
  · rw [decide_eq_true lt, Bool.true_and]
  · rw [decide_eq_false lt, Bool.false_and, BitVec.getLsbD, Nat.testBit_lt_two_pow]
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

/-- On an accepted run every input fits its width, if both sides of each forced
selection hold a byte. -/
theorem widths_fit (tape : List TOp) (hw : WellFormed tape) (inputs : Nat → Elt) {vals : List Elt}
    (h : runFrom inputs tape [] = some vals) (both : BothBytes vals (forcedVars tape) tape) (n : Nat) :
    (inputs n).low (inputWidth tape n) = inputs n := by
  obtain ⟨_, valid⟩ := run_valid inputs tape h hw
  have valid : Valid inputs vals (placed 0 tape) := valid
  have wide : (inputs n).low 128 = inputs n := low_eq (inputs n).isLt
  unfold inputWidth
  simp only
  split
  · exact wide
  · rename_i v hv
    have hv := List.mem_of_getLast? hv
    have value := input_values 0 n tape valid
    split
    · rename_i forced
      have := loop_sound _ tape (wired_sound 0 tape valid) valid _ 0 (fun v hv => by simp at hv) both v forced
      simp only [Small, Opd.read] at this
      rw [value v hv] at this
      exact low_eq this
    · split
      · rename_i kb
        have := kb_sound 0 tape valid 0 (fun v hv => by simp at hv) v kb
        rw [value v hv] at this
        exact low_eq this
      · split
        · rename_i sel
          obtain ⟨u, hu, hs⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp sel).1
          have := selector_sound 0 tape (liveFrom 0 tape).1 valid (0, 0) (fun v hv => by simp at hv) u hs
          rw [value u hu] at this
          exact low_eq this
        · exact wide

end BitcoinTape
