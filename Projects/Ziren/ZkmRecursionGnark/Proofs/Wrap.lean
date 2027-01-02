module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Wrap
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Parts

@[expose] public section

/-! A circuit with the parts of a layout and the operations of a certificate says what `Checks`
lists. -/
namespace zkm_recursion_gnark.circuit
open zkm_recursion_core Spec.Ziren Spec.Ziren.Machine chip packing Proofs.Ziren.ZkmRecursionCore
open Proofs.Ziren.ZkmRecursionCore.Equations zkm_recursion_core.equations

/-- The degree bits that pass the zerocheck are those of a constant height with which their sum is
compared. -/
theorem heights_of {ω : KoalaBear.Ext5} {ms : List Member} {publics : List (fraction.Lookup fraction.Col)}
    {order : List (Bool × Nat)} {d : Data KoalaBear.Ext5} (h : Recursive ω ms publics order d)
    (cube : d.height < 30) {B : Type} {hs : List B} {value : B → Nat}
    (same : List.Forall₂ (fun (o : Openings KoalaBear.Ext5) (y : B) => value y < 2 ^ (d.height + 1) ∧
      ∀ k : Nat, ChipHeight.horner o.degree = (k : KoalaBear.Ext5) → (value y : KoalaBear.Ext5) = k)
      d.openings hs) :
    List.Forall₂ (fun (o : Openings KoalaBear.Ext5) (y : B) => ChipHeight.Native d.height o.degree (value y))
      d.openings hs := by
  have small : 2 ^ (d.height + 1) ≤ 2130706433 :=
    calc 2 ^ (d.height + 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2130706433 := by norm_num
  obtain ⟨size, -, zero, -⟩ := h
  have shapes := zero.2.2.1
  generalize d.openings = os at same size shapes ⊢
  clear zero
  induction same generalizing ms with
  | nil => exact .nil
  | @cons o y _ _ head _ ih =>
    cases ms with
    | nil => simp at size
    | cons m ms =>
      rw [List.zipWith_cons_cons, List.forall_mem_cons] at shapes
      obtain ⟨-, -, length, bits, top⟩ := shapes.1
      refine .cons ?_ (ih (by simpa using size) shapes.2)
      obtain ⟨k, e, native⟩ := native_height small embed length bits top head.2
      have le : k < 2 ^ (d.height + 1) := by
        have := native.1
        have : 2 ^ d.height < 2 ^ (d.height + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have b : ((value y : Nat) : Base) = ((k : Nat) : Base) := by
        apply embed.injective
        simpa using e
      have : value y = k := by
        have := congrArg ZMod.val (show ((value y : Nat) : ZMod 2130706433) = ((k : Nat) : ZMod 2130706433) from b)
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      rw [this]; exact native

theorem chunks_small {x : Layout} (h : ∀ i ∈ x.publics, i < x.state) :
    ∀ c ∈ x.chunks, ∀ i ∈ c, i < x.state := by
  intro c hc i hi
  apply h
  simp only [Layout.chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  simp only [Layout.publics, List.cons_append, List.mem_cons, List.mem_append, List.mem_range'_1]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false] at hi <;> omega

theorem wrap_checks {w : Assignment scalar} {τ τ' : Values} {prog : List Ir} {ext : Nat → Bool}
    {x : Layout} {c : Certificate} (run : Ir.Run (hostContext w) τ prog τ') (fits : x.Fits ext prog c)
    (ok : c.Checked) (tables : ∀ m ∈ c.members, m.tables.Checked) : Checks x c ext w τ' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := fits.names
  obtain ⟨_, σ₁, r1, f1, -, v1⟩ := placed_run fits.key run
  obtain ⟨k1, k2⟩ := key_run n1 r1
  obtain ⟨_, σ₂, r2, f2, -, v2⟩ := placed_run fits.commitment run
  obtain ⟨c1, c2, c3⟩ := commitment_run n2 n3 r2
  obtain ⟨_, σ₃, r3, f3, -, -⟩ := placed_run fits.ends run
  rw [Layout.endPart, irRun_append] at r3
  obtain ⟨ρ, r3, r4⟩ := r3
  obtain ⟨e1, -, e3⟩ := root_run (n4 _ (by simp [Layout.publics])) n5 (chunks_small n4) r3
  obtain ⟨g1, g2, g3, g4⟩ := commit_run r4
  have keep : ∀ i ∈ x.publics, τ'.felts i = ρ.felts i := fun i hi => (f3 i hi).trans (by rw [g1])
  have runs : Runs c.trace (fun s => s) (fun _ => 0) (blocks ext τ') fun _ => True := fun op hop =>
    carried_holds run (fits.arithmetic op hop)
  have obs : ∀ k < 8, τ'.felts (x.observed + k) = σ₂.felts (x.observed + k) := fun k hk =>
    f2 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have words : ∀ b, (∀ i ∈ List.range' b 8, i ∈ x.publics) →
      ((List.range' b 8).map fun i => (τ'.felts i).val) = (List.range' b 8).map fun i => (ρ.felts i).val :=
    fun b hb => List.map_congr_left fun i hi => by rw [keep i (hb i hi)]
  refine ⟨⟨?_, ?_⟩, ⟨fun k hk => ?_, fun k hk => ?_⟩, ?_, certificate_native ok tables runs fun _ _ _ => trivial,
    ?_, ?_, fun i => ?_, ?_, ?_, fun byte => ?_⟩
  · rw [v1 _ (by simp)]; exact k1
  · rw [f1 _ (by simp)]; exact k2
  · rw [obs k (by omega), v2 _ (by simp)]; exact c1 k hk
  · rw [show x.observed + 4 + k = x.observed + (4 + k) by omega, obs _ (by omega),
      show x.observed + (4 + k) = x.observed + 4 + k by omega]; exact c2 k hk
  · rw [v2 _ (by simp), v2 x.commitment (by simp)]; exact c3
  · refine heights_of (certificate_sound ok runs fun _ _ _ => trivial) fits.cube ?_
    have key : ∀ (os : List (Openings Nat)) (ys : List (HeightNames × Nat)),
        ys.map (fun y => y.1.degree) = os.map Openings.degree → (∀ y ∈ ys, y ∈ x.heights) →
        List.Forall₂ (fun (o : Openings KoalaBear.Ext5) (y : HeightNames × Nat) =>
          y.2 < 2 ^ (c.data.height + 1) ∧ ∀ k : Nat, ChipHeight.horner o.degree = (k : KoalaBear.Ext5) →
            (y.2 : KoalaBear.Ext5) = k)
          (os.map (Openings.map fun r => Spec.Ziren.Machine.element (blocks ext τ' r))) ys := by
      intro os
      induction os with
      | nil => intro ys h _; cases ys with
        | nil => exact .nil
        | cons y ys => simp at h
      | cons o os ih =>
        intro ys h mem
        cases ys with
        | nil => simp at h
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          have my := mem y List.mem_cons_self
          obtain ⟨len, lt⟩ := fits.small y my
          refine .cons ⟨lt, fun k hk => ?_⟩ (ih ys h.2 fun z hz => mem z (List.mem_cons_of_mem _ hz))
          refine height_run (perm := fun s => s) (pv := fun _ => 0) (ρ := blocks ext τ') (by rw [len]; exact lt)
            (fun op hop => carried_holds run (fits.heights y my op hop)) (k := k) ?_
          rw [h.1]; exact hk
    exact key c.registers.openings x.heights fits.degrees fun _ h => h
  · rw [keep _ (by simp [Layout.publics])]; exact e1
  · rw [keep _ (by simp [Layout.publics, List.mem_range'_1]), e3 i]
    have : (x.chunks.map fun c => c.map ρ.felts) = x.chunks.map fun c => c.map τ'.felts := by
      refine List.map_congr_left fun c hc => List.map_congr_left fun i hi => (keep i ?_).symm
      simp only [Layout.chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
      simp only [Layout.publics, List.cons_append, List.mem_cons, List.mem_append, List.mem_range'_1]
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false] at hi <;> omega
    exact congrArg (fun l => absorbChunks (K := Base) Proofs.Ziren.ZkmRecursionCore.hash l
      (i.castLE (by omega))) this
  · rw [words _ fun i hi => by simp [Layout.publics] at hi ⊢; omega]; exact g3
  · rw [words _ fun i hi => by simp [Layout.publics] at hi ⊢; omega]; exact g4
  · rw [keep _ (by simp [Layout.publics])] at byte
    rw [g2 byte]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    rw [keep i (by simp [Layout.publics] at hi ⊢; omega)]

end zkm_recursion_gnark.circuit
