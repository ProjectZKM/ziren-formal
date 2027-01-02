module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Trace
public import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Heights
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-! A program with a certificate asserts the equations of a shard proof. -/
namespace Proofs.Ziren.ZkmRecursionCore.Equations
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler
open zkm_recursion_core.equations zkm_recursion_core.fraction Lib.StraightLine KoalaBear

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}
  {ρ : Nat → Block Base} {live : Arg → Prop}

/-- The values of the registers make every step of a reading true. -/
theorem valued {t : Trace} (ok : t.Checked) (holds : Runs t perm pv ρ live)
    (read : ∀ i j, t.reads i j = true → live (.reg (t.reg i))) (hints : Consts) : Valued ⟨t, hints⟩ (value t ρ) where
  op h := rule_value modulus_zero _ h
  con h := isConst_value _ h
  eq h := fact_eq ok holds h
  ne h := fact_ne ok holds h
  limb h := fact_limb ok holds h
  split h := fact_split ok holds h
  quot h used := fact_quot ok holds read h used

/-! Constraint evaluations -/

section folds
variable {K : Type} [Field K]

theorem within_sound {s t : Table} {sc tc : Consts} {p n : Nat} {slot : Nat → Nat → Option Nat}
    {f r : Nat → Nat} (hp : (p : K) = 0) (source target : Nat → Nat → K)
    (same : ∀ k i c, slot k i = some c → source k i = t.value tc target c)
    (h : below n (within s sc t tc p slot f r) = true) :
    ∀ i < n, s.value sc source i = t.value tc target (f i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hc := below_iff h i hi
    simp only [within, force_eq] at hc
    rw [Table.value]
    split at hc
    · rename_i e
      simp only [e]
      rw [isConst_value target hc]
    · rename_i e
      simp only [e]
      split at hc
      · rename_i c hs
        rw [same _ _ _ hs, Nat.eq_of_beq_eq_true hc]
      · exact absurd hc (by simp)
    · rename_i e
      simp only [Bool.and_eq_true] at hc
      have l0 : s.field (s.word i) 0 < i := by simpa using hc.1
      rw [rule_value hp target hc.2]
      simp only [e, l0, ↓reduceDIte, Lib.StraightLine.apply, ih _ l0 (l0.trans hi)]
    · simp only [Bool.and_eq_true] at hc
      have l0 : s.field (s.word i) 0 < i := by simpa using hc.1.1
      have l1 : s.field (s.word i) 1 < i := by simpa using hc.1.2
      have r := hc.2
      rw [rule_value hp target r]
      simp only [l0, l1, ↓reduceDIte, ih _ l0 (l0.trans hi), ih _ l1 (l1.trans hi)]
      generalize code (s.word i) = o at *
      unfold rule at r
      split at r
      · rfl
      · rfl
      · rfl
      · exact absurd rfl (by assumption : ¬5 = 5)
      · exact absurd r (by simp)

theorem cells_some {v : Nat → K} {xs : List Nat} {i c : Nat} (h : xs[i]? = some c) :
    cells (xs.map v) i = v c := by
  rw [equations.cells, List.getD_eq_getElem?_getD, List.getElem?_map, h]
  rfl

end folds

theorem fold_value {t : Trace} {α : Nat} {publics : List Nat} {f : Fold} {c : Zero.Chip Nat}
    (h : Fold.Checked t α publics f c) :
    value t ρ c.air = f.tables.air (value t ρ α) (cells (c.prep.map (value t ρ)))
        (cells (c.main.map (value t ρ))) (cells (publics.map (value t ρ))) ∧
      value t ρ c.padding = f.tables.padding (value t ρ α) (cells (publics.map (value t ρ))) := by
  constructor
  · rw [Nat.eq_of_beq_eq_true h.air]
    refine (within_sound modulus_zero _ _ ?_ h.opened _ (by simpa using h.openedOut)).symm
    intro k i c hs
    unfold Fold.slot at hs
    split at hs
    · cases hs; rfl
    · exact cells_some hs
    · exact cells_some hs
    · exact cells_some hs
    · exact absurd hs (by simp)
  · rw [Nat.eq_of_beq_eq_true h.padding]
    refine (within_sound modulus_zero _ _ ?_ h.padded _ (by simpa using h.paddedOut)).symm
    intro k i c hs
    unfold Fold.slot at hs
    split at hs
    · cases hs; rfl
    · exact absurd hs (by simp)
    · exact absurd hs (by simp)
    · exact cells_some hs
    · exact absurd hs (by simp)

/-! Maps of the data -/

section maps
variable {A B C : Type}

theorem round_congr {f g : A → B} {r : Round A} (h : ∀ x ∈ roundItems r, f x = g x) :
    mapRound f r = mapRound g r := by
  rw [roundItems, List.forall_mem_cons] at h
  rw [mapRound, mapRound, h.1, List.map_congr_left h.2]

theorem rounds_congr {f g : A → B} {rs : List (Round A)}
    (h : ∀ x ∈ rs.flatMap roundItems, f x = g x) : rs.map (mapRound f) = rs.map (mapRound g) :=
  List.map_congr_left fun r hr => round_congr fun x hx => h x (List.mem_flatMap.mpr ⟨r, hr, hx⟩)

theorem layer_congr {f g : A → B} {l : Logup.Layer A} (h : ∀ x ∈ layerItems l, f x = g x) :
    mapLayer f l = mapLayer g l := by
  simp only [layerItems, List.mem_append, or_imp, forall_and, List.forall_mem_cons] at h
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩, hp⟩, hr⟩ := h
  rw [mapLayer, mapLayer, h1, h2, h3, h4, h5, h6, h7, h8, List.map_congr_left hp, rounds_congr hr]

theorem openings_congr {f g : A → B} {o : Openings A} (h : ∀ x ∈ o.items, f x = g x) :
    o.map f = o.map g := by
  simp only [Openings.items, List.mem_append, or_imp, forall_and] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [Openings.map, Openings.map, List.map_congr_left h1, List.map_congr_left h2,
    List.map_congr_left h3, List.map_congr_left h4, List.map_congr_left h5]

theorem proof_congr {f g : A → B} {p : Zero.Proof A} (h : ∀ x ∈ proofItems p, f x = g x) :
    mapProof f p = mapProof g p := by
  simp only [proofItems, List.mem_append, or_imp, forall_and, List.forall_mem_cons] at h
  obtain ⟨⟨⟨⟨⟨h1, h2, h3, h4, -⟩, hp⟩, hf⟩, hr⟩, he⟩ := h
  have extra : (p.extra.map fun x => (f x.1, f x.2)) = p.extra.map fun x => (g x.1, g x.2) := by
    cases e : p.extra with
    | none => rfl
    | some x =>
      have := he
      simp only [e, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
      rw [Option.map_some, Option.map_some, this x.1 (by simp), this x.2 (by simp)]
  rw [mapProof, mapProof, h1, h2, h3, h4, List.map_congr_left hp, round_congr hf, rounds_congr hr, extra]

theorem sum_congr {f g : A → B} {s : Jagged.Sum A} (h : ∀ x ∈ sumItems s, f x = g x) :
    mapSum f s = mapSum g s := by
  simp only [sumItems, List.mem_append, or_imp, forall_and, List.forall_mem_cons] at h
  obtain ⟨⟨⟨h1, h2, -⟩, hp⟩, hr⟩ := h
  rw [mapSum, mapSum, h1, h2, List.map_congr_left hp, rounds_congr hr]

theorem reduction_congr {f g : A → B} {r : Jagged.Reduction A} (h : ∀ x ∈ reductionItems r, f x = g x) :
    mapReduction f r = mapReduction g r := by
  simp only [reductionItems, List.mem_append, or_imp, forall_and, List.forall_mem_cons] at h
  obtain ⟨⟨⟨⟨h1, -⟩, hc⟩, ho⟩, hi⟩ := h
  rw [mapReduction, mapReduction, h1, List.map_congr_left hc, sum_congr ho, sum_congr hi]

/-- Two maps that agree on all values of the data give the same data. -/
theorem data_congr {f g : A → B} {d : Data A} (h : ∀ x ∈ d.items, f x = g x) : d.map f = d.map g := by
  simp only [Data.items, List.mem_append, or_imp, forall_and, List.forall_mem_cons] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2, -⟩, hs⟩, hn⟩, hd⟩, hp⟩, hl⟩, hr⟩, hv⟩, ho⟩, hz⟩, hc⟩, hj⟩, hh⟩ := h
  rw [Data.map, Data.map, h1, h2, List.map_congr_left hs, List.map_congr_left hn,
    List.map_congr_left hd, List.map_congr_left hp, List.map_congr_left hr, List.map_congr_left hv,
    proof_congr hz, reduction_congr hj, List.map_congr_left hh]
  congr 1
  · exact List.map_congr_left fun l m => layer_congr fun x hx => hl x (List.mem_flatMap.mpr ⟨l, m, hx⟩)
  · exact List.map_congr_left fun o m => openings_congr fun x hx => ho x (List.mem_flatMap.mpr ⟨o, m, hx⟩)
  · refine List.map_congr_left fun c m => ?_
    rw [mapColumns, mapColumns, List.map_congr_left fun x hx => hc x (List.mem_flatMap.mpr ⟨c, m, hx⟩)]

theorem round_map (f : A → B) (g : B → C) (r : Round A) :
    mapRound g (mapRound f r) = mapRound (g ∘ f) r := by simp [mapRound]

theorem data_map (f : A → B) (g : B → C) (d : Data A) : (d.map f).map g = d.map (g ∘ f) := by
  have rounds : mapRound g ∘ mapRound f = mapRound (g ∘ f) := funext (round_map f g)
  have layers : mapLayer g ∘ mapLayer f = mapLayer (g ∘ f) := by
    funext l; simp [mapLayer, rounds]
  have openings : Openings.map g ∘ Openings.map f = Openings.map (g ∘ f) := by
    funext o; simp [Openings.map]
  have columns : mapColumns g ∘ mapColumns f = mapColumns (g ∘ f) := by
    funext c; simp [mapColumns]
  simp [Data.map, mapProof, mapReduction, mapSum, rounds, layers, openings, columns, round_map,
    Function.comp_def]

end maps

/-! The subgroup of sixteen elements -/

theorem generator_pow : (Certificate.generator : Base) ^ 2 ^ 4 = 1 ∧
    ¬ (Certificate.generator : Base) ^ 2 ^ 3 = 1 := by decide +kernel

/-- The element of the extension by which the circuit generates the subgroup. -/
noncomputable def omega : Ext5 := embed (Certificate.generator : Base)

theorem omega_root : IsPrimitiveRoot omega 16 := by
  have order : orderOf (Certificate.generator : Base) = 2 ^ 4 :=
    orderOf_eq_prime_pow generator_pow.2 generator_pow.1
  have root : IsPrimitiveRoot (Certificate.generator : Base) 16 := by
    have := IsPrimitiveRoot.orderOf (Certificate.generator : Base)
    rwa [order] at this
  exact root.map_of_injective embed.injective

theorem domain_cast :
    ((Certificate.domain Certificate.generator Certificate.sixteenth).map fun p =>
      ((p.1 : Ext5), (p.2 : Ext5))) = (List.range 16).map fun j => (omega ^ j, omega ^ j * (16 : Ext5)⁻¹) := by
  have gen : ((Certificate.generator : Nat) : Ext5) = omega := by rw [omega, map_natCast]
  have inv : ((Certificate.sixteenth : Nat) : Ext5) = (16 : Ext5)⁻¹ := by
    have base : ((Certificate.sixteenth : Nat) : Base) * 16 = 1 := by decide +kernel
    have := congrArg embed base
    rw [map_mul, map_natCast, map_one, map_ofNat] at this
    exact eq_inv_of_mul_eq_one_left this
  rw [Certificate.domain, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, cast_mod modulus_zero, Nat.cast_mul, Nat.cast_pow, gen, inv]

/-! The certificate -/

theorem capacity_map {A B : Type} (f : A → B) (cs : List (Zero.Chip A)) :
    Zero.capacity (cs.map (mapChip f)) = Zero.capacity cs := by
  simp [Zero.capacity, mapChip, Function.comp_def]

theorem chips_value {c : Certificate} {v : Nat → Ext5} (hv : v = value c.trace ρ) :
    ∀ (es : List Entry) (os : List (Openings Nat)),
      (∀ p ∈ es.zip os, Fold.Checked c.trace c.data.folding c.data.publics p.1.fold (Certificate.chip p.1 p.2)) →
      (List.zipWith Certificate.chip es os).map (mapChip v) =
        List.zipWith ((c.data.map v).chip Folder.air Folder.padding) (es.map Entry.member)
          (os.map (Openings.map v))
  | [], _, _ => rfl
  | _ :: _, [], _ => by simp
  | e :: es, o :: os, h => by
    rw [List.zip_cons_cons, List.forall_mem_cons] at h
    obtain ⟨air, padding⟩ := fold_value (ρ := ρ) h.1
    rw [← hv] at air padding
    rw [List.zipWith_cons_cons, List.map_cons, chips_value hv es os h.2, List.map_cons, List.map_cons,
      List.zipWith_cons_cons]
    congr 1
    simp only [Certificate.chip] at air padding
    simp only [mapChip, Certificate.chip, Data.chip, Entry.member, Openings.map, Data.map, air, padding]

theorem leaves_value (c : Certificate) (v : Nat → Ext5) : ∀ (es : List Entry) (os : List (Openings Nat)),
    (List.zipWith (fun e (o : Openings Nat) => (⟨o.degree, o.fullPrep, o.fullMain, e.lookups⟩ : Source))
      es os).flatMap (Source.leaves v (v c.data.α) (c.data.seeds.map v)) =
      (List.zipWith (fun (m : Member) (o : Openings Ext5) => m.lookups.map
        (leaf (v c.data.α) (c.data.seeds.map v) o.degree (Col.read (cells o.fullPrep) (cells o.fullMain))))
        (es.map Entry.member) (os.map (Openings.map v))).flatten
  | [], _ => rfl
  | _ :: _, [] => by simp
  | e :: es, o :: os => by
    rw [List.zipWith_cons_cons, List.flatMap_cons, leaves_value c v es os, List.map_cons, List.map_cons,
      List.zipWith_cons_cons, List.flatten_cons]
    rfl

theorem forall_zip_nil {A B : Type} {P : A × B → Prop} : ∀ p ∈ ([] : List A).zip ([] : List B), P p := by simp

theorem forall_zip {A B : Type} {P : A × B → Prop} {a : A} {b : B} {as : List A} {bs : List B}
    (h : P (a, b)) (hs : ∀ p ∈ as.zip bs, P p) : ∀ p ∈ (a :: as).zip (b :: bs), P p := by
  rw [List.zip_cons_cons, List.forall_mem_cons]
  exact ⟨h, hs⟩

theorem forall_member_nil : ∀ m ∈ ([] : List Entry).map Entry.member, m.tables.Checked := by simp

theorem forall_member {e : Entry} {es : List Entry} (h : e.fold.tables.Checked)
    (hs : ∀ m ∈ es.map Entry.member, m.tables.Checked) :
    ∀ m ∈ (e :: es).map Entry.member, m.tables.Checked := by
  rw [List.map_cons, List.forall_mem_cons]
  exact ⟨h, hs⟩

theorem claims_map {A B : Type} (f : A → B) (d : Data A) (order : List (Bool × Nat)) :
    (d.map f).claims order = (d.claims order).map f := by
  simp only [Data.claims, List.map_flatMap, Data.map, List.getElem?_map]
  refine List.flatMap_congr fun x _ => ?_
  cases d.openings[x.2]? with
  | none => rfl
  | some o => cases x.1 <;> rfl

/-- The values of the registers are those of the nodes. -/
theorem registers_value {c : Certificate} (ok : c.Checked) (holds : Runs c.trace perm pv ρ live) :
    c.registers.map (fun r => element (ρ r)) = c.data.map (value c.trace ρ) := by
  generalize hv : value c.trace ρ = v
  have base : (c.read.map c.source).map (fun r => element (ρ r)) = c.read.map v := by
    rw [data_map]
    refine data_congr fun x hx => ?_
    have h := exactInput_value (consts := c.trace.consts) (fun _ r => element (ρ r))
      (List.all_eq_true.mp ok.inputs x hx)
    rw [← hv]
    exact h.symm
  have observed : (c.observed.map c.trace.reg).map (fun r => element (ρ r)) = c.data.heights.map v := by
    have h := ok.observed
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [← h.2, List.map_map, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨lt, kind⟩ := h.1 i hi
    have := node_value ok.trace holds i (by simpa using lt) (by rw [kind]; decide)
    rw [kind] at this
    rw [← hv]
    exact this.symm
  have := congrArg (fun d : Data Ext5 => { d with heights := c.data.heights.map v }) base
  refine Eq.trans (b := { (c.read.map c.source).map (fun r => element (ρ r)) with
    heights := (c.observed.map c.trace.reg).map fun r => element (ρ r) }) rfl ?_
  rw [observed]
  exact this

/-- On registers on which the operations of the trace hold, the data of a certified shard proof
satisfies the equations of the recursive verifier. -/
theorem certificate_sound {c : Certificate} (ok : c.Checked) (holds : Runs c.trace perm pv ρ live)
    (read : ∀ i j, c.trace.reads i j = true → live (.reg (c.trace.reg i))) :
    Recursive omega c.members c.publics c.order (c.registers.map fun r => element (ρ r)) := by
  have valued := valued ok.trace holds read
  rw [registers_value ok holds]
  generalize hv : value c.trace ρ = v at valued
  have count : c.data.openings.length = c.entries.length := by simpa using ok.count
  have chips := chips_value hv.symm c.entries c.data.openings ok.folds
  have leaves := leaves_value c v c.entries c.data.openings
  have zero := (zerocheck_sound (valued c.zeroHints) omega omega_root _ domain_cast _ _ _ _).passes ok.zero
  rw [Proofs.Ziren.ZkmRecursionCircuit.zero_iff omega omega_root _ _ _ _ _ (capacity_map v _).symm] at zero
  have digest := (digest_sound (valued c.digestHints) _ _ _ _ _).passes ok.digest
  have logup := (logup_sound (valued c.logupHints) _ _ _ _ _ _ _ _).passes ok.logup
  have reduced := (reduction_sound (valued c.reductionHints) (c.data.proof.point.map v) _ _).passes ok.reduction
  have columns : (c.data.map v).columns.flatMap Jagged.Columns.cells = (c.data.map v).claims c.order := by
    have same : c.data.columns.flatMap Jagged.Columns.cells = c.data.claims c.order := by
      simpa using ok.columns
    rw [claims_map, ← same, List.map_flatMap]
    simp only [Data.map, List.flatMap_map]
    rfl
  refine ⟨by simp [Data.map, Certificate.members, count], ?_, ?_, columns, reduced⟩
  · have len := leaves_length (v := v) (v c.data.α) (c.data.seeds.map v) c.sources
    rw [Certificate.sources, leaves] at logup len
    rw [← Certificate.sources] at len
    change Local _ _ (mapTable v _) _ _ _ at logup
    change Local c.data.interactions c.data.height ((c.data.map v).table ((c.data.map v).leaves c.members).length _) _ _
      ((c.data.map v).leaves c.members)
    rw [show ((c.data.map v).leaves c.members).length =
      (c.sources.map fun s => s.lookups.length).sum from len]
    rw [show publicDigest (c.data.map v).α (c.data.map v).seeds (c.data.map v).publics c.publics =
      v c.digest from digest.symm]
    exact logup
  · rw [← capacity_map v, Certificate.chips, chips] at zero
    exact zero

/-- The equations of the zerocheck contain the checks on the degree bits. -/
theorem observed_of {ω : Ext5} {ms : List Member} {publics : List (fraction.Lookup Col)}
    {order : List (Bool × Nat)} {d : Data Ext5} (h : Recursive ω ms publics order d) (cube : d.height < 30)
    (same : List.Forall₂ (fun (a : Ext5) (o : Openings Ext5) =>
      ∀ n : Nat, ChipHeight.horner o.degree = (n : Ext5) → a = (n : Ext5)) d.heights d.openings) :
    Observed d := by
  have small : 2 ^ (d.height + 1) ≤ 2130706433 :=
    calc 2 ^ (d.height + 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2130706433 := by norm_num
  obtain ⟨size, -, zero, -⟩ := h
  have shapes := zero.2.2.1
  unfold Observed
  generalize d.openings = os at same size shapes ⊢
  generalize d.heights = hs at same ⊢
  clear zero
  induction same generalizing ms with
  | nil => exact .nil
  | cons head _ ih =>
    cases ms with
    | nil => simp at size
    | cons m ms =>
      rw [List.zipWith_cons_cons, List.forall_mem_cons] at shapes
      obtain ⟨-, -, length, bits, top⟩ := shapes.1
      exact .cons (native_height small embed length bits top head) (ih (by simpa using size) shapes.2)

/-- A program that splits the recomposed degrees observes the native heights. -/
theorem certificate_observed {c : Certificate} (ok : c.Checked) (more : c.Heights)
    (holds : Runs c.trace perm pv ρ live)
    (read : ∀ i j, c.trace.reads i j = true → live (.reg (c.trace.reg i))) :
    Observed (c.registers.map fun r => element (ρ r)) := by
  refine observed_of (certificate_sound ok holds read) (show c.data.height < 30 by simpa using more.cube) ?_
  rw [registers_value ok holds]
  exact (heights_sound (valued ok.trace holds read c.heightHints) _ _ _).passes more.heights

/-- For chips whose tables pass the check, the equations of the two verifiers are the same. -/
theorem recursive_native {ω : Ext5} {ms : List Member} {publics : List (fraction.Lookup Col)}
    {order : List (Bool × Nat)} {d : Data Ext5} (checked : ∀ m ∈ ms, m.tables.Checked) :
    Recursive ω ms publics order d ↔ Native ω ms publics order d := by
  have same : ∀ m ∈ ms, ∀ o, d.chip Folder.air Folder.padding m o =
      d.chip Folder.nativeAir Folder.nativePadding m o := by
    intro m hm o
    have air := fun α p q v => (Proofs.Ziren.ZkmRecursionCore.Folder.sound (checked m hm) embed α p q v).1
    have padding := fun α v => (Proofs.Ziren.ZkmRecursionCore.Folder.sound (checked m hm) embed α
      (fun _ => 0) (fun _ => 0) v).2
    simp only [Data.chip, air, padding]
  have zip : ∀ (ms : List Member) (os : List (Openings Ext5)), (∀ m ∈ ms, ∀ o,
      d.chip Folder.air Folder.padding m o = d.chip Folder.nativeAir Folder.nativePadding m o) →
      List.zipWith (d.chip Folder.air Folder.padding) ms os =
        List.zipWith (d.chip Folder.nativeAir Folder.nativePadding) ms os := by
    intro ms
    induction ms with
    | nil => intro os _; rfl
    | cons m ms ih =>
      intro os h
      rw [List.forall_mem_cons] at h
      cases os with
      | nil => rfl
      | cons o os => rw [List.zipWith_cons_cons, List.zipWith_cons_cons, h.1 o, ih os h.2]
  unfold Recursive Native Equations
  rw [zip ms d.openings same]

/-- On registers on which the operations of a program hold, a certified shard proof satisfies the
equations of the native verifier. -/
theorem certificate_native {c : Certificate} (ok : c.Checked) (tables : ∀ m ∈ c.members, m.tables.Checked)
    (holds : Runs c.trace perm pv ρ live)
    (read : ∀ i j, c.trace.reads i j = true → live (.reg (c.trace.reg i))) :
    Native omega c.members c.publics c.order (c.registers.map fun r => element (ρ r)) :=
  (recursive_native tables).mp (certificate_sound ok holds read)

end Proofs.Ziren.ZkmRecursionCore.Equations
