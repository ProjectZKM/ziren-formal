module

public import Composition.Ziren.Lookups
public import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Lowered

@[expose] public section

/-!
The equations that a recursion program asserts, in the form of the accepted child.

`Shard.Accepted` takes the evaluations of the constraints and of the lookups of a child as
inputs. `witness` builds the data of a child from the values that a program reads, with the
evaluations that the program computes. `accepted` then needs only the transcript and the
openings, and `evaluated` is no longer a premise of `native_logup`.
-/
namespace Composition.Ziren.Equations
open Spec.Ziren Spec.Ziren.Shard Spec.Ziren.Jagged Spec.Ziren.Machine zkm_recursion_core
open zkm_recursion_core.equations zkm_recursion_core.fraction
open zkm_recursion_core.lookups (chipLookups)

variable {E W : Type} [Field E]

/-- The sent lookups of the chip come before the received ones. -/
def Sorted (m : Member) : Prop :=
  m.lookups = (m.lookups.filter fun x => x.send == true) ++ m.lookups.filter fun x => x.send == false

/-- A chip of a child with the evaluations that the program computes. -/
noncomputable def opened (d : Data E) (m : Member) (o : Openings E) : Opened E :=
  let side (b : Bool) := (m.lookups.filter fun x => x.send == b).map
    (equations.leaf d.α d.seeds [] (Col.read (equations.cells o.fullPrep) (equations.cells o.fullMain)))
  ⟨d.chip Folder.air Folder.padding m o, side true, side false⟩

/-- The data of a child of the recursion machine. -/
noncomputable def witness (ms : List Member) (d : Data E) (points : List Nat) (pcs : W) : Shard.Witness E W where
  height := d.height
  interactionBits := d.interactions
  insertionPoints := points
  chips := List.zipWith (opened d) ms d.openings
  output := d.table (d.leaves ms).length 0
  globalSum := 0
  layers := d.layers
  row := d.row
  zero := d.proof
  pcs := pcs

theorem opened_lookups (d : Data E) (m : Member) (o : Openings E) (sorted : Sorted m) :
    (opened d m o).lookups = m.lookups.map
      (equations.leaf d.α d.seeds o.degree (Col.read (equations.cells o.fullPrep) (equations.cells o.fullMain))) := by
  conv_rhs => rw [sorted]
  rw [Opened.lookups, List.map_append]
  simp only [opened, List.map_map]
  congr 1 <;> refine List.map_congr_left fun x hx => ?_ <;>
    · have := (List.mem_filter.mp hx).2
      simp only [beq_iff_eq] at this
      simp [equations.leaf, Data.chip, this]

theorem witness_lookups (d : Data E) : ∀ (ms : List Member) (os : List (Openings E)),
    (∀ m ∈ ms, Sorted m) → (List.zipWith (opened d) ms os).flatMap Opened.lookups =
      (List.zipWith (fun m (o : Openings E) => m.lookups.map
        (equations.leaf d.α d.seeds o.degree (Col.read (equations.cells o.fullPrep) (equations.cells o.fullMain)))) ms os).flatten
  | [], _, _ => rfl
  | _ :: _, [], _ => by simp
  | m :: ms, o :: os, h => by
    rw [List.forall_mem_cons] at h
    rw [List.zipWith_cons_cons, List.flatMap_cons, witness_lookups d ms os h.2, opened_lookups d m o h.1,
      List.zipWith_cons_cons, List.flatten_cons]

/-- A child whose data satisfies the equations of the recursive verifier is accepted, given its
transcript, the interface `constraints` and its openings. -/
theorem accepted {ω : E} {ms : List Member} {d : Data E} {order : List (Bool × Nat)}
    (h : Recursive ω ms [] order d)
    (sorted : ∀ m ∈ ms, Sorted m) {F : Type} (rest : Interfaces F E W) (c : Child F (Shard.Witness E W))
    (words : List F) {points : List Nat} {pcs : W} (proof : c.proof = witness ms d points pcs)
    (transcript : rest.transcript c words) (constraints : rest.constraints c)
    (openings : rest.openings c c.proof.zero.point
      (columns c.proof.insertionPoints (c.proof.chips.map Opened.chip))) :
    Accepted ω rest c words := by
  refine ⟨transcript, constraints, ?_, ?_, openings⟩
  · have local' := h.2.1.ordinary (by simp [Data.table, publicDigest])
    simp only [publicDigest, List.map_nil, List.sum_nil] at local'
    rw [proof]
    change Logup.Ordinary d.interactions d.height _ 0 d.layers d.row
      ((List.zipWith (opened d) ms d.openings).flatMap Opened.lookups)
    rw [witness_lookups d ms d.openings sorted]
    exact local'
  · rw [proof]
    have chips : ((witness ms d points pcs).chips.map Opened.chip) =
        List.zipWith (d.chip Folder.air Folder.padding) ms d.openings := by
      simp only [witness, List.map_zipWith, opened]
    simp only [chips]
    exact h.2.2.1

/-- The lookups of the chips of the recursion machine `names` are those of the program. -/
def Named (names : List ChipName) (ms : List Member) : Prop :=
  ms.map Member.lookups = names.map chipLookups

/-- The lookup fractions of the child are the ones that `native_logup` takes as a premise. -/
theorem evaluated (c : OrdinaryChild E) (x : Tape.Extra E) (names : List ChipName) {ms : List Member}
    {d : Data E} {points : List Nat} {pcs : Opening E} (proof : c.proof = witness ms d points pcs)
    (named : Named names ms) (size : d.openings.length = ms.length)
    (alpha : x.alpha = d.α) (betas : x.betas = d.seeds) (seeds : d.seeds.length = seedDim) :
    Lookups.Evaluated (fun _ => names) (fun _ => x) c := by
  refine ⟨by rw [betas, seeds], ?_⟩
  rw [proof]
  change List.Forall₂ _ names (List.zipWith (opened d) ms d.openings)
  generalize d.openings = os at size
  simp only [alpha, betas]
  have native : ∀ name o, Lookups.withLeaves (fraction.Lookup.recursive d.α d.seeds) name o =
      Lookups.withLeaves (fraction.Lookup.native d.α d.seeds) name o := fun name o =>
    Lookups.withLeaves_eq name o d.α d.seeds seeds
  simp only [native]
  clear proof
  induction ms generalizing names os with
  | nil =>
    cases names with
    | nil => exact .nil
    | cons n names => exact absurd named (by simp [Named])
  | cons m ms ih =>
    cases names with
    | nil => exact absurd named (by simp [Named])
    | cons n names =>
      cases os with
      | nil => simp at size
      | cons o os =>
        simp only [Named, List.map_cons, List.cons.injEq] at named
        refine .cons ?_ (ih names named.2 os (by simpa using size))
        rw [opened, Lookups.withLeaves, Lookups.leaves, Lookups.leaves, ← named.1]
        simp only [Shard.Opened.mk.injEq, true_and]
        constructor <;> exact List.map_congr_left fun y _ => rfl

/-! The check of one shard proof, for the core machine and for the recursion machine -/

/-- A shard proof with the chips of its program: their constraints and lookups, the lookups of the
public values, the order in which the reduction opens the columns, and the values of the proof. -/
structure Check (E : Type) where
  members : List Member
  publics : List (fraction.Lookup Col)
  order : List (Bool × Nat)
  data : Data E

namespace Check

/-- The equations that the recursive verifier asserts hold. -/
def accepted (ω : E) (v : Check E) : Prop := Recursive ω v.members v.publics v.order v.data

/-- The equations of the native verifier hold. -/
def native (ω : E) (v : Check E) : Prop := Native ω v.members v.publics v.order v.data

/-- The tables of every chip pass the kernel check, so that both verifiers fold its constraints alike. -/
def conforms (v : Check E) : Prop := ∀ m ∈ v.members, m.tables.Checked

end Check

/-- The check that a certificate finds in a program, on the values `ρ` of the registers. -/
noncomputable def check (c : Certificate) (ρ : Nat → Block Machine.Base) : Check KoalaBear.Ext5 :=
  ⟨c.members, c.publics, c.order, c.registers.map fun r => element (ρ r)⟩

open Proofs.Ziren.ZkmRecursionCore Proofs.Ziren.ZkmRecursionCore.Equations zkm_recursion_core.compiler

/-- Satisfying, balanced rows that carry a compiled recursion program give a memory on which every
shard proof with a certificate in the program is accepted, natively too, with native heights if
the certificate reads them. -/
theorem checks_of_rows {prog : List Ir} {out : Output} (h : compile prog = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Machine.Base) (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v)
    (balanced : Balanced rows) (same : (program rows).Perm out.program) :
    ∃ mem : Machine.Base → Block Machine.Base, (∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∀ c : Certificate, c.Checked → (∀ ir ∈ c.trace.irs, ir ∈ prog) →
        (check c (out.values mem)).accepted omega ∧
        ((check c (out.values mem)).conforms → (check c (out.values mem)).native omega) ∧
        (c.Heights → Observed (check c (out.values mem)).data) := by
  obtain ⟨mem, holds, all⟩ := shards_lowered h small v rows valid balanced same
  exact ⟨mem, holds, fun c ok sub =>
    ⟨(all c ok sub).1, fun tables => (recursive_native tables).mp (all c ok sub).1, (all c ok sub).2⟩⟩

end Composition.Ziren.Equations
