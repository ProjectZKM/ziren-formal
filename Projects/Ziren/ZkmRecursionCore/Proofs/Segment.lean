module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Whole

@[expose] public section

/-! Segments of a whole program. A component occupies a contiguous list of
operations at the registers of its program. An operation at renamed registers
holds exactly if the operation holds for the values read through the renaming,
so a statement about a list of operations applies wherever a renamed copy of
the list occurs in a compiled program. -/
namespace zkm_recursion_core.compiler
open Spec.Ziren.Machine

deriving instance DecidableEq for Ir

/-- The operand at another register. A constant stays. -/
def Arg.ren (f : Nat → Nat) : Arg → Arg
  | .reg i => .reg (f i)
  | .const c => .const c

/-- The operation at other registers. Constants stay. -/
def Ir.rename (f : Nat → Nat) : Ir → Ir
  | .ImmV d c => .ImmV (f d) c
  | .ImmF d c => .ImmF (f d) c
  | .ImmE d c => .ImmE (f d) c
  | .AddV d l r => .AddV (f d) (f l) (f r)
  | .AddVI d l c => .AddVI (f d) (f l) c
  | .AddF d l r => .AddF (f d) (f l) (f r)
  | .AddFI d l c => .AddFI (f d) (f l) c
  | .AddE d l r => .AddE (f d) (f l) (f r)
  | .AddEI d l c => .AddEI (f d) (f l) c
  | .AddEF d l r => .AddEF (f d) (f l) (f r)
  | .AddEFI d l c => .AddEFI (f d) (f l) c
  | .AddEFFI d l c => .AddEFFI (f d) (f l) c
  | .SubV d l r => .SubV (f d) (f l) (f r)
  | .SubVI d l c => .SubVI (f d) (f l) c
  | .SubVIN d c r => .SubVIN (f d) c (f r)
  | .SubF d l r => .SubF (f d) (f l) (f r)
  | .SubFI d l c => .SubFI (f d) (f l) c
  | .SubFIN d c r => .SubFIN (f d) c (f r)
  | .SubE d l r => .SubE (f d) (f l) (f r)
  | .SubEI d l c => .SubEI (f d) (f l) c
  | .SubEIN d c r => .SubEIN (f d) c (f r)
  | .SubEFI d l c => .SubEFI (f d) (f l) c
  | .SubEF d l r => .SubEF (f d) (f l) (f r)
  | .MulV d l r => .MulV (f d) (f l) (f r)
  | .MulVI d l c => .MulVI (f d) (f l) c
  | .MulF d l r => .MulF (f d) (f l) (f r)
  | .MulFI d l c => .MulFI (f d) (f l) c
  | .MulE d l r => .MulE (f d) (f l) (f r)
  | .MulEI d l c => .MulEI (f d) (f l) c
  | .MulEFI d l c => .MulEFI (f d) (f l) c
  | .MulEF d l r => .MulEF (f d) (f l) (f r)
  | .DivF d l r => .DivF (f d) (f l) (f r)
  | .DivFI d l c => .DivFI (f d) (f l) c
  | .DivFIN d c r => .DivFIN (f d) c (f r)
  | .DivE d l r => .DivE (f d) (f l) (f r)
  | .DivEI d l c => .DivEI (f d) (f l) c
  | .DivEIN d c r => .DivEIN (f d) c (f r)
  | .DivEFI d l c => .DivEFI (f d) (f l) c
  | .DivEFIN d c r => .DivEFIN (f d) c (f r)
  | .DivEF d l r => .DivEF (f d) (f l) (f r)
  | .NegV d x => .NegV (f d) (f x)
  | .NegF d x => .NegF (f d) (f x)
  | .NegE d x => .NegE (f d) (f x)
  | .InvV d x => .InvV (f d) (f x)
  | .InvF d x => .InvF (f d) (f x)
  | .InvE d x => .InvE (f d) (f x)
  | .Select bit d1 d2 l r => .Select (f bit) (f d1) (f d2) (f l) (f r)
  | .AssertEqV l r => .AssertEqV (f l) (f r)
  | .AssertEqF l r => .AssertEqF (f l) (f r)
  | .AssertEqE l r => .AssertEqE (f l) (f r)
  | .AssertEqVI l c => .AssertEqVI (f l) c
  | .AssertEqFI l c => .AssertEqFI (f l) c
  | .AssertEqEI l c => .AssertEqEI (f l) c
  | .AssertNeV l r => .AssertNeV (f l) (f r)
  | .AssertNeF l r => .AssertNeF (f l) (f r)
  | .AssertNeE l r => .AssertNeE (f l) (f r)
  | .AssertNeVI l c => .AssertNeVI (f l) c
  | .AssertNeFI l c => .AssertNeFI (f l) c
  | .AssertNeEI l c => .AssertNeEI (f l) c
  | .CircuitV2Poseidon2PermuteKoalaBear dst src => .CircuitV2Poseidon2PermuteKoalaBear (fun i => f (dst i)) (fun i => f (src i))
  | .CircuitV2HintBitsF out x => .CircuitV2HintBitsF (out.map f) (f x)
  | .CircuitV2CommitPublicValues all => .CircuitV2CommitPublicValues (all.map f)
  | .PrintV x => .PrintV (f x)
  | .PrintF x => .PrintF (f x)
  | .PrintE x => .PrintE (f x)
  | .CircuitV2HintFelts out => .CircuitV2HintFelts (out.map f)
  | .CircuitV2HintExts out => .CircuitV2HintExts (out.map f)
  | .CircuitExt2Felt out x => .CircuitExt2Felt (fun i => f (out i)) (f x)
  | .CircuitV2Ext2Felt out x => .CircuitV2Ext2Felt (fun i => f (out i)) (f x)
  | .CircuitV2PrefixSumChecks z u accs fields x1 x2 => .CircuitV2PrefixSumChecks (f z) (f u) (accs.map f) (fields.map f) (x1.map f) (x2.map f)
  | .CycleTrackerV2Enter => .CycleTrackerV2Enter
  | .CycleTrackerV2Exit => .CycleTrackerV2Exit
  | .ReduceE x => .ReduceE (f x)

/-- A commitment lists all public values, so that its digest registers are entries of its list. -/
def Ir.full : Ir → Bool
  | .CircuitV2CommitPublicValues all => decide (248 ≤ all.length)
  | _ => true

/-- Equality of operations as a Boolean. Registers given as functions are
compared entry by entry, so that the kernel can evaluate the comparison. -/
def Ir.same (a b : Ir) : Bool :=
  match a with
  | .CircuitV2Poseidon2PermuteKoalaBear dst src =>
    match b with
    | .CircuitV2Poseidon2PermuteKoalaBear dst' src' =>
      List.ofFn dst == List.ofFn dst' && List.ofFn src == List.ofFn src'
    | _ => false
  | .CircuitExt2Felt o x =>
    match b with
    | .CircuitExt2Felt o' x' => List.ofFn o == List.ofFn o' && x == x'
    | _ => false
  | .CircuitV2Ext2Felt o x =>
    match b with
    | .CircuitV2Ext2Felt o' x' => List.ofFn o == List.ofFn o' && x == x'
    | _ => false
  | _ => decide (a = b)

theorem Ir.same_eq {a b : Ir} (h : a.same b = true) : a = b := by
  unfold Ir.same at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [List.ofFn_injective h.1, List.ofFn_injective h.2]
    · exact absurd h (by simp)
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [List.ofFn_injective h.1, h.2]
    · exact absurd h (by simp)
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [List.ofFn_injective h.1, h.2]
    · exact absurd h (by simp)
  · exact of_decide_eq_true h

/-- Equality of lists of operations as a Boolean. -/
def sameOps : List Ir → List Ir → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && sameOps as bs
  | _, _ => false

theorem sameOps_eq : ∀ {as bs : List Ir}, sameOps as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [sameOps, Bool.and_eq_true] at h
    rw [Ir.same_eq h.1, sameOps_eq h.2]
  | [], _ :: _, h => absurd h (by simp [sameOps])
  | _ :: _, [], h => absurd h (by simp [sameOps])

variable {A B : Type}

theorem chain_map (g : A → B) (ρ : B → Block Base) : ∀ (rows : List (Bit A)) (acc felt : A),
    Chain ρ (g acc) (g felt) (rows.map (Bit.map g)) ↔ Chain (ρ ∘ g) acc felt rows
  | [], _, _ => Iff.rfl
  | b :: rest, _, _ => by
    simp only [List.map_cons, Chain, Bit.map, Function.comp_apply]
    rw [chain_map g ρ rest b.acc b.felt]

/-- An operation at mapped operands holds exactly if the operation holds for the values read through the map. -/
theorem Dsl.holds_map (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base) (g : A → B)
    (ρ : B → Block Base) (live : B → Prop) (d : Dsl A) :
    (d.map g).holds perm pv ρ live ↔ d.holds perm pv (ρ ∘ g) (live ∘ g) := by
  cases d with
  | prefixSum z u rows => exact chain_map g ρ rows u z
  | _ => exact Iff.rfl

theorem val_ren (f : Nat → Nat) (ρ : Nat → Block Base) : Arg.val ρ ∘ Arg.ren f = Arg.val (ρ ∘ f) := by
  funext x
  cases x <;> rfl

theorem zip_bits (f : Nat → Nat) : ∀ x1 x2 accs fields : List Nat,
    (((x1.map f).zip ((x2.map f).zip ((accs.map f).zip (fields.map f)))).map fun p =>
      (⟨.reg p.1, .reg p.2.1, .reg p.2.2.1, .reg p.2.2.2⟩ : Bit Arg)) =
    ((x1.zip (x2.zip (accs.zip fields))).map fun p =>
      (⟨.reg p.1, .reg p.2.1, .reg p.2.2.1, .reg p.2.2.2⟩ : Bit Arg)).map (Bit.map (Arg.ren f))
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl
  | _ :: _, _ :: _, _ :: _, [] => rfl
  | a :: x1, b :: x2, c :: accs, d :: fields => by
    simp only [List.map_cons, List.zip_cons_cons, Bit.map, Arg.ren]
    rw [zip_bits f x1 x2 accs fields]

/-- The arm of a renamed operation is the arm of the operation at renamed operands. -/
theorem Ir.norm_rename (f : Nat → Nat) (ir : Ir) (full : ir.full = true) :
    (ir.rename f).norm = ir.norm.map (Arg.ren f) := by
  cases ir with
  | AssertEqVI l c | AssertEqFI l c | AssertEqEI l c =>
    simp only [Ir.rename, Ir.norm]
    split <;> rfl
  | CircuitV2HintBitsF out x | CircuitV2HintFelts out | CircuitV2HintExts out =>
    simp [Ir.rename, Ir.norm, Dsl.map, Arg.ren, Function.comp_def]
  | CircuitExt2Felt out x =>
    simp [Ir.rename, Ir.norm, Dsl.map, Arg.ren, List.ofFn_succ]
  | CircuitV2CommitPublicValues all =>
    have long : 248 ≤ all.length := by simpa [Ir.full] using full
    simp only [Ir.rename, Ir.norm, Dsl.map, List.map_map, Dsl.commit.injEq]
    refine ⟨funext fun i => ?_, by simp [Function.comp_def, Arg.ren]⟩
    have at' : Ir.norm.encodingDigest + i.val < all.length := by
      have := i.isLt
      simp only [Ir.norm.encodingDigest]
      omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem at', Arg.ren]
  | CircuitV2PrefixSumChecks z u accs fields x1 x2 =>
    simp only [Ir.rename, Ir.norm, Dsl.map, Arg.ren, zip_bits]
  | _ => rfl

/-- A renamed operation holds for register values exactly if the operation
holds for the values read through the renaming. -/
theorem Ir.holds_rename (perm : (Fin 16 → Base) → Fin 16 → Base) (pv : Fin 8 → Base)
    (f : Nat → Nat) (ρ : Nat → Block Base) (live : Arg → Prop) (ir : Ir) (full : ir.full = true) :
    (ir.rename f).holds perm pv ρ live ↔ ir.holds perm pv (ρ ∘ f) (live ∘ Arg.ren f) := by
  rw [Ir.holds, Ir.norm_rename f ir full, Dsl.holds_map, val_ren]
  rfl

end zkm_recursion_core.compiler

namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler

variable {out : Output}

/-- Rows that carry a compiled program which contains the operations `seg` at
the registers `f`, between any operations, execute every operation of the
program, and the operations of `seg` hold for the register values read through `f`. -/
theorem segment_lowered (f : Nat → Nat) (pre seg post : List Ir)
    (full : ∀ ir ∈ seg, ir.full = true)
    (h : compile (pre ++ seg.map (Ir.rename f) ++ post) = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (balanced : Balanced rows)
    (same : (program rows).Perm out.program) :
    ∃ mem : Base → Block Base,
      (∀ ir ∈ pre ++ seg.map (Ir.rename f) ++ post,
        ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∀ ir ∈ seg, ir.holds hash (digest v) (out.values mem ∘ f) (out.live ∘ Arg.ren f) := by
  obtain ⟨mem, -, holds⟩ := program_sound h small v rows valid balanced same
  refine ⟨mem, holds, fun ir hir => ?_⟩
  refine (Ir.holds_rename _ _ f _ _ ir (full ir hir)).mp (holds _ ?_)
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hir))

end Proofs.Ziren.ZkmRecursionCore
