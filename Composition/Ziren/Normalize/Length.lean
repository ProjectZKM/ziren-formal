module

public import Composition.Ziren.Normalize.Proofs
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Bounds

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine

variable {A W : Type}

private def Counts (p : Row F) (xs : List A) : Prop :=
  bits 16 (summary p).startShard →
    (summary p).nextShard.val = (summary p).startShard.val + xs.length

variable {valid : A → Prop} {observe : A → Input}
  {H : HashWords F} {k : Digest F} {flag : F}

private theorem leaf_count {p : Row F} {xs : List A}
    (leaf : Leaf (frontend valid observe) p xs) : Counts p xs := by
  obtain ⟨x, rfl, _, norm⟩ := leaf
  intro small
  rw [show summary p = projected (observe x) from norm] at small ⊢
  simp only [projected, BuilderIR.Expr.eval, Nat.cast_one, Nat.cast_zero, add_zero,
    List.length_singleton] at small ⊢
  obtain ⟨v, hv, eq⟩ := small
  rw [eq]
  have h : v + 1 < KoalaBear.fieldSize := by change _ < 2130706433; omega
  have h' : v < KoalaBear.fieldSize := by omega
  rw [ZMod.val_natCast_of_lt h']
  simpa using ZMod.val_natCast_of_lt h

/-- After the first child, each Compose adjacency check supplies the next
child's range premise and transports its starting coordinate. -/
private theorem fold_count {ps : List (Row F)} {xs : List A} {out acc : Summary F}
    (parts : Blocks Counts ps xs)
    (ok : foldRest (fun a q => Adjacent k (H (reduceWords q)) (stored q) a (summary q))
      (fun a q => joinSegments k flag a (summary q)) out acc ps) :
    out.startShard = acc.startShard ∧ out.nextShard.val = acc.nextShard.val + xs.length := by
  induction parts generalizing acc with
  | nil =>
    simp only [foldRest] at ok
    simp [← ok]
  | cons child _ ih =>
    obtain ⟨check, rest⟩ := ok
    obtain ⟨_, _, _, _, _, link, _, _, _, small, _⟩ := check
    obtain ⟨start, finish⟩ := ih rest
    simp only [joinSegments] at start finish
    exact ⟨start, by rw [finish, child small, ← link, List.length_append, Nat.add_assoc]⟩

private theorem compose_count {ps : List (Row F)} {xs : List A} {out : Summary F}
    (parts : Blocks Counts ps xs) (ok : Compose summary H k flag out ps) :
    out.nextShard.val = out.startShard.val + xs.length := by
  cases parts with
  | nil => exact (show False from ok).elim
  | cons child rest =>
    obtain ⟨start, finish⟩ := fold_count rest ok.2
    simp only [beginSegment] at start finish
    rw [start, finish, child ok.1.2.2.1, List.length_append, Nat.add_assoc]

variable {C : CompressPair F} {V : VerifyChild F W} {n : Fin 249}

private theorem tree_count {d : Nat} {p : Row F} {xs : List A}
    (tree : Tree (frontend valid observe) H C V n k d p xs) : Counts p xs := by
  induction d generalizing p xs with
  | zero => exact leaf_count tree
  | succ d ih =>
    rw [Tree] at tree
    rcases tree with leaf | ⟨auth, cs, flag, r, size, ok, parts⟩
    · exact leaf_count leaf
    obtain ⟨_, fold, _, rfl⟩ :=
      (Proofs.Ziren.ZkmRecursionCircuit.compress_program_iff H C V n true k auth cs flag r p size).mp ok
    intro _
    unfold reduceRow
    rw [digest_view]
    exact compose_count (parts.map (fun _ _ sub => ih sub)) fold

/-- For a complete tree of single-shard Normalize leaves the terminal
shard coordinate counts the original fragments, even for unbalanced trees.
Every non-root leaf gets its range check from its parent. -/
theorem complete_tree {d : Nat} {p : Row F} {xs : List A}
    (tree : Tree (frontend valid observe) H C V n k d p xs)
    (done : Complete (zkm_recursion_circuit.machine.boundary p)) :
    Spans (frontend valid observe).step p xs ∧
    (summary p).nextShard.val = 1 + xs.length := by
  refine ⟨tree_walk _ H C V n k (refines valid observe) d p xs tree, ?_⟩
  have start : (summary p).startShard = 1 := done.2.1
  have range : bits 16 (summary p).startShard := ⟨1, by decide, by simpa using start⟩
  rw [tree_count tree range, start]
  simp
  decide

end Composition.Ziren.Normalize
