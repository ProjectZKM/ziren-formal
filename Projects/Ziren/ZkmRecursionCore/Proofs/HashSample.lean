module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Hash

@[expose] public section

/-! Kernel evaluation of the permutation on a sampled input. -/
namespace Proofs.Ziren.ZkmRecursionCore.Hash
open Spec.Ziren.Machine Spec.Ziren.Machine.Hash zkm_recursion_core.chips

section evaluation
variable {β : Type}

/-- Reduce a number to a literal before it is passed on. -/
def force (n : Nat) (k : Nat → β) : β := Nat.rec (k 0) (fun n _ => k (n + 1)) n

theorem force_eq (n : Nat) (k : Nat → β) : force n k = k n := by cases n <;> rfl

def forceAll : List Nat → (List Nat → β) → β
  | [], k => k []
  | n :: ns, k => force n fun n => forceAll ns fun ns => k (n :: ns)

theorem forceAll_eq (ns : List Nat) (k : List Nat → β) : forceAll ns k = k ns := by
  induction ns generalizing k with
  | nil => rfl
  | cons n ns ih => rw [forceAll, force_eq, ih]

def settle (s : State Base) (k : State Base → β) : β :=
  forceAll (List.ofFn fun i => (s i).val) fun ns => k fun i => (ns.getD i 0 : Base)

theorem settle_eq (s : State Base) (k : State Base → β) : settle s k = k s := by
  rw [settle, forceAll_eq]
  congr 1
  funext i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Fin.eta,
    Option.getD_some, ZMod.natCast_val, ZMod.cast_id', id_eq]

def evaluate (k : State Base → β) : List (State Base → State Base) → State Base → β
  | [], s => settle s k
  | f :: fs, s => settle s fun s => evaluate k fs (f s)

theorem evaluate_eq (k : State Base → β) (fs : List (State Base → State Base)) (s : State Base) :
    evaluate k fs s = k (fs.foldl (fun s f => f s) s) := by
  induction fs generalizing s with
  | nil => exact settle_eq s k
  | cons f fs ih => rw [evaluate, settle_eq, ih, List.foldl_cons]

/-- The rounds in the form of the extracted operations. -/
def rounds {K : Type} [Field K] (rc : Nat → State K) : List (State K → State K) :=
  layer :: ((List.range 4).map (fun r s => layer fun i => cube (s i + rc r i)) ++
    (List.range 20).map (fun r s => inner (cube (s 0 + rc (r + 4) 0)) s) ++
    (List.range 4).map fun r s => layer fun i => cube (s i + rc (r + 24) i))

theorem rounds_eq {K : Type} [Field K] (rc : Nat → State K) (s : State K) :
    permutation rc s = (rounds rc).foldl (fun s f => f s) s := by
  have outer (c s : State K) : (layer fun i => cube (s i + c i)) = externalRound c s := layer_eq _
  rw [rounds, List.foldl_cons, List.foldl_append, List.foldl_append, List.foldl_map,
    List.foldl_map, List.foldl_map]
  simp only [outer, inner_eq, layer_eq, permutation]

end evaluation

set_option maxRecDepth 100000 in
/-- The permutation agrees with the host transcript on the sampled input. -/
theorem sample_eq : List.ofFn (permutation constants fun i => (sampleInput.getD i 0 : Base)) =
    sampleOutput.map Nat.cast := by
  rw [rounds_eq]
  have h : evaluate (fun s => decide (List.ofFn s = sampleOutput.map Nat.cast)) (rounds constants)
      (fun i => (sampleInput.getD i 0 : Base)) = true := by decide +kernel
  rw [evaluate_eq] at h
  exact of_decide_eq_true h

end Proofs.Ziren.ZkmRecursionCore.Hash
