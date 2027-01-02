module

public import Projects.Ziren.ZkmRecursionGnark.Generated.Permutation
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Circuit
public import Projects.Ziren.ZkmRecursionCore.Proofs.Extension
public import Projects.Ziren.ZkmRecursionCore.Proofs.Memory
public import Lib.StraightLine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The circuit with the constants of the Go code, over the extension field of the host and with
the permutations of the host. -/
namespace zkm_recursion_gnark.circuit
open chip packing Spec.Ziren.Machine permutation Proofs.Ziren.ZkmRecursionCore

/-- The constants that the Go code has in `constants.go` and `diagonal.go`. -/
def goTables : Tables := ⟨goRc3, goRc16, goDiagonal⟩

noncomputable instance : Algebra (ZMod modulus) KoalaBear.Ext5 :=
  inferInstanceAs (Algebra KoalaBear.Field KoalaBear.Ext5)

/-- The element with the given coefficients, as the recursion machine stores it. -/
noncomputable def element (c : Fin 5 → ZMod modulus) : KoalaBear.Ext5 := Spec.Ziren.Machine.element c

/-- The coefficients of an element. -/
noncomputable def coefficients (x : KoalaBear.Ext5) : Fin 5 → ZMod modulus :=
  Function.invFun element x

theorem represents : Represents element coefficients where
  root := by
    refine ⟨root, by linear_combination root_eq, fun c => ?_⟩
    rw [Fin.sum_univ_five]
    refine (element_eq c).trans ?_
    show embed (c 0) + embed (c 1) * root + embed (c 2) * root ^ 2 + embed (c 3) * root ^ 3 +
      embed (c 4) * root ^ 4 = embed (c 0) * root ^ 0 + embed (c 1) * root ^ 1 +
      embed (c 2) * root ^ 2 + embed (c 3) * root ^ 3 + embed (c 4) * root ^ 4
    ring
  coords c := Function.leftInverse_invFun (fun _ _ h => element_inj.mp h) c

theorem entry_out (rc : List (List Nat)) (k i : Nat) (h : rc.length ≤ k) : entry rc k i = 0 := by
  simp [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem goTables_checked : goTables.Checked where
  small k i := by
    have rows : ∀ row ∈ goRc16, ∀ x ∈ row, x ≤ 2 ^ 32 := by decide +kernel
    show entry goRc16 k i ≤ _
    unfold entry
    by_cases h : k < goRc16.length
    · have e : goRc16.getD k [] = goRc16[k] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      rw [e]
      by_cases g : i < goRc16[k].length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem g, Option.getD_some]
        exact rows _ (List.getElem_mem h) _ (List.getElem_mem g)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp g)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h)]
  diagonal := by decide

/-- Modulo the field order the Go constants are those of the recursion machine. -/
theorem rc16_eq : ∀ k < 30, ∀ i < 16,
    entry goRc16 k i % 2130706433 = (zkm_recursion_core.chips.roundConstants.getD k []).getD i 0 := by
  decide +kernel

theorem constants_eq : (fun k (i : Fin 16) => (entry goRc16 k i : ZMod modulus)) =
    (Hash.constants : Nat → Hash.State Base) := by
  funext k i
  show (entry goRc16 k i : ZMod modulus) =
    (((zkm_recursion_core.chips.roundConstants.getD k []).getD i 0 : Nat) : ZMod modulus)
  by_cases h : k < 30
  · rw [← rc16_eq k h i i.isLt]
    exact (ZMod.natCast_mod _ _).symm
  · have l : zkm_recursion_core.chips.roundConstants.length = 30 := by decide +kernel
    have l' : goRc16.length = 30 := by decide +kernel
    rw [entry_out _ _ _ (by omega)]
    have e : zkm_recursion_core.chips.roundConstants.getD k [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [e]; rfl

/-- The permutation of width 16 of the circuit is the permutation of the recursion machine. -/
theorem perm16_eq (l : List (ZMod modulus)) :
    goTables.perm16 l = List.ofFn (hash fun i => l.getD i 0) := by
  have := constants_eq
  show List.ofFn (Hash.permutation (fun k i => (entry goRc16 k i : ZMod modulus)) _) = _
  rw [this]; rfl

/-- The context of the opcode semantics with the constants of the Go code. -/
noncomputable def hostContext (w : Assignment scalar) : Ctx scalar modulus KoalaBear.Ext5 :=
  w.context goTables (fun l => List.ofFn (hash fun i => l.getD i 0)) element coefficients

theorem host_sound {w : Assignment scalar} (hw : w.Checked) {s s' : Wires scalar} (k : Nat)
    (irs : List Ir) (hi : ∀ ir ∈ irs, ir.Regular) (hs : s.Bounded)
    (h : Satisfied goTables w s (emit.run k irs).2 s') :
    Ir.Run (hostContext w) (s.values element).restrict irs (s'.values element).restrict := by
  have e : goTables.perm16 = fun l => List.ofFn (hash fun i => l.getD i 0) := funext perm16_eq
  have := circuit_sound represents goTables_checked hw k irs hi hs h
  rwa [e] at this

/-! ### The permutation over BN254 -/

/-- The Go constants are those of the host. -/
theorem rc3_eq : goRc3 = hostRc3 := by decide +kernel

open Lib.StraightLine in
/-- Evaluate the three values before the continuation. -/
def settle {α : Type} (s : Fin 3 → ZMod scalar) (k : (Fin 3 → ZMod scalar) → α) : α :=
  force (s 0).val fun a => force (s 1).val fun b => force (s 2).val fun c =>
    k ![(a : ZMod scalar), b, c]

theorem settle_eq {α : Type} (s : Fin 3 → ZMod scalar) (k : (Fin 3 → ZMod scalar) → α) :
    settle s k = k s := by
  simp only [settle, Lib.StraightLine.force_eq, ZMod.natCast_zmod_val]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Apply functions in order, each to a value that is already evaluated. -/
def evaluate {α : Type} (k : (Fin 3 → ZMod scalar) → α) :
    List ((Fin 3 → ZMod scalar) → Fin 3 → ZMod scalar) → (Fin 3 → ZMod scalar) → α
  | [], s => k s
  | f :: fs, s => settle (f s) (evaluate k fs)

theorem evaluate_eq {α : Type} (k : (Fin 3 → ZMod scalar) → α)
    (fs : List ((Fin 3 → ZMod scalar) → Fin 3 → ZMod scalar)) (s : Fin 3 → ZMod scalar) :
    evaluate k fs s = k (fs.foldl (fun s f => f s) s) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => rw [evaluate, settle_eq, ih]; rfl

/-- The sixty-five steps of the permutation. -/
def steps (rc : List (List Nat)) : List ((Fin 3 → ZMod scalar) → Fin 3 → ZMod scalar) :=
  native.mix :: (List.range 4).map (fun k s => native.outerRound rc s k) ++
    (List.range' 4 56).map (fun k s => native.innerRound rc s k) ++
    (List.range' 60 4).map fun k s => native.outerRound rc s k

theorem steps_eq (rc : List (List Nat)) (s : Fin 3 → ZMod scalar) :
    native.permute rc s = (steps rc).foldl (fun s f => f s) s := by
  simp only [native.permute, steps, List.foldl_append, List.foldl_cons, List.foldl_map]

/-- On the two inputs of the probe the Go permutation has the values of the host permutation. -/
theorem samples_eq : ∀ x ∈ hostSamples,
    native.permuteList goRc3 (x.1.map Nat.cast) = x.2.map (Nat.cast : Nat → ZMod scalar) := by
  have h : hostSamples.all (fun x =>
      evaluate (fun t => decide (List.ofFn t = x.2.map (Nat.cast : Nat → ZMod scalar))) (steps goRc3)
        fun i => (x.1.map (Nat.cast : Nat → ZMod scalar)).getD i 0) = true := by decide +kernel
  intro x hx
  have h := List.all_eq_true.mp h x hx
  rw [evaluate_eq] at h
  rw [native.permuteList, steps_eq]
  exact of_decide_eq_true h

end zkm_recursion_gnark.circuit
