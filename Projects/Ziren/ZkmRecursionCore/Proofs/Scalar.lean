module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Compiled
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.AssertComplete
public import Projects.Ziren.ZkmRecursionCircuit.Generated.Callers

@[expose] public section

/-! The scalar builder instructions as compiled operations, and the completion
checks from the constraints of the machine to the public values. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler BuilderIR
open zkm_recursion_circuit.machine

/-- The operation that the exporter printed as this scalar instruction. -/
def toIr : Instr → Option Ir
  | .set d (.imm c) => some (.ImmF d c)
  | .set d (.add (.input l) (.input r)) => some (.AddF d l r)
  | .set d (.add (.input l) (.imm c)) => some (.AddFI d l c)
  | .set d (.sub (.input l) (.input r)) => some (.SubF d l r)
  | .set d (.sub (.input l) (.imm c)) => some (.SubFI d l c)
  | .set d (.sub (.imm c) (.input r)) => some (.SubFIN d c r)
  | .set d (.mul (.input l) (.input r)) => some (.MulF d l r)
  | .set d (.mul (.input l) (.imm c)) => some (.MulFI d l c)
  | .check (.compare (.eq (.input l) (.input r))) => some (.AssertEqF l r)
  | .check (.compare (.eq (.input l) (.imm c))) => some (.AssertEqFI l c)
  | .check (.compare (.ne (.input l) (.input r))) => some (.AssertNeF l r)
  | .check (.compare (.ne (.input l) (.imm c))) => some (.AssertNeFI l c)
  | _ => none

variable (bits : Nat → Base → Prop)

/-- A register file satisfies an instruction: an assignment as an equation, a check as stated. -/
def Sat (σ : Store Base) : Instr → Prop
  | .set d e => σ d = e.eval σ
  | .check g => (g.map (Expr.eval σ)).holds bits

theorem block_f (c : Nat) : (fun i => ((Imm.f c).block i : Base)) = single (c : Base) := by
  funext i
  fin_cases i <;> simp [Imm.block, single]

variable {perm : (Fin 16 → Base) → Fin 16 → Base} {pv : Fin 8 → Base}

/-- A compiled scalar operation holds for the first coordinates of its registers. -/
theorem scalar_sat {i : Instr} {ir : Ir} (h : toIr i = some ir) {ρ : Nat → Block Base}
    {live : Arg → Prop} (holds : ir.holds perm pv ρ live) : Sat bits (fun j => ρ j 0) i := by
  have zero : single ((0 : Nat) : Base) = single 0 := by simp
  have one : single ((1 : Nat) : Base) = single 1 := by simp
  unfold toIr at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [Ir.holds, Ir.norm, Dsl.holds, Arg.val, block_f] at holds <;>
    simp only [Sat, Expr.eval, Gate.map, compareMap, Gate.holds]
  · rw [holds]; rfl
  · exact holds.2.2.2 (fun h => nomatch h)
  · exact holds.2.2.2 (fun h => nomatch h)
  · exact holds.2.2.2 (fun h => nomatch h)
  · exact holds.2.2.2 (fun h => nomatch h)
  · exact holds.2.2.2 (fun h => nomatch h)
  · exact holds.2.2.2 (fun h => nomatch h)
  · exact holds.2.2.2 (fun h => nomatch h)
  · exact congrFun (holds zero).1 0
  · next l c =>
    by_cases e : c = 0
    · simp only [e, ite_true, block_f] at holds
      rw [holds zero, e]
      simp [single]
    · simp only [e, ite_false, block_f] at holds
      rw [(holds zero).1]
      rfl
  · intro e
    obtain ⟨ne, sg⟩ := holds one
    obtain ⟨a, b⟩ := sg trivial
    exact ne (by rw [a, b, e])
  · intro e
    obtain ⟨ne, sg⟩ := holds one
    obtain ⟨a, -⟩ := sg trivial
    exact ne (by rw [a, e])

/-- A register file that satisfies every instruction is unchanged by the run, and every check holds. -/
theorem run_fixed (σ : Store Base) : ∀ code : List Instr, (∀ i ∈ code, Sat bits σ i) →
    (BuilderIR.run σ code).1 = σ ∧ ∀ g ∈ (BuilderIR.run σ code).2, g.holds bits
  | [], _ => ⟨rfl, by simp [BuilderIR.run]⟩
  | .set d e :: code, sat => by
    have same : write σ d (e.eval σ) = σ := by
      funext j
      have := sat _ List.mem_cons_self
      simp only [Sat] at this
      by_cases hj : j = d <;> simp [write, hj, this]
    rw [BuilderIR.run, same]
    exact run_fixed σ code fun i hi => sat i (List.mem_cons_of_mem _ hi)
  | .check g :: code, sat => by
    obtain ⟨store, checks⟩ := run_fixed σ code fun i hi => sat i (List.mem_cons_of_mem _ hi)
    refine ⟨store, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    exacts [sat _ List.mem_cons_self, checks c hc]

section scope

variable {F : Type} [Field F]

def reads : Expr Nat → List Nat
  | .input x => [x]
  | .imm _ => []
  | .add x y | .sub x y | .mul x y => reads x ++ reads y

def gateReads : Gate (Expr Nat) → List Nat
  | .compare (.eq x y) | .compare (.ne x y) => reads x ++ reads y
  | .range _ x => reads x

/-- Every read is of an input register or of an earlier assignment. -/
def inScope : List Nat → List Instr → Bool
  | _, [] => true
  | known, .set d e :: rest => (reads e).all (· ∈ known) && inScope (d :: known) rest
  | known, .check g :: rest => (gateReads g).all (· ∈ known) && inScope known rest

theorem eval_agree {s s' : Store F} : ∀ e : Expr Nat, (∀ j ∈ reads e, s j = s' j) →
    e.eval s = e.eval s'
  | .input x, h => h x (by simp [reads])
  | .imm _, _ => rfl
  | .add x y, h => by
    simp only [reads, List.mem_append] at h
    simp only [Expr.eval, eval_agree x fun j hj => h j (.inl hj),
      eval_agree y fun j hj => h j (.inr hj)]
  | .sub x y, h => by
    simp only [reads, List.mem_append] at h
    simp only [Expr.eval, eval_agree x fun j hj => h j (.inl hj),
      eval_agree y fun j hj => h j (.inr hj)]
  | .mul x y, h => by
    simp only [reads, List.mem_append] at h
    simp only [Expr.eval, eval_agree x fun j hj => h j (.inl hj),
      eval_agree y fun j hj => h j (.inr hj)]

theorem gate_agree {s s' : Store F} (g : Gate (Expr Nat)) (h : ∀ j ∈ gateReads g, s j = s' j) :
    g.map (Expr.eval s) = g.map (Expr.eval s') := by
  cases g with
  | compare c =>
    cases c <;> simp only [gateReads, List.mem_append] at h <;>
      simp only [Gate.map, compareMap, eval_agree _ fun j hj => h j (.inl hj),
        eval_agree _ fun j hj => h j (.inr hj)]
  | range n x => simp only [Gate.map, eval_agree x h]

/-- The checks of a inScope program depend on the known registers only. -/
theorem run_agree : ∀ (code : List Instr) (known : List Nat) (s s' : Store F),
    inScope known code = true → (∀ j ∈ known, s j = s' j) → (BuilderIR.run s code).2 = (BuilderIR.run s' code).2
  | [], _, _, _, _, _ => rfl
  | .set d e :: code, known, s, s', sc, agree => by
    simp only [inScope, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at sc
    have same := eval_agree e fun j hj => agree j (sc.1 j hj)
    rw [BuilderIR.run, BuilderIR.run]
    refine run_agree code (d :: known) _ _ sc.2 fun j hj => ?_
    rcases List.mem_cons.mp hj with rfl | hj
    · simp [write, same]
    · by_cases e' : j = d <;> simp [write, e', same, agree j hj]
  | .check g :: code, known, s, s', sc, agree => by
    simp only [inScope, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at sc
    simp only [BuilderIR.run, gate_agree g fun j hj => agree j (sc.1 j hj),
      run_agree code known s s' sc.2 agree]

end scope

/-- Registers of the public values that the completion checks read, and the flag. -/
def ports : List Nat := [33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 239, 249]

theorem all_hold (l : List (FeltAssertion Base))
    (h : ∀ g ∈ l.map Gate.compare, Gate.holds bits g) : FeltAssertion.AllHold l := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    have head := h _ (List.mem_map.mpr ⟨c, List.mem_cons_self, rfl⟩)
    have rest := ih fun g hg => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      exact h _ (List.mem_map.mpr ⟨a, List.mem_cons_of_mem _ ha, rfl⟩)
    cases c <;> exact ⟨head, rest⟩

set_option maxRecDepth 8192 in
/-- A register file that satisfies the completion trace satisfies the assertions on the
boundary values in its public-value registers. Slot `k` is register `k + 1`. -/
theorem completion_checks (σ : Store Base) (sat : ∀ i ∈ completeCode, Sat bits σ i) :
    FeltAssertion.AllHold (assert_complete (boundary fun k => σ (k.val + 1)) (σ 249)) := by
  refine all_hold bits _ ?_
  rw [← Proofs.Ziren.ZkmRecursionCircuit.complete_run,
    ← run_agree completeCode ports σ _ (by decide +kernel) ?_]
  · exact (run_fixed bits σ completeCode sat).2
  · intro j hj
    simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl

end Proofs.Ziren.ZkmRecursionCore
