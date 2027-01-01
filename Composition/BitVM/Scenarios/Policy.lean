import Composition.BitVM.Regions.Proofs

/-! A finite check on guard traces implies an obligation on every reachable
input. The expectations are supplied by the scenario specification. -/
namespace Composition.BitVM.Scenarios
open Machine Regions

deriving instance DecidableEq for Field, Site, Owner, Op

structure Condition where
  op : Op
  index : Nat
  value : Bool
  deriving DecidableEq

structure Rule where
  given : List Condition
  commit : Bool
  writes : List Op
  deriving DecidableEq

/-- A skipped comparison satisfies neither a positive nor a negative test. -/
def Condition.holds (c : Condition) (ops : List Op) (r : Region) : Bool :=
  (ops.zip r.trace).any fun (op, decisions) =>
    decide (op = c.op ∧ decisions[c.index]? = some c.value)

def Rule.matchesPath (q : Rule) (ops : List Op) (r : Region) : Bool :=
  q.given.all fun c => c.holds ops r

def selected (e : Entry) (rules : List Rule) (r : Region) :=
  rules.filter fun q => q.matchesPath (program e) r

/-- All applicable rules must agree, including the order and multiplicity of writes. -/
def checks (e : Entry) (rules : List Rule) : Bool :=
  (regions (program e)).all fun r =>
    excluded e r || ((selected e rules r).isEmpty == false &&
      (selected e rules r).all fun q =>
        decide (q.commit = r.committed ∧ q.writes = effects (program e) r))

def unreachable (e : Entry) (q : Rule) : Bool :=
  (regions (program e)).all fun r => !(q.matchesPath (program e) r) || excluded e r

variable {ι γ α : Type} [DecidableEq ι] [DecidableEq γ] [DecidableEq α]
variable (W : World ι α) [DecidablePred W.accepted] (a : Args ι γ α)
variable (e : Entry) (s : State ι γ α) (r : Region)

theorem policy_sound (rules : List Rule) (ok : checks e rules = true)
    (reach : Reachable W s) (path : Follows W a (program e) s r) :
    (∃ q ∈ rules, q.matchesPath (program e) r = true) ∧
    ∀ q ∈ rules, q.matchesPath (program e) r = true →
      q.commit = r.committed ∧ q.writes = effects (program e) r ∧
      (∀ out, Machine.exec W a out (program e) s ↔
        q.commit = true ∧ out = after W a q.writes s) ∧
      (q.commit = false → after W a q.writes s = s) := by
  have eq := (follows_iff W a _ _ _).mp path
  have member : r ∈ regions (program e) := eq.symm ▸ coverage W a (program e) s
  have live : excluded e r = false := eq.symm ▸ reachable_region W a e s reach
  have facts := List.all_eq_true.mp ok r member
  simp only [live, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at facts
  constructor
  · have nonempty := facts.1
    cases h : selected e rules r with
    | nil => simp [h] at nonempty
    | cons q qs =>
      have mem : q ∈ selected e rules r := by simp [h]
      exact ⟨q, List.mem_filter.mp mem⟩
  · intro q mem yes
    obtain ⟨c, w⟩ := facts.2 q (List.mem_filter.mpr ⟨mem, yes⟩)
    exact ⟨c, w, by rw [c, w]; exact outcome W a _ _ _ path⟩

theorem exclusion_sound (q : Rule) (ok : unreachable e q = true)
    (reach : Reachable W s) (path : Follows W a (program e) s r) :
    q.matchesPath (program e) r = false := by
  rw [(follows_iff W a _ _ _).mp path]
  have h := List.all_eq_true.mp ok _ (coverage W a (program e) s)
  simpa [reachable_region W a e s reach] using h

end Composition.BitVM.Scenarios
