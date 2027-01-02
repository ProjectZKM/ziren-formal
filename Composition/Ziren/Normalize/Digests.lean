module

public import Composition.Ziren.Normalize.Checked

/-!
# The digests at the root

A Compose child without an execution shard keeps both digests, zero digests included. In a
certified tree with an execution shard, the two digests of the row are therefore those of the last
fragment that executes. At a completed root this fragment stops at PC zero, and the fragments after
it execute nothing.
-/

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine

variable {A W : Type}

/-- The deferred proofs digest of a fragment, Core slots 32 to 39. -/
def deferred (observe : A → Input) (x : A) : Digest F := (projected (observe x)).deferred

/-- Both digests of a fragment are those of the summary. -/
def Carries (observe : A → Input) (s : Summary F) (x : A) : Prop :=
  committed observe x = s.committed ∧ deferred observe x = s.deferred

/-- A summary without an execution shard has one pair of digests throughout. Otherwise some
fragment executes, no later one does, and it and the later ones carry the digests of the
summary. -/
def LastExecution (observe : A → Input) (s : Summary F) (xs : List A) : Prop :=
  (s.execution = 0 ∧ ∀ x ∈ xs, (observe x).cpu = false ∧ Carries observe s x) ∨
  (s.execution = 1 ∧ ∃ us x vs, xs = us ++ x :: vs ∧ (observe x).cpu = true ∧
    Carries observe s x ∧ ∀ v ∈ vs, (observe v).cpu = false ∧ Carries observe s v)

variable {valid : A → Prop} {observe : A → Input} {witness : A → Witness}
  {commitment : A → Digest F}
  {H : HashWords F} {C : CompressPair F} {V : VerifyChild F W} {n : Fin 249} {k : Digest F}

private theorem step_execution {flag : F} {a b : Summary F} {d source : Digest F}
    {xs ys : List A} (check : Adjacent k d source a b) (left : LastExecution observe a xs)
    (right : LastExecution observe b ys) :
    LastExecution observe (joinSegments k flag a b) (xs ++ ys) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, keep, _⟩ := check
  rcases right with ⟨idle, all⟩ | ⟨one, us, y, vs, rfl, cpu, here, later⟩
  · obtain ⟨com, dfr⟩ := keep idle
    have carry : ∀ x, Carries observe a x → Carries observe (joinSegments k flag a b) x :=
      fun x ⟨p, q⟩ => ⟨p.trans com, q.trans dfr⟩
    have same : (joinSegments k flag a b).execution = a.execution := by
      simp [joinSegments, idle]
    rcases left with ⟨zero, before⟩ | ⟨one, us, x, vs, rfl, cpu, here, later⟩
    · refine Or.inl ⟨same.trans zero, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨(before x hx).1, carry x (before x hx).2⟩
      · exact all x hx
    · refine Or.inr ⟨same.trans one, us, x, vs ++ ys, by simp, cpu, carry x here, fun v hv => ?_⟩
      rcases List.mem_append.mp hv with hv | hv
      · exact ⟨(later v hv).1, carry v (later v hv).2⟩
      · exact all v hv
  · exact Or.inr ⟨by simp [joinSegments, one], xs ++ us, y, vs, by simp, cpu, here, later⟩

private theorem fold_execution {flag : F} {ps : List (Row F)} {xs ys : List A}
    {acc out : Summary F}
    (parts : Blocks (fun p ys => LastExecution observe (summary p) ys) ps ys)
    (ok : foldRest (fun a q => Adjacent k (H (reduceWords q)) (stored q) a (summary q))
      (fun a q => joinSegments k flag a (summary q)) out acc ps)
    (start : LastExecution observe acc xs) : LastExecution observe out (xs ++ ys) := by
  induction parts generalizing acc xs with
  | nil =>
    simp only [foldRest] at ok
    simpa [← ok] using start
  | cons child _ ih =>
    simpa only [List.append_assoc] using ih ok.2 (step_execution ok.1 start child)

/-- The digests of a certified tree are those of its last fragment that executes. -/
theorem tree_execution {d : Nat} {p : Row F} {xs : List A}
    (tree : Tree (frontend valid observe) H C V n k d p xs) :
    LastExecution observe (summary p) xs := by
  refine tree_summary (LastExecution observe) ?_ ?_ tree
  · intro x p _ norm
    have run := (execution norm).2.2.1
    have carries : Carries observe (summary p) x := by
      rw [show summary p = projected (observe x) from norm]
      exact ⟨rfl, rfl⟩
    cases cpu : (observe x).cpu with
    | false =>
      refine Or.inl ⟨by simpa [cpu] using run, fun y hy => ?_⟩
      obtain rfl := List.mem_singleton.mp hy
      exact ⟨cpu, carries⟩
    | true =>
      exact Or.inr ⟨by simpa [cpu] using run, [], x, [], rfl, cpu, carries,
        fun v hv => absurd hv List.not_mem_nil⟩
  · intro flag out ps xs parts ok
    cases parts with
    | nil => exact (show False from ok).elim
    | cons child rest => exact fold_execution rest ok.2 child

/-- Fragments that keep their PC carry a final PC of zero back to the fragment before them. -/
private theorem idle_tail : ∀ (x : A) (vs : List A),
    (x :: vs).IsChain (fun a b => (observe a).core 41 = (observe b).core 40) →
    (∀ v ∈ vs, (observe v).core 40 = (observe v).core 41) →
    (∀ y, (x :: vs).getLast? = some y → (observe y).core 41 = 0) →
    (observe x).core 41 = 0 ∧
      ∀ v ∈ vs, (observe v).core 40 = 0 ∧ (observe v).core 41 = 0
  | x, [], _, _, stop => ⟨stop x rfl, fun _ h => absurd h List.not_mem_nil⟩
  | x, v :: vs, chain, idle, stop => by
    obtain ⟨link, rest⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨here, later⟩ := idle_tail v vs rest (fun w hw => idle w (List.mem_cons_of_mem _ hw))
      (fun y hy => stop y (by simpa using hy))
    have keeps := idle v List.mem_cons_self
    refine ⟨link.trans (keeps.trans here), fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨keeps.trans here, here⟩
    · exact later w hw

/-- **The digests at a completed root.** In a complete certified tree whose Normalize calls were
accepted, some fragment executes and stops at PC zero, no later fragment executes, and both digests
of the row are the digests of this fragment. This holds for zero digests too. -/
theorem normalized_digests {d : Nat} {p : Row F} {xs : List A}
    (tree : Tree (frontend valid observe) H C V n k d p xs)
    (done : Complete (zkm_recursion_circuit.machine.boundary p))
    (calls : ∀ x, valid x → Normalized H (observe x) (witness x) (commitment x)) :
    ∃ us x vs, xs = us ++ x :: vs ∧ (observe x).cpu = true ∧ (observe x).core 41 = 0 ∧
      (∀ v ∈ vs, (observe v).cpu = false ∧ (observe v).core 40 = 0 ∧ (observe v).core 41 = 0) ∧
      committed observe x = (summary p).committed ∧ deferred observe x = (summary p).deferred := by
  obtain ⟨ok, path⟩ := walk_path (E := fun x => entry (observe x))
    (X := fun x => exit (observe x)) (tree_walk _ H C V n k (refines valid observe) d p xs tree)
  have run : (summary p).execution = 1 := done.2.2.2.1
  rcases tree_execution tree with ⟨zero, _⟩ | ⟨_, us, x, vs, rfl, cpu, ⟨com, dfr⟩, later⟩
  · exact absurd (zero.symm.trans run) zero_ne_one
  have chain := (List.isChain_append.mp (path_chain path)).2.1
  obtain ⟨y, last, stop⟩ := path_last path
  have idle : ∀ v ∈ vs, (observe v).core 40 = (observe v).core 41 := fun v hv =>
    ((assertions_iff _ _).mp (calls v (ok v (by simp [hv]))).asserted).idle (later v hv).1 |>.2.1
  obtain ⟨here, after⟩ := idle_tail (observe := observe) x vs
    (chain.imp fun _ _ h => congrArg Point.pc h) idle (fun z hz => by
      have e : (us ++ x :: vs).getLast? = some z := by
        rw [List.getLast?_append, hz]
        rfl
      obtain rfl := Option.some.inj (last.symm.trans e)
      exact (congrArg Point.pc stop).trans done.1)
  exact ⟨us, x, vs, rfl, cpu, here, fun v hv => ⟨(later v hv).1, after v hv⟩, com, dfr⟩

end Composition.Ziren.Normalize
