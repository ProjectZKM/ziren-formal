module

public import Composition.Ziren.Normalize.Accepted

/-!
# Chained shards under the Normalize assertions

`chained_tree` and `chained_root` with the assertions of the Normalize program in
place of their premise on the first shard.
-/

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine

variable {A S W U : Type}

/-- The words the program key digest is the hash of: the commitment to the
preprocessed tables, then the entry PC. -/
def keyWords (commitment : Digest F) (pc : F) : List F := List.ofFn commitment ++ [pc]

/-- One accepted Normalize call: its assertions hold, and the key digest it commits
is the hash of the key it reads the entry PC from. -/
structure Normalized (H : HashWords F) (x : Input) (w : Witness) (commitment : Digest F) :
    Prop where
  asserted : assertions x w
  key : x.key = H (keyWords commitment w.entry)

/-- The premise of `chained_tree` on the first shard, for any function that recovers
the entry PC of the shard from its key digest. -/
theorem first_shard {x : Input} {w : Witness} (h : assertions x w) {entryOf : Digest F → F}
    (recovers : entryOf x.key = w.entry) : FirstShard entryOf x := by
  intro one
  rw [recovers]
  exact ((assertions_iff x w).mp h).opening one

/-- Two fragments with a CPU chip that agree on the PC between them also agree on the
PC after it. The row does not carry that second PC. -/
theorem lookahead {x y : Input} {v w : Witness} (hx : Accepted x v) (hy : Accepted y w)
    (cx : x.cpu = true) (cy : y.cpu = true) (pc : x.core 41 = y.core 40) :
    x.core 176 = y.core 175 := by
  rw [(hx.active cx).2.2, (hy.active cy).2.1, pc]

variable {valid : A → Prop} {observe : A → Input} {witness : A → Witness}
  {commitment : A → Digest F}
  {H : HashWords F} {C : CompressPair F} {V : VerifyChild F W} {n : Fin 249} {k : Digest F}

/-- Dropping elements whose two ends agree keeps a chain joined. -/
theorem chain_filter {B : Type} {s e : A → B} (keep : A → Bool) : ∀ {xs : List A},
    xs.IsChain (fun x y => e x = s y) → (∀ x ∈ xs, keep x = false → s x = e x) →
    (xs.filter keep).IsChain (fun x y => e x = s y) ∧
      ∀ x ∈ xs.head?, ∀ y ∈ (xs.filter keep).head?, s x = s y
  | [], _, _ => by simp
  | x :: rest, chain, pass => by
    have tail : rest.IsChain (fun x y => e x = s y) := by
      cases rest with
      | nil => simp
      | cons => exact (List.isChain_cons_cons.mp chain).2
    obtain ⟨ih, link⟩ := chain_filter keep tail (fun z hz => pass z (List.mem_cons_of_mem _ hz))
    have reach : ∀ y ∈ (rest.filter keep).head?, e x = s y := by
      intro y hy
      cases rest with
      | nil => simp at hy
      | cons z r =>
        exact (List.isChain_cons_cons.mp chain).1.trans (link z (by simp) y hy)
    cases hx : keep x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hx])]
      refine ⟨ih, fun a ha y hy => ?_⟩
      obtain rfl : x = a := by simpa using ha
      rw [pass x (by simp) hx]
      exact reach y hy
    | true =>
      rw [List.filter_cons_of_pos (by simp [hx])]
      refine ⟨?_, fun a ha y hy => ?_⟩
      · cases hr : rest.filter keep with
        | nil => simp
        | cons y r =>
          rw [hr] at ih reach
          exact List.isChain_cons_cons.mpr ⟨reach y (by simp), ih⟩
      · obtain rfl : x = a := by simpa using ha
        obtain rfl : x = y := by simpa using hy
        rfl

/-- The fragments with a CPU chip, in order, join both PCs. -/
theorem cpu_chain {xs : List A}
    (chain : xs.IsChain (fun x y => exit (observe x) = entry (observe y)))
    (accepted : ∀ x ∈ xs, Accepted (observe x) (witness x)) :
    (xs.filter fun x => (observe x).cpu).IsChain (fun x y =>
      (observe x).core 41 = (observe y).core 40 ∧
      (observe x).core 176 = (observe y).core 175) := by
  have pcs : xs.IsChain (fun x y => (observe x).core 41 = (observe y).core 40) :=
    chain.imp fun _ _ h => congrArg Point.pc h
  have joined := (chain_filter (s := fun x => (observe x).core 40)
    (e := fun x => (observe x).core 41) (fun x => (observe x).cpu) pcs
    (fun x hx idle => ((accepted x hx).idle idle).2.1)).1
  have all : ∀ x ∈ xs.filter (fun x => (observe x).cpu),
      Accepted (observe x) (witness x) ∧ (observe x).cpu = true := by
    intro x hx
    obtain ⟨mem, cpu⟩ := List.mem_filter.mp hx
    exact ⟨accepted x mem, cpu⟩
  generalize xs.filter (fun x => (observe x).cpu) = ys at joined all
  induction ys with
  | nil => simp
  | cons x r ih =>
    cases r with
    | nil => simp
    | cons y r =>
      obtain ⟨pc, rest⟩ := List.isChain_cons_cons.mp joined
      have hx := all x (by simp)
      have hy := all y (by simp)
      exact List.isChain_cons_cons.mpr ⟨⟨pc, lookahead hx.1 hy.1 hx.2 hy.2 pc⟩,
        ih rest (fun z hz => all z (List.mem_cons_of_mem _ hz))⟩

private theorem fold_exit {flag : F} {ps : List (Row F)} {ys : List A} {acc out : Summary F}
    (parts : Blocks (fun p _ => (summary p).exitCode = 0) ps ys)
    (ok : foldRest (fun a q => Adjacent k (H (reduceWords q)) (stored q) a (summary q))
      (fun a q => joinSegments k flag a (summary q)) out acc ps)
    (start : acc.exitCode = 0) : out.exitCode = 0 := by
  induction parts generalizing acc with
  | nil =>
    simp only [foldRest] at ok
    rw [← ok, start]
  | cons child _ ih => exact ih ok.2 child

/-- The row of a certified tree carries exit code zero when every fragment does. -/
theorem tree_exit {d : Nat} {p : Row F} {xs : List A}
    (zero : ∀ x, valid x → (observe x).core 42 = 0)
    (tree : Tree (frontend valid observe) H C V n k d p xs) : (summary p).exitCode = 0 := by
  refine tree_summary (fun s _ => s.exitCode = 0) ?_ ?_ tree
  · intro x p ok norm
    rw [(execution norm).2.2.2.2]
    exact zero x ok
  · intro flag out ps xs parts ok
    cases parts with
    | nil => exact (show False from ok).elim
    | cons child rest => exact fold_exit rest ok.2 child

/-- `chained_tree` for fragments whose Normalize calls were accepted. The first
fragment has a CPU chip and starts at the PC that the program key is a hash of, next to
the commitment. Every fragment satisfies `Accepted`, those with a CPU chip join both
PCs, and the row has exit code zero. -/
theorem normalized_tree (M : Machine S) (start stop : A → S) (Glue : A → A → Prop)
    {d : Nat} {p : Row F} {xs : List A}
    (tree : Tree (frontend valid observe) H C V n k d p xs)
    (done : Complete (zkm_recursion_circuit.machine.boundary p))
    (runs : ∀ x, valid x → M.run (start x) (stop x))
    (calls : ∀ x, valid x → Normalized H (observe x) (witness x) (commitment x))
    (glued : xs.IsChain Glue)
    (seam : ∀ x y, exit (observe x) = entry (observe y) → Glue x y → stop x = start y) :
    (∃ x y, xs.head? = some x ∧ xs.getLast? = some y ∧ M.run (start x) (stop y) ∧
      (observe x).cpu = true ∧ (observe x).core 40 = (witness x).entry ∧
      (summary p).programKey = H (keyWords (commitment x) (witness x).entry) ∧
      (observe y).core 41 = 0) ∧
    (∀ i, (summary p).prevInit i = 0 ∧ (summary p).prevFinalize i = 0) ∧
    xs.IsChain (fun x y => exit (observe x) = entry (observe y)) ∧
    Pinned observe (summary p) xs ∧
    (∀ i, (xs.map fun x => globalSum observe x i).sum = 0) ∧
    (∀ x ∈ xs, Accepted (observe x) (witness x)) ∧
    (xs.filter fun x => (observe x).cpu).IsChain (fun x y =>
      (observe x).core 41 = (observe y).core 40 ∧
      (observe x).core 176 = (observe y).core 175) ∧
    (summary p).exitCode = 0 := by
  have accepted : ∀ x, valid x → Accepted (observe x) (witness x) :=
    fun x ok => (assertions_iff _ _).mp (calls x ok).asserted
  obtain ⟨x, y, head, last, mem, ok, run, startAt, shard, halt, chain⟩ :=
    chained_parts M start stop Glue tree done runs glued seam
  have first := accepted x (ok x mem)
  obtain ⟨pc, zero⟩ := first.opening shard
  have cpu : (observe x).cpu = true := by
    by_contra h
    exact (first.idle (by simpa using h)).1 shard
  have key : (observe x).key = (summary p).programKey := congrArg Point.programKey startAt
  have members : ∀ x ∈ xs, Accepted (observe x) (witness x) := fun z hz => accepted z (ok z hz)
  refine ⟨⟨x, y, head, last, run, cpu, pc, by rw [← key]; exact (calls x (ok x mem)).key, halt⟩,
    fun i => ⟨?_, ?_⟩, chain, tree_pinned tree, fun i => ?_, members,
    cpu_chain chain members, tree_exit (fun x ok => (accepted x ok).succeeds) tree⟩
  · rw [← (zero i).1]
    exact (congrFun (congrArg Point.init startAt) i).symm
  · rw [← (zero i).2]
    exact (congrFun (congrArg Point.finalize startAt) i).symm
  · rw [← tree_summed tree i]
    exact done.2.2.2.2.2.2.2.2 i

/-- `finalize_distinct` with its conditions on shards that hold the finalize chip only.
A shard without the chip finalizes no address, and Normalize makes its last vector the
previous one. -/
theorem normalized_finalize (pack : (Fin 32 → F) → ℕ) (addrs : A → List ℕ) {xs : List A}
    (link : xs.IsChain (fun x y => exit (observe x) = entry (observe y)))
    (accepted : ∀ x ∈ xs, Accepted (observe x) (witness x))
    (absent : ∀ x ∈ xs, (witness x).finalize = false → addrs x = [])
    (sorted : ∀ x ∈ xs, (witness x).finalize = true → (addrs x).Pairwise (· < ·))
    (bounds : ∀ x ∈ xs, (witness x).finalize = true → ∀ a ∈ addrs x,
      pack (entry (observe x)).finalize < a ∧ a ≤ pack (exit (observe x)).finalize)
    (order : ∀ x ∈ xs, (witness x).finalize = true →
      pack (entry (observe x)).finalize ≤ pack (exit (observe x)).finalize) :
    (xs.flatMap addrs).Nodup := by
  refine finalize_distinct (observe := observe) pack addrs link (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) <;> cases h : (witness x).finalize
  · simp [absent x hx h]
  · exact sorted x hx h
  · simp [absent x hx h]
  · exact bounds x hx h
  · have same : (entry (observe x)).finalize = (exit (observe x)).finalize :=
      funext ((accepted x hx).keepsFinalize h)
    rw [same]
  · exact order x hx h

variable (valid observe)

/-- `normalized_tree` at the linked Shrink root of `normalized_root`. -/
theorem normalized_chain_root (M : Machine S) (start stop : A → S) (Glue : A → A → Prop)
    (H : HashWords F) (C : CompressPair F)
    (V : VerifyChild F W) (n : Fin 249) (k : Digest F) (auth : Admission F)
    (S' : VerifyChild F U) (sn : Fin 249) (sa : Admission F)
    (kind : ShrinkKind) (cs : List (Child F W)) (flag : F) (r compressed : Row F)
    (c : Child F U) (out : Row F) (count : auth.paths.length = cs.length)
    (single : sa.paths.length = 1)
    (hc : compressProgram H C V n true k auth cs flag r compressed)
    (hs : shrinkProgram H C S' sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : H (reduceWords compressed) = H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row)
    (d : Nat) (xs : List A)
    (forest : Blocks (Tree (frontend valid observe) H C V n k d) (cs.map Child.row) xs)
    (runs : ∀ x, valid x → M.run (start x) (stop x))
    (calls : ∀ x, valid x → Normalized H (observe x) (witness x) (commitment x))
    (glued : xs.IsChain Glue)
    (seam : ∀ x y, exit (observe x) = entry (observe y) → Glue x y → stop x = start y) :
    Statement (frontend valid observe) H kind flag compressed out xs ∧
    (∃ x y, xs.head? = some x ∧ xs.getLast? = some y ∧ M.run (start x) (stop y) ∧
      (observe x).cpu = true ∧ (observe x).core 40 = (witness x).entry ∧
      (summary compressed).programKey = H (keyWords (commitment x) (witness x).entry) ∧
      (observe y).core 41 = 0) ∧
    Pinned observe (summary compressed) xs ∧
    (∀ i, (xs.map fun x => globalSum observe x i).sum = 0) ∧
    (∀ x ∈ xs, Accepted (observe x) (witness x)) ∧
    (summary compressed).exitCode = 0 := by
  obtain ⟨result, _, _⟩ := normalized_root valid observe H C V n k auth S' sn sa kind cs flag r
    compressed c out count single hc hs link binding d xs forest
  have tree : Tree (frontend valid observe) H C V n k (d+1) compressed xs := by
    rw [Tree]
    exact Or.inr ⟨auth, cs, flag, r, count, hc, forest⟩
  obtain ⟨ends, _, _, pinned, sums, accepted, _, code⟩ :=
    normalized_tree M start stop Glue tree result.complete runs calls glued seam
  exact ⟨result, ends, pinned, sums, accepted, code⟩

end Composition.Ziren.Normalize
