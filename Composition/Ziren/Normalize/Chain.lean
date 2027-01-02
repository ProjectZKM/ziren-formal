module

public import Composition.Ziren.Normalize.Root

/-!
# Shard chaining

The walk of a certified tree of Normalize leaves, read as one execution. A `Path`
lists the fragments in order with the exit point of each equal to the entry point
of the next. Over an abstract machine whose runs compose, consecutive fragments form
one run when their states meet at each seam. The public values fix the program
counter and the memory address bits at a seam. The rest of the state is joined by a
parameter `Glue`, which the memory argument is to supply.

The remaining results follow the committed value digest and the global sum through
the Compose fold, and order the finalized addresses of all shards. The assertions of
the Normalize program on its own shard are not part of the projection. The first
shard conditions they give are the premise `FirstShard`.
-/

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine

variable {A S W U : Type}

section Path
variable (E X : A → Point)

/-- The fragments in order, each starting where its predecessor stops. -/
def Path : Point → List A → Point → Prop
  | _, [], _ => False
  | a, [x], b => E x = a ∧ X x = b
  | a, x :: y :: r, b => E x = a ∧ Path (X x) (y :: r) b

variable {E X}

theorem path_start {a b : Point} {x : A} {r : List A} (h : Path E X a (x :: r) b) : E x = a := by
  cases r with
  | nil => exact h.1
  | cons => exact h.1

theorem path_append : ∀ {a b c : Point} {xs ys : List A},
    Path E X a xs b → Path E X b ys c → Path E X a (xs ++ ys) c
  | _, _, _, [], _, h, _ => h.elim
  | _, _, _, [_], [], _, h => h.elim
  | _, _, _, [_], _ :: _, h, k => by
    obtain ⟨e, rfl⟩ := h
    exact ⟨e, k⟩
  | _, _, _, _ :: _ :: _, _, h, k => ⟨h.1, path_append h.2 k⟩

/-- The walk of a frontend whose step fixes both endpoints is a path. -/
theorem walk_path {P : A → Prop} {a b : Point} {xs : List A}
    (h : Walk (fun x p q => P x ∧ p = E x ∧ q = X x) a xs b) :
    (∀ x ∈ xs, P x) ∧ Path E X a xs b := by
  induction h with
  | one h =>
    obtain ⟨p, rfl, rfl⟩ := h
    exact ⟨by simpa using p, ⟨rfl, rfl⟩⟩
  | join _ _ ih₁ ih₂ =>
    exact ⟨fun x hx => (List.mem_append.mp hx).elim (ih₁.1 x) (ih₂.1 x), path_append ih₁.2 ih₂.2⟩

theorem path_chain : ∀ {a b : Point} {xs : List A},
    Path E X a xs b → xs.IsChain (fun x y => X x = E y)
  | _, _, [], _ => by simp
  | _, _, [_], _ => by simp
  | _, _, _ :: _ :: _, h => List.isChain_cons_cons.mpr ⟨(path_start h.2).symm, path_chain h.2⟩

theorem path_last : ∀ {a b : Point} {xs : List A},
    Path E X a xs b → ∃ y, xs.getLast? = some y ∧ X y = b
  | _, _, [], h => h.elim
  | _, _, [y], h => ⟨y, rfl, h.2⟩
  | _, _, _ :: _ :: _, h => by
    obtain ⟨y, last, exit⟩ := path_last h.2
    exact ⟨y, by simpa using last, exit⟩

end Path

/-- An execution relation whose runs compose. -/
structure Machine (S : Type) where
  run : S → S → Prop
  trans : ∀ {a b c}, run a b → run b c → run a c

theorem chain_both {R G T : A → A → Prop} (f : ∀ a b, R a b → G a b → T a b) :
    ∀ {xs : List A}, xs.IsChain R → xs.IsChain G → xs.IsChain T
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | _ :: _ :: _, r, g => by
    obtain ⟨r₁, r₂⟩ := List.isChain_cons_cons.mp r
    obtain ⟨g₁, g₂⟩ := List.isChain_cons_cons.mp g
    exact List.isChain_cons_cons.mpr ⟨f _ _ r₁ g₁, chain_both f r₂ g₂⟩

/-- Fragments whose states meet at every seam form one run. -/
theorem chain_run (M : Machine S) (start stop : A → S) : ∀ (x : A) (rest : List A),
    (∀ z ∈ x :: rest, M.run (start z) (stop z)) →
    (x :: rest).IsChain (fun a b => stop a = start b) →
    ∃ y, (x :: rest).getLast? = some y ∧ M.run (start x) (stop y)
  | x, [], runs, _ => ⟨x, rfl, runs x (by simp)⟩
  | x, y :: r, runs, chain => by
    obtain ⟨seam, tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨z, last, run⟩ :=
      chain_run M start stop y r (fun w hw => runs w (List.mem_cons_of_mem _ hw)) tail
    refine ⟨z, by simpa using last, M.trans (runs x (by simp)) ?_⟩
    rw [seam]
    exact run

/-- Shard addresses strictly above the previous bound and at most the last bound,
with each last bound equal to the next previous bound, increase across all shards. -/
theorem across {lo hi : A → ℕ} {addrs : A → List ℕ} : ∀ {xs : List A},
    xs.IsChain (fun x y => hi x = lo y) →
    (∀ x ∈ xs, (addrs x).Pairwise (· < ·)) →
    (∀ x ∈ xs, ∀ a ∈ addrs x, lo x < a ∧ a ≤ hi x) →
    (∀ x ∈ xs, lo x ≤ hi x) →
    (xs.flatMap addrs).Pairwise (· < ·)
  | [], _, _, _, _ => by simp
  | x :: rest, chain, sorted, bounds, order => by
    have reach : ∀ y ∈ rest, hi x ≤ lo y := by
      clear sorted bounds
      induction rest generalizing x with
      | nil => simp
      | cons y r ih =>
        obtain ⟨link, tail⟩ := List.isChain_cons_cons.mp chain
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact link.le
        · have := ih y tail (fun w hw => order w (List.mem_cons_of_mem _ hw)) z hz
          have := order y (by simp)
          omega
    have tail : rest.IsChain (fun x y => hi x = lo y) := by
      cases rest with
      | nil => simp
      | cons => exact (List.isChain_cons_cons.mp chain).2
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨sorted x (by simp),
      across tail (fun w hw => sorted w (List.mem_cons_of_mem _ hw))
        (fun w hw => bounds w (List.mem_cons_of_mem _ hw))
        (fun w hw => order w (List.mem_cons_of_mem _ hw)), ?_⟩
    intro a ha b hb
    obtain ⟨y, hy, hb⟩ := List.mem_flatMap.mp hb
    have := (bounds x (by simp) a ha).2
    have := reach y hy
    have := (bounds y (List.mem_cons_of_mem _ hy) b hb).1
    omega

variable {valid : A → Prop} {observe : A → Input}
  {H : HashWords F} {C : CompressPair F} {V : VerifyChild F W} {n : Fin 249} {k : Digest F}

/-- A property of the summary of every certified row, from its leaves and from
one Compose fold. -/
theorem tree_summary (I : Summary F → List A → Prop)
    (leaf : ∀ x p, valid x → Projects (observe x) p → I (summary p) [x])
    (node : ∀ flag out ps xs, Blocks (fun p ys => I (summary p) ys) ps xs →
      Compose summary H k flag out ps → I out xs) :
    ∀ {d : Nat} {p : Row F} {xs : List A},
      Tree (frontend valid observe) H C V n k d p xs → I (summary p) xs
  | 0, _, _, ⟨x, rfl, core, norm⟩ => leaf x _ core norm
  | d + 1, p, xs, tree => by
    rw [Tree] at tree
    rcases tree with ⟨x, rfl, core, norm⟩ | ⟨auth, cs, flag, r, size, ok, parts⟩
    · exact leaf x _ core norm
    obtain ⟨_, fold, _, rfl⟩ :=
      (Proofs.Ziren.ZkmRecursionCircuit.compress_program_iff H C V n true k auth cs flag r p size).mp ok
    unfold reduceRow
    rw [digest_view]
    exact node _ _ _ _ (parts.map fun _ _ sub => tree_summary I leaf node sub) fold

/-- The committed value digest of a fragment, Core slots 0 to 31. -/
def committed (observe : A → Input) (x : A) : Fin 32 → F := (projected (observe x)).committed

/-- The global sum of a fragment. -/
def globalSum (observe : A → Input) (x : A) : Fin 5 → F := (projected (observe x)).globalSum

theorem stable_trans {m : Nat} {x y z : Fin m → F} (h : Stable x y) (g : Stable y z) :
    Stable x z := by
  intro nz
  obtain rfl := h nz
  exact g nz

/-- The digest of every fragment is stable into the summary, which carries the
digest of the last fragment. -/
def Pinned (observe : A → Input) (s : Summary F) (xs : List A) : Prop :=
  (∀ x ∈ xs, Stable (committed observe x) s.committed) ∧
    ∃ y, xs.getLast? = some y ∧ committed observe y = s.committed

/-- The global sum of the summary is the sum over its fragments. -/
def Summed (observe : A → Input) (s : Summary F) (xs : List A) : Prop :=
  ∀ i, s.globalSum i = (xs.map fun x => globalSum observe x i).sum

variable {flag : F}

private theorem fold_pinned {ps : List (Row F)} {xs ys : List A} {acc out : Summary F}
    (parts : Blocks (fun p ys => Pinned observe (summary p) ys) ps ys)
    (ok : foldRest (fun a q => Adjacent k (H (reduceWords q)) (stored q) a (summary q))
      (fun a q => joinSegments k flag a (summary q)) out acc ps)
    (start : Pinned observe acc xs) : Pinned observe out (xs ++ ys) := by
  induction parts generalizing acc xs with
  | nil =>
    simp only [foldRest] at ok
    simpa [← ok] using start
  | @cons p ps zs ws child _ ih =>
    obtain ⟨check, rest⟩ := ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stable, _, _⟩ := check
    have step : Pinned observe (joinSegments k flag acc (summary p)) (xs ++ zs) := by
      obtain ⟨before, _⟩ := start
      obtain ⟨inside, y, last, eq⟩ := child
      refine ⟨fun x hx => ?_, y, ?_, eq⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact stable_trans (before x hx) stable
        · exact inside x hx
      · simp [List.getLast?_append, last]
    simpa only [List.append_assoc] using ih rest step

private theorem fold_summed {ps : List (Row F)} {xs ys : List A} {acc out : Summary F}
    (parts : Blocks (fun p ys => Summed observe (summary p) ys) ps ys)
    (ok : foldRest (fun a q => Adjacent k (H (reduceWords q)) (stored q) a (summary q))
      (fun a q => joinSegments k flag a (summary q)) out acc ps)
    (start : Summed observe acc xs) : Summed observe out (xs ++ ys) := by
  induction parts generalizing acc xs with
  | nil =>
    simp only [foldRest] at ok
    simpa [← ok] using start
  | @cons p ps zs ws child _ ih =>
    have step : Summed observe (joinSegments k flag acc (summary p)) (xs ++ zs) := by
      intro i
      simp [joinSegments, start i, child i]
    simpa only [List.append_assoc] using ih ok.2 step

theorem tree_pinned {d : Nat} {p : Row F} {xs : List A}
    (tree : Tree (frontend valid observe) H C V n k d p xs) :
    Pinned observe (summary p) xs := by
  refine tree_summary (Pinned observe) ?_ ?_ tree
  · intro x p _ norm
    rw [show summary p = projected (observe x) from norm]
    exact ⟨fun y hy => by simp at hy; subst hy; exact fun _ => rfl, x, rfl, rfl⟩
  · intro flag out ps xs parts ok
    cases parts with
    | nil => exact (show False from ok).elim
    | cons child rest => exact fold_pinned rest ok.2 child

theorem tree_summed {d : Nat} {p : Row F} {xs : List A}
    (tree : Tree (frontend valid observe) H C V n k d p xs) :
    Summed observe (summary p) xs := by
  refine tree_summary (Summed observe) ?_ ?_ tree
  · intro x p _ norm i
    rw [show summary p = projected (observe x) from norm]
    simp [globalSum]
  · intro flag out ps xs parts ok
    cases parts with
    | nil => exact (show False from ok).elim
    | cons child rest => exact fold_summed rest ok.2 child

/-- The conditions the Normalize program asserts for a shard numbered one
(core_jagged.rs lines 347-368): the start PC is the entry of the program whose key
digest the shard carries, and both previous address vectors are zero. -/
def FirstShard (entryOf : Digest F → F) (x : Input) : Prop :=
  x.core 43 = 1 → x.core 40 = entryOf x.key ∧
    ∀ i : Fin 32, x.core ⟨45 + i.val, by omega⟩ = 0 ∧ x.core ⟨109 + i.val, by omega⟩ = 0

/-- The parts of a complete certified tree of Normalize leaves that need no assertion
of the Normalize program. The fragments are valid and joined, they form one run, the
first has shard number one and the entry point of the row, and the last stops at PC
zero. -/
theorem chained_parts (M : Machine S) (start stop : A → S) (Glue : A → A → Prop)
    {d : Nat} {p : Row F} {xs : List A}
    (tree : Tree (frontend valid observe) H C V n k d p xs)
    (done : Complete (zkm_recursion_circuit.machine.boundary p))
    (runs : ∀ x, valid x → M.run (start x) (stop x))
    (glued : xs.IsChain Glue)
    (seam : ∀ x y, exit (observe x) = entry (observe y) → Glue x y → stop x = start y) :
    ∃ x y, xs.head? = some x ∧ xs.getLast? = some y ∧ x ∈ xs ∧ (∀ z ∈ xs, valid z) ∧
      M.run (start x) (stop y) ∧ entry (observe x) = first (summary p) ∧
      (observe x).core 43 = 1 ∧ (observe y).core 41 = 0 ∧
      xs.IsChain (fun x y => exit (observe x) = entry (observe y)) := by
  have walk := tree_walk _ H C V n k (refines valid observe) d p xs tree
  obtain ⟨ok, path⟩ := walk_path (E := fun x => entry (observe x))
    (X := fun x => exit (observe x)) walk
  cases xs with
  | nil => exact path.elim
  | cons x rest =>
  have chain := path_chain path
  obtain ⟨y, last, stopAt⟩ := path_last path
  have startAt : entry (observe x) = first (summary p) :=
    path_start (E := fun x => entry (observe x)) (X := fun x => exit (observe x)) path
  obtain ⟨z, lastZ, run⟩ := chain_run M start stop x rest
    (fun w hw => runs w (ok w hw))
    (chain_both (fun a b e g => seam a b e g) chain glued)
  obtain rfl : y = z := Option.some.inj (last.symm.trans lastZ)
  exact ⟨x, y, rfl, last, by simp, ok, run, startAt,
    (congrArg Point.shard startAt).trans done.2.1, (congrArg Point.pc stopAt).trans done.1, chain⟩

/-- A complete certified tree of Normalize leaves is one run from the program entry
to PC zero. The committed digest of every fragment that is nonzero equals the final
digest, which is the digest of the last fragment. The global sums of the fragments
add to zero. Consecutive fragments join their Core endpoints, and the first has zero
previous address vectors. -/
theorem chained_tree (M : Machine S) (start stop : A → S) (Glue : A → A → Prop)
    (entryOf : Digest F → F) {d : Nat} {p : Row F} {xs : List A}
    (tree : Tree (frontend valid observe) H C V n k d p xs)
    (done : Complete (zkm_recursion_circuit.machine.boundary p))
    (runs : ∀ x, valid x → M.run (start x) (stop x))
    (firstShard : ∀ x, valid x → FirstShard entryOf (observe x))
    (glued : xs.IsChain Glue)
    (seam : ∀ x y, exit (observe x) = entry (observe y) → Glue x y → stop x = start y) :
    (∃ x y, xs.head? = some x ∧ xs.getLast? = some y ∧ M.run (start x) (stop y) ∧
      (observe x).core 40 = entryOf (summary p).programKey ∧ (observe y).core 41 = 0) ∧
    (summary p).startPC = entryOf (summary p).programKey ∧
    (∀ i, (summary p).prevInit i = 0 ∧ (summary p).prevFinalize i = 0) ∧
    xs.IsChain (fun x y => exit (observe x) = entry (observe y)) ∧
    Pinned observe (summary p) xs ∧
    (∀ i, (xs.map fun x => globalSum observe x i).sum = 0) := by
  obtain ⟨x, y, head, last, mem, ok, run, startAt, shard, halt, chain⟩ :=
    chained_parts M start stop Glue tree done runs glued seam
  obtain ⟨pc, zero⟩ := firstShard x (ok x mem) shard
  have key : (observe x).key = (summary p).programKey := congrArg Point.programKey startAt
  have pcEq : (observe x).core 40 = (summary p).startPC := congrArg Point.pc startAt
  refine ⟨⟨x, y, head, last, run, by rw [← key]; exact pc, halt⟩,
    by rw [← pcEq, ← key]; exact pc, fun i => ⟨?_, ?_⟩, chain, tree_pinned tree, fun i => ?_⟩
  · rw [← (zero i).1]
    exact (congrFun (congrArg Point.init startAt) i).symm
  · rw [← (zero i).2]
    exact (congrFun (congrArg Point.finalize startAt) i).symm
  · rw [← tree_summed tree i]
    exact done.2.2.2.2.2.2.2.2 i

/-- The finalized addresses of all shards are distinct. Each shard lists its
addresses in increasing order, strictly above the packed previous finalize vector
and at most the packed last one, and the Core endpoints of consecutive shards agree. -/
theorem finalize_distinct (pack : (Fin 32 → F) → ℕ) (addrs : A → List ℕ) {xs : List A}
    (link : xs.IsChain (fun x y => exit (observe x) = entry (observe y)))
    (sorted : ∀ x ∈ xs, (addrs x).Pairwise (· < ·))
    (bounds : ∀ x ∈ xs, ∀ a ∈ addrs x,
      pack (entry (observe x)).finalize < a ∧ a ≤ pack (exit (observe x)).finalize)
    (order : ∀ x ∈ xs, pack (entry (observe x)).finalize ≤ pack (exit (observe x)).finalize) :
    (xs.flatMap addrs).Nodup := by
  have chain : xs.IsChain (fun x y => pack (exit (observe x)).finalize =
      pack (entry (observe y)).finalize) :=
    chain_both (G := fun _ _ => True) (fun _ _ e _ => by rw [e]) link
      (by induction xs with
          | nil => simp
          | cons x r ih => cases r <;> simp_all [List.isChain_cons_cons])
  exact (across chain sorted bounds order).imp (fun h => Nat.ne_of_lt h)

variable (valid observe)

/-- `chained_tree` at the linked Shrink root of `normalized_root`. -/
theorem chained_root (M : Machine S) (start stop : A → S) (Glue : A → A → Prop)
    (entryOf : Digest F → F) (H : HashWords F) (C : CompressPair F)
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
    (firstShard : ∀ x, valid x → FirstShard entryOf (observe x))
    (glued : xs.IsChain Glue)
    (seam : ∀ x y, exit (observe x) = entry (observe y) → Glue x y → stop x = start y) :
    Statement (frontend valid observe) H kind flag compressed out xs ∧
    (∃ x y, xs.head? = some x ∧ xs.getLast? = some y ∧ M.run (start x) (stop y) ∧
      (observe x).core 40 = entryOf (summary compressed).programKey ∧
      (observe y).core 41 = 0) ∧
    Pinned observe (summary compressed) xs ∧
    (∀ i, (xs.map fun x => globalSum observe x i).sum = 0) := by
  obtain ⟨result, _, _⟩ := normalized_root valid observe H C V n k auth S' sn sa kind cs flag r
    compressed c out count single hc hs link binding d xs forest
  have tree : Tree (frontend valid observe) H C V n k (d+1) compressed xs := by
    rw [Tree]
    exact Or.inr ⟨auth, cs, flag, r, count, hc, forest⟩
  obtain ⟨ends, _, _, _, pinned, sums⟩ :=
    chained_tree M start stop Glue entryOf tree result.complete runs firstShard glued seam
  exact ⟨result, ends, pinned, sums⟩

end Composition.Ziren.Normalize
