module

public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Sumcheck
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Duplex
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Logup
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Table
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Leaves
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Skip
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Zerocheck
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Heights
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Reduction
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Area
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Binding
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Prefix
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Branch
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Inner
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Stack
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Whir
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Query

open Spec.Ziren zkm_recursion_circuit.machine
namespace Formal

variable {E : Type} [Field E]

/-- Ordinary partial sumcheck with the sampled challenges as parameters. -/
public theorem sumcheck_iff (rev : Bool) (claim y : E) (point : List E) (rs : List (Round E)) :
    verifySumcheck rev claim y point rs ↔ PartialSumcheck rev claim y point rs :=
  Proofs.Ziren.ZkmRecursionCircuit.sumcheck_iff rev claim y point rs

/-- The coefficient stride computes the sum on the entire order-16 subgroup. -/
public theorem skip_domain (ω : E) (primitive : IsPrimitiveRoot ω 16) (cs : List E) :
    (∑ i ∈ Finset.range 16, powers (ω^i) 0 cs) = stride 0 cs * 16 :=
  Proofs.Ziren.ZkmRecursionCircuit.skip_domain ω primitive 0 cs

/-- The skipped zerocheck message and all remaining round checks. -/
public theorem skip_iff (ω : E) (primitive : IsPrimitiveRoot ω 16)
    (claim y : E) (point : List E) (s : Round E) (rs : List (Round E)) :
    verifySkip claim y point s rs ↔ SkipSumcheck ω claim y point s rs :=
  Proofs.Ziren.ZkmRecursionCircuit.skip_iff ω primitive claim y point s rs

open zkm_recursion_circuit.challenger Proofs.Ziren.ZkmRecursionCircuit

/-- For any shared permutation, the two implementations return the same
samples and corresponding final states after every request sequence. -/
public theorem duplex_agrees (π : Permute E) (reqs : List (Request E)) :
    runDuplex (circuitStep π) initial reqs =
      (stack (runDuplex (hostStep π) initial reqs).1, (runDuplex (hostStep π) initial reqs).2) :=
  duplex_eq π initial reqs (by simp [initial])

/-- In particular, each sample request produces exactly one element. -/
public theorem samples_total (π : Permute E) (reqs : List (Request E)) :
    (runDuplex (circuitStep π) initial reqs).2.length =
      (reqs.filter fun req => match req with | .sample => true | _ => false).length := by
  rw [duplex_agrees]
  exact output_count π initial reqs

open Spec.Ziren.Logup zkm_recursion_circuit.logup

/-- Characterize every layer from the incoming evaluation to the leaf state. -/
public theorem logup_layers (k : Nat) (s : State E) (rs : List (Layer E)) (out : State E) :
    verifyLayers k s rs out ↔ Reduction k s rs out :=
  layers_iff k s rs out

/-- Each layer inserts one coordinate at the interaction boundary. -/
public theorem logup_dimension {k : Nat} {s out : State E} {rs : List (Layer E)}
    (h : verifyLayers k s rs out) : out.point.length = s.point.length + rs.length :=
  reduction_length ((logup_layers k s rs out).mp h)

/-- LSB-first evaluation against the Boolean hypercube basis. -/
public theorem mle_eq (values point : List E) :
    evaluate values point = multilinear values point :=
  evaluate_eq values point

/-- Both output tables have the prescribed size. The local ratios cancel the
public interaction digest and the global ratios sum to the returned value. -/
public theorem logup_table (k : Nat) (t : Table E) (g : E) (rs : List (Layer E)) (out : State E) :
    runTable k t g rs out ↔ Balanced k t g ∧ Reduction k t.start rs out :=
  run_table_iff k t g rs out

/-- On Boolean rows, the padding mask compares MSB-first words. -/
public theorem degree_mask (hs xs : List Bool) (hlen : hs.length = xs.length) :
    fullGeq (bits E hs) (bits E xs) = if geWord hs xs then 1 else 0 :=
  geq_bits hs xs hlen

/-- Ordinary recursive LogUp arithmetic with supplied interaction evaluations. -/
public theorem ordinary_logup (k height : Nat) (t : Table E) (g : E) (rs : List (Layer E))
    (row : List E) (es : List (Lookup E)) :
    verifyOrdinary k height t g rs row es ↔ Ordinary k height t g rs row es :=
  ordinary_iff k height t g rs row es

/-- The recursive call has no global challenge and the public folder contributes zero. -/
public theorem recursive_balance {k height : Nat} {t : Table E} {g : E} {rs : List (Layer E)}
    {row : List E} {es : List (Lookup E)} (h : verifyOrdinary k height t g rs row es) :
    t.amount false = 0 ∧ ∀ e ∈ es, e.isGlobal = false :=
  local_only h

open Spec.Ziren.Skip zkm_recursion_circuit.skip

/-- The circuit guard excludes every pole of the Lagrange formula. -/
public theorem skip_weights (ω z : E) (root : IsPrimitiveRoot ω 16)
    (off : square4 z ≠ 1) (j : Nat) :
    z ≠ ω ^ j ∧ lagrange ω z j = polynomial ω z j :=
  lagrange_eq ω z root off j

/-- The polynomial weights select their own node on the skip domain. -/
public theorem skip_cardinal (ω : E) (root : IsPrimitiveRoot ω 16) (unit : (16 : E) ≠ 0)
    (i j : Nat) (hi : i < 16) (hj : j < 16) :
    polynomial ω (ω ^ i) j = if i = j then 1 else 0 :=
  cardinal ω root unit i j hi hj

/-- The four low coordinates use the same bit order as dense evaluation. -/
public theorem skip_sharp (ws xs : List E) (len : xs.length = 4) :
    sharp ws xs = multilinear ws xs :=
  sharp_eq ws xs len

/-- Boolean low digits select the corresponding suffix on the boundary block. -/
public theorem skip_boundary (ws hs xs : List E) (lo : List Bool)
    (h : hs.length = xs.length) :
    skipGeq ws hs xs (bits E lo.reverse) = boundary ws hs xs lo :=
  boundary_eq ws hs xs lo h

open Spec.Ziren.Zero zkm_recursion_circuit.zerocheck

/-- Each degree is Boolean and the high bit excludes every lower bit. -/
public theorem zerocheck_shape (height : Nat) (c : Chip E) :
    checkChip height c ↔ Shape height c :=
  chip_iff height c

/-- Local and GKR openings are batched starting at the first power. -/
public theorem opening_batch (b : E) (xs : List E) : batch b b xs = powers b 1 xs :=
  batch_eq b xs

/-- Ordinary zerocheck, conditional on supplied AIR evaluations, challenges and any
additional layer binding. The same row point is used by the preceding LogUp step. -/
public theorem ordinary_zerocheck (ω : E) (root : IsPrimitiveRoot ω 16)
    (height : Nat) (row : List E) (cs : List (Chip E)) (p : Proof E) :
    verifyZero ω height (capacity cs) row cs p ↔
      Spec.Ziren.Zero.Ordinary ω height (capacity cs) row cs p :=
  zero_iff ω root height (capacity cs) row cs p rfl

open zkm_recursion_circuit.jagged

/-- Jagged row counts lie in the closed interval from zero to the cube size. -/
public theorem row_height (n : Nat) (x : KoalaBear.Field) (small : 2^n < KoalaBear.fieldSize) :
    cube n x ↔ x.val ≤ 2^n :=
  height_iff n x small

/-- Padding heights decrease by at most one over the entire round. -/
public theorem even_padding (n : Nat) (xs : List KoalaBear.Field)
    (small : 2^n + 1 < KoalaBear.fieldSize) :
    ((∀ x ∈ xs, cube n x) ∧ splitPadding xs) ↔
      (∀ x ∈ xs, x.val ≤ 2^n) ∧ xs.Pairwise (fun a b => b.val ≤ a.val ∧ a.val ≤ b.val + 1) :=
  padding_cube n xs small

open Spec.Ziren.Jagged

/-- Reverse insertion preserves all columns and places each round's zeros at its end. -/
public theorem padded_columns (rs : List (Columns E)) :
    place 0 rs (rs.flatMap Columns.cells) = entries rs ∧
    (padCube (entries rs)).length = 2 ^ Nat.clog 2 (entries rs).length :=
  ⟨columns_padded rs, padded_size _⟩

/-- Outer and inner jagged sumchecks have different point orders. -/
public theorem jagged_reduction (links : Checks E) (row : List E) (rs : List (Columns E))
    (p : Spec.Ziren.Jagged.Reduction E) :
    verifyReduction links row rs p ↔ Spec.Ziren.Jagged.Equations links row rs p :=
  reduction_iff links row rs p

/-- All round prefix starts, area equalities and the final MSB-first prefix. -/
public theorem jagged_areas (n : Nat) (rs : List Layout) (bs : List Base) :
    checkAreas n 0 0 rs (decodeEnd bs) ↔ Aligned n 0 rs (binary bs.reverse) := by
  simpa only [Nat.cast_zero, end_eq] using area_iff n 0 rs (decodeEnd bs)

/-- Recover integer area equality under explicit no-wrap bounds on both sides. -/
public theorem round_area_nat (n : Nat) (r : Layout)
    (lhs : (r.heights.map ZMod.val).sum < KoalaBear.fieldSize)
    (rhs : r.area n < KoalaBear.fieldSize)
    (eq : r.heights.sum = (r.area n : Base)) : (r.heights.map ZMod.val).sum = r.area n :=
  area_nat n r lhs rhs eq

/-- The inner commitment check applies at precisely the nonempty column rounds. -/
public theorem round_binding (H : HashWords E) (C : CompressPair E)
    (g : Geometry E) (raw modified : List (Digest E)) :
    bindRounds H C g raw modified ↔ Bound H C g raw modified :=
  binding_iff H C g raw modified

/-- Hashing and the area scan use the same per-round row counts and multiplicities. -/
public theorem committed_areas (H : HashWords Base) (C : CompressPair Base)
    (raw modified : List (Digest Base)) (n : Nat) (rs : List Layout) (bs : List Base) :
    (bindRounds H C (geometry rs) raw modified ∧ checkAreas n 0 0 rs (decodeEnd bs)) ↔
      Bound H C (geometry rs) raw modified ∧ Aligned n 0 rs (binary bs.reverse) := by
  rw [binding_iff, jagged_areas]

/-- Arithmetic of the prefix chip given its two accumulator chains. -/
public theorem compress_prefix (cast : Base →+* E) (bs : List Base) (p : List E) (v : E) (off : Base) :
    chipCheck cast bs p v off ↔
      bs.length = p.length ∧ 2 ≤ bs.length ∧ bs.length % 2 = 0 ∧
      (∀ x ∈ bs, x = 0 ∨ x = 1) ∧
      equality (bs.map cast) p = v ∧ binary (bs.take (bs.length / 2)).reverse = off :=
  prefix_chip cast bs p v off

/-- Factoring the common scale preserves the weighted sum of equality polynomials. -/
public theorem shrink_prefix (p : List E) (columns : List (E × List E))
    (len : ∀ c ∈ columns, c.2.length = p.length)
    (regular : ∀ y ∈ p, y + y - 1 ≠ 0) :
    aggregatePrefix p columns = (columns.map (fun (w, xs) => w * equality xs p)).sum :=
  prefix_shrink p columns len regular

/-- Each cell implements binary addition and a running comparison. -/
public theorem branch_transition (m : Memory) (b : Symbol4) :
    transitions m b = transition m b := transition_eq m b

/-- The four-state computation equals the weighted path expansion. -/
public theorem branch_evaluation (ω : E) (root : IsPrimitiveRoot ω 16) (p : Inputs E)
    (off : (p.row.headD 0)^16 ≠ 1) : branchEval ω p = evaluation ω p :=
  branch_eq ω root p off

/-- Both paths implement one multilinear prefix evaluation. -/
public theorem weighted_prefixes (cast : Base →+* E)
    (groups : List E → List (List E)) (ordered : ∀ xs, (groups xs).flatten = xs)
    (chip : Bool) {bs : List (List Base)} {n : Nat} (h : Dimensions n bs)
    (cols point : List E) (hp : point.length = 2*n)
    (reg : chip = false → ∀ y ∈ point, y + y - 1 ≠ 0) :
    weightedPrefixes cast groups chip bs cols point = prefixPolynomial cast bs cols point :=
  weighted_eq cast groups ordered chip h cols point hp reg

/-- Close both sumchecks with the concrete inner evaluation and the stacked opening. -/
public theorem jagged_inner (cast : Base →+* E)
    (groups : List E → List (List E)) (ordered : ∀ xs, (groups xs).flatten = xs)
    (chip : Bool) (ω : E) (root : IsPrimitiveRoot ω 16)
    {bs : List (List Base)} {n : Nat} (h : Dimensions n bs) (stacked : List E → E → Prop)
    (row : List E) (rs : List (Columns E)) (p : Reduction E) (hp : p.inner.point.length = 2*n)
    (reg : chip = false → ∀ y ∈ p.inner.point, y + y - 1 ≠ 0) :
    verifyInner cast groups chip ω bs stacked row rs p ↔ Inner cast chip ω bs stacked row rs p :=
  inner_iff cast groups ordered chip ω root h stacked row rs p hp reg

omit [Field E] in
/-- The extended point has the stack height and space for all stripe evaluations. -/
public theorem stack_capacity (s : Stack E) (p : List E) (len : s.samples.length = extension s p) :
    ((p ++ s.samples).take s.height).length = s.height ∧
    s.batches.flatten.length ≤ 2^((p ++ s.samples).drop s.height).length :=
  stack_size s p len

/-- Padding and claim adjustment at the batch-opening boundary. -/
public theorem stacked_opening (op : OpenBatches E) (roots : List (Digest Base)) (s : Stack E) :
    verifyStack op roots s = Stacked op roots s :=
  stack_eq op roots s

open Spec.Ziren.Whir zkm_recursion_circuit.whir

/-- The power sequence spans the flattened batch and the mixed round answers. -/
public theorem whir_batch (x : E) (d : Nat) (a : E) (xs : List E) :
    zkm_recursion_circuit.whir.batch x (x^d) a xs = a + Spec.Ziren.powers x d xs :=
  Proofs.Ziren.ZkmRecursionCircuit.Whir.batch_eq x d a xs

/-- Each quadratic is checked at zero and one before the challenge update. -/
public theorem whir_messages (y claim : E) (ms : List (Message E)) :
    foldMessages y claim ms ↔ RoundEquations y claim (ms.map asRound) :=
  Proofs.Ziren.ZkmRecursionCircuit.Whir.messages_iff y claim ms

/-- The closing sum uses separate Lagrange and monomial contributions. -/
public theorem whir_terminal (n f : Nat) (fr poly : List E) (ts : List (Term E)) (claim : E) :
    terminalCheck n f fr poly ts claim ↔ Closing n f fr poly ts claim :=
  Proofs.Ziren.ZkmRecursionCircuit.Whir.terminal_iff n f fr poly ts claim

open Proofs.Ziren.ZkmRecursionCircuit.Whir

/-- Authenticate every initial stripe leaf or a single folded leaf in index order. -/
public theorem whir_leaf (h : Hashing E) (src : Source) (last : Bool)
    (width : Nat) (q : Query E) :
    verifyLeaf h src last width q ↔ Valid h src last width q :=
  verify_leaf_iff h src last width q

/-- Stripe batching and the folded leaf give the specified multilinear evaluation. -/
public theorem whir_answer (h : Hashing E) (src : Source) (x : E) (challenges : List E)
    (q : Query E) : foldQuery h src x challenges q = answer h src x challenges q :=
  fold_query h src x challenges q

/-- The final query uses successive squares of the generator at the LSB-first index. -/
public theorem whir_query (g : E) (bs : List Bool) (n : Nat) (leaf challenges poly : List E) :
    checkFinal g bs n leaf challenges poly ↔ FinalQuery g bs n leaf challenges poly :=
  final_query g bs n leaf challenges poly

open Spec.Ziren.Jagged in
/-- The verifier consumes all leaves in query order. Each answer and point use the
same index as its authenticated path, including the final polynomial checks. -/
public theorem whir_queries (h : Hashing E) (src : Source) (x : E) (g : Base) (n : Nat)
    (rs : List E) (poly : Option (List E)) (raw : Openings E) (out : List (E × List E)) :
    verifyQueries h src x g n rs poly raw out ↔ Queries h src x g n rs poly raw out :=
  queries_iff h src x g n rs poly raw out

end Formal
