import Projects.BitcoinStarkVerifier.WhirGc.Model.Translate
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Gadgets

/-! The gates of a tape do not depend on the input values. Two circuits for the
same tape differ only in the bits that `set_input` records. -/
open whir_gc.binary_tape

namespace BitcoinTape

/-- Forget the bit of an input wire. -/
def Item.erase : Item → Item
  | .input o _ => .input o false
  | .gate g => .gate g

/-- The circuit without its input bits. -/
def Build.erase (s : Build) : Nat × List Item := (s.next, s.items.map Item.erase)

/-- From circuits that differ in input bits alone, two computations return the
same result and again such circuits. -/
private def Same {α : Type} (m n : M α) : Prop :=
  ∀ s t : Build, s.erase = t.erase → (m s).1 = (n t).1 ∧ (m s).2.erase = (n t).2.erase

private theorem Same.pure {α : Type} (a : α) : Same (pure a) (pure a) := fun _ _ h => ⟨rfl, h⟩

private theorem Same.bind {α β : Type} {m n : M α} {f g : α → M β} (h : Same m n)
    (hf : ∀ a, Same (f a) (g a)) : Same (m >>= f) (n >>= g) := by
  intro s t e
  obtain ⟨e1, e2⟩ := h s t e
  have r := hf (m s).1 _ _ e2
  rw [e1] at r
  change (f (m s).1 (m s).2).1 = _ ∧ (f (m s).1 (m s).2).2.erase = _
  rw [e1]
  exact r

private theorem fresh_same (a b : Bool) : Same (fresh a) (fresh b) := by
  intro s t e
  have h1 : s.next = t.next := congrArg Prod.fst e
  have h2 : s.items.map Item.erase = t.items.map Item.erase := congrArg Prod.snd e
  exact ⟨h1, by simp [fresh, Build.erase, Item.erase, h1, h2]⟩

private theorem gate_same (op : Op) (x y : Nat) : Same (emitGate op x y) (emitGate op x y) := by
  intro s t e
  have h1 : s.next = t.next := congrArg Prod.fst e
  have h2 : s.items.map Item.erase = t.items.map Item.erase := congrArg Prod.snd e
  exact ⟨h1, by simp [emitGate, Build.erase, Item.erase, h1, h2]⟩

private theorem request_same (op : Op) (x y : Nat) : Same (request op x y) (request op x y) := by
  unfold request
  cases fold op (Pair.of x y) <;> first | exact .pure _ | exact gate_same _ _ _


private theorem requests_same (gs : List Gate) (wires : Array Nat) :
    Same (requests wires gs) (requests wires gs) := by
  induction gs generalizing wires with
  | nil => exact .pure _
  | cons g gs ih => exact .bind (request_same _ _ _) fun _ => ih _

private theorem place_same (c : Circuit) (ws : List Nat) : Same (place c ws) (place c ws) :=
  .bind (requests_same _ _) fun _ => .pure _

private theorem round_same (ws : List Nat) : Same (orRound ws) (orRound ws) := by
  induction ws using orRound.induct with
  | case1 x y rest ih => exact .bind (request_same _ _ _) fun _ => .bind ih fun _ => .pure _
  | case2 ws h =>
    match ws with
    | [] | [_] => exact .pure _
    | x :: y :: rest => exact absurd rfl (h x y rest)

private theorem loop_same (n : Nat) (ws : List Nat) : Same (orLoop n ws) (orLoop n ws) := by
  induction n generalizing ws with
  | zero => match ws with | [] | [_] | _ :: _ :: _ => exact .pure _
  | succ n ih =>
    match ws with
    | [] | [_] => exact .pure _
    | _ :: _ :: _ => exact .bind (round_same _) fun _ => ih _

private theorem zero_same (ws : List Nat) : Same (isZero ws) (isZero ws) :=
  .bind (loop_same _ _) fun _ => request_same _ _ _

private theorem check_same (ws : List Nat) : Same (zeroCheck ws) (zeroCheck ws) := by
  unfold zeroCheck
  split
  · exact .bind (zero_same _) fun _ => .pure _
  · exact .pure _

private theorem checks_same (n : Nat) (ws : List (List Nat)) : Same (zeroChecks n ws) (zeroChecks n ws) := by
  induction ws with
  | nil => exact .pure _
  | cons w ws ih => exact .bind (check_same _) fun _ => .bind ih fun _ => .pure _

private theorem xor_same (xs ys : List Nat) : Same (xorWords xs ys) (xorWords xs ys) := by
  induction xs generalizing ys with
  | nil => exact .pure _
  | cons x xs ih =>
    cases ys with
    | nil => exact .pure _
    | cons y ys => exact .bind (request_same _ _ _) fun _ => .bind (ih _) fun _ => .pure _

private theorem mux_same (s : Nat) (xs ys : List Nat) : Same (muxWords s xs ys) (muxWords s xs ys) := by
  induction xs generalizing ys with
  | nil => exact .pure _
  | cons x xs ih =>
    cases ys with
    | nil => exact .pure _
    | cons y ys =>
      exact .bind (request_same _ _ _) fun _ => .bind (request_same _ _ _) fun _ =>
        .bind (request_same _ _ _) fun _ => .bind (ih _) fun _ => .pure _

private theorem three_same (xs ys zs : List Nat) : Same (xorThree xs ys zs) (xorThree xs ys zs) := by
  induction xs generalizing ys zs with
  | nil => exact .pure _
  | cons x xs ih =>
    match ys, zs with
    | [], _ | _ :: _, [] => exact .pure _
    | y :: ys, z :: zs =>
      exact .bind (request_same _ _ _) fun _ => .bind (request_same _ _ _) fun _ =>
        .bind (ih _ _) fun _ => .pure _

private theorem conjoin_same (ok : Nat) (cs : List Nat) : Same (conjoin ok cs) (conjoin ok cs) := by
  induction cs generalizing ok with
  | nil => exact .pure _
  | cons c cs ih => exact .bind (request_same _ _ _) fun _ => ih _

private theorem fold_same {α σ : Type} {f : σ → α → M σ} (h : ∀ s a, Same (f s a) (f s a)) (l : List α)
    (s : σ) : Same (foldWires f s l) (foldWires f s l) := by
  induction l generalizing s with
  | nil => exact .pure _
  | cons a l ih => exact .bind (h _ _) fun _ => ih _

private theorem finishes_same (env : List (List Nat)) (l : List (Nat × Nat)) :
    Same (finishWires env l) (finishWires env l) := by
  induction l with
  | nil => exact .pure _
  | cons p l ih => exact .bind (xor_same _ _) fun _ => .bind ih fun _ => .pure _

/-- The gadgets of a library do not look at input bits. -/
private structure Quiet (L : Library) : Prop where
  product (x y : List Nat) : Same (L.product x y) (L.product x y)
  square (x : List Nat) : Same (L.square x) (L.square x)
  arith (op : KbOp) (x y : List Nat) : Same (L.arith op x y) (L.arith op x y)
  canonical (x : List Nat) : Same (L.canonical x) (L.canonical x)
  compress (cv block : List (List Nat)) (counter len flags : Nat) :
    Same (L.compress cv block counter len flags) (L.compress cv block counter len flags)

private theorem turn_same (block state : List (List Nat)) (p : Nat × Nat × Nat × Nat × Nat × Nat) :
    Same (turnWires block state p) (turnWires block state p) := by
  obtain ⟨a, b, c, d, i, j⟩ := p
  unfold turnWires
  generalize mixer = g
  exact .bind (place_same g _) fun _ => .pure _

private theorem compress_same (cv block : List (List Nat)) (counter len flags : Nat) :
    Same (compressWires cv block counter len flags) (compressWires cv block counter len flags) := by
  unfold compressWires
  generalize entries.map _ = start
  generalize mixes = ms
  generalize finishes = fs
  exact .bind (fold_same (turn_same block) ms start) fun _ => .bind (finishes_same _ _) fun _ => .pure _

private theorem recorded_quiet : Quiet recorded where
  product x y := place_same towerProduct (x ++ y)
  square x := place_same towerSquare x
  arith op x y := place_same (circuit op) (x ++ y)
  canonical x := .bind (place_same canonicalTest x) fun _ => .pure _
  compress := compress_same

section
variable {L : Library} (q : Quiet L)
include q

private theorem link_same (env : List (List Nat)) (l : Link) : Same (L.link env l) (L.link env l) := by
  cases l with
  | square i => exact .bind (q.square _) fun _ => .pure _
  | product i j => exact .bind (q.product _ _) fun _ => .pure _

private theorem inverse_same (x : List Nat) : Same (L.inverse x) (L.inverse x) := by
  unfold Library.inverse
  generalize inversion = ls
  exact .bind (fold_same (link_same q) ls [x]) fun _ => .pure _

private theorem operand_same (k : Bool) (w : List Nat) :
    Same (kbOperand L k w) (kbOperand L k w) := by
  refine .bind (check_same _) fun _ => ?_
  cases k
  · exact .bind (q.canonical _) fun _ => .pure _
  · exact .pure _

section
open Blake3

private theorem chain_same (n : Node (List Nat)) : Same (n.chain L.compress) (n.chain L.compress) :=
  .bind (q.compress _ _ _ _ _) fun _ => .pure _

private theorem chunk_same (i : Nat) (cv : List (List Nat)) (start : Nat)
    (c : List (List (List Nat) × Nat)) :
    Same (chunkNode L.compress i cv start c) (chunkNode L.compress i cv start c) := by
  induction c generalizing cv start with
  | nil => exact .pure _
  | cons b c ih =>
    cases c with
    | nil => exact .pure _
    | cons d c => exact .bind (q.compress _ _ _ _ _) fun _ => ih _ _

private theorem push_same (key : List (List Nat)) (fuel total : Nat) (stack : List (List (List Nat)))
    (cv : List (List Nat)) :
    Same (push L.compress key fuel total stack cv) (push L.compress key fuel total stack cv) := by
  induction fuel generalizing total stack cv with
  | zero => exact .pure _
  | succ fuel ih =>
    cases stack with
    | nil => exact .pure _
    | cons left stack =>
      unfold push
      split
      · exact .bind (chain_same q _) fun _ => ih _ _ _
      · exact .pure _

private theorem finish_same (key : List (List Nat)) (stack : List (List (List Nat))) (n : Node (List Nat)) :
    Same (finish L.compress key stack n) (finish L.compress key stack n) := by
  induction stack generalizing n with
  | nil => exact .pure _
  | cons left stack ih => exact .bind (chain_same q _) fun _ => ih _

private theorem hash_same (msg : List Nat) : Same (L.hash msg) (L.hash msg) := by
  unfold Library.hash
  generalize Blake3.iv.map constant = key
  generalize wireChunks msg = chunks
  generalize 0 = i
  generalize ([] : List (List (List Nat))) = stack
  induction chunks generalizing i stack with
  | nil => exact .pure _
  | cons c chunks ih =>
    cases chunks with
    | nil =>
      exact .bind (chunk_same q _ _ _ _) fun _ => .bind (finish_same q _ _ _) fun _ =>
        .bind (q.compress _ _ _ _ _) fun _ => .pure _
    | cons d chunks =>
      exact .bind (chunk_same q _ _ _ _) fun _ => .bind (chain_same q _) fun _ =>
        .bind (push_same q _ _ _ _ _) fun _ => ih _ _

end

private theorem halves_same (msg : List Nat) : Same (halves L msg) (halves L msg) :=
  .bind (hash_same q _) fun _ => .pure _

private theorem emit_same (op : TOp) (ws : List (List Nat)) (ks : List Bool) :
    Same (op.emit L ws ks) (op.emit L ws ks) := by
  unfold TOp.emit
  split
  · exact .bind (xor_same _ _) fun _ => .pure _
  · exact .bind (q.product _ _) fun _ => .pure _
  · exact .bind (q.square _) fun _ => .pure _
  · exact .bind (zero_same _) fun _ => .bind (request_same _ _ _) fun _ =>
      .bind (inverse_same q _) fun _ => .pure _
  · exact .bind (xor_same _ _) fun _ => .bind (zero_same _) fun _ => .pure _
  · exact .bind (zero_same _) fun _ => .bind (request_same _ _ _) fun _ => .pure _
  · exact .pure _
  · exact .bind (checks_same _ _) fun _ => .pure _
  · exact .bind (check_same _) fun _ => .pure _
  · exact .bind (checks_same _ _) fun _ => .bind (hash_same q _) fun _ => .pure _
  · exact .pure _
  · exact .bind (check_same _) fun _ => .bind (mux_same _ _ _) fun _ => .pure _
  · exact .bind (check_same _) fun _ => .bind (halves_same q _) fun _ => .pure _
  · exact .bind (check_same _) fun _ => .bind (mux_same _ _ _) fun _ =>
      .bind (three_same _ _ _) fun _ => .bind (halves_same q _) fun _ => .pure _
  · exact .bind (operand_same q _ _) fun _ => .bind (operand_same q _ _) fun _ =>
      .bind (q.arith _ _ _) fun _ => .pure _
  · exact .pure _

omit q in
private theorem fresh_wires_same (ps bs : List Bool) (h : ps.length = bs.length) :
    Same (freshWires ps) (freshWires bs) := by
  induction ps generalizing bs with
  | nil =>
    cases bs with
    | nil => exact .pure _
    | cons => cases h
  | cons a ps ih =>
    cases bs with
    | nil => cases h
    | cons b bs => exact .bind (fresh_same _ _) fun _ => .bind (ih bs (Nat.succ.inj h)) fun _ => .pure _

private theorem step_same (inputs other : Nat → Elt) (width : Nat → Nat) (op : TOp) (live : Bool)
    (e : Env) : Same (op.step L inputs width live e) (op.step L other width live e) := by
  cases live with
  | false => exact .pure _
  | true =>
    have gates : Same (op.gates L e) (op.gates L e) :=
      .bind (emit_same q _ _ _) fun _ => .bind (conjoin_same _ _) fun _ => .pure _
    cases op with
    | input n => exact .bind (fresh_wires_same _ _ (by rw [List.length_take, List.length_take, length_bits, length_bits])) fun _ => .pure _
    | _ => exact gates

end

/-- The output wire, the gates and the numbering of all wires are the same for
any two input assignments. -/
theorem translate_oblivious (tape : List TOp) (inputs other : Nat → Elt) :
    (translate recorded tape inputs .empty).1 = (translate recorded tape other .empty).1 ∧
      (translate recorded tape inputs .empty).2.erase = (translate recorded tape other .empty).2.erase := by
  have go (width : Nat → Nat) (ops : List TOp) (live : List Bool) (e : Env) :
      Same (translateFrom recorded inputs width ops live e) (translateFrom recorded other width ops live e) := by
    induction ops generalizing live e with
    | nil => exact .pure _
    | cons op ops ih =>
      cases live with
      | nil => exact .pure _
      | cons here live => exact .bind (step_same recorded_quiet _ _ _ _ _ _) fun _ => ih _ _
  exact Same.bind (go _ _ _ _) (fun _ => Same.pure _) _ _ rfl

end BitcoinTape
