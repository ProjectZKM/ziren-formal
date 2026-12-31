import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Compress
import Projects.BitcoinStarkVerifier.WhirGc.Proofs.Tree

/-! The hash circuit computes Blake3 for messages of every length. -/
open BitcoinTape BitcoinTape.Blake3

namespace BitcoinTape

/-- The compression function on words, in the identity monad. -/
abbrev plain (cv block : List Word) (counter len flags : Nat) : Id (List Word) :=
  compress cv block counter len flags

/-- A circuit for the compression function. -/
def Compresses (f : List (List Nat) → List (List Nat) → Nat → Nat → Nat → M (List (List Nat))) : Prop :=
  ∀ {s : Build} {wc wb : List (List Nat)} {cv block : List Word}, HoldAll s wc cv → HoldAll s wb block →
    cv.length = 8 → block.length = 16 → ∀ counter len flags,
      Does (f wc wb counter len flags) s fun t out => HoldAll t out (compress cv block counter len flags)

/-- The wires carry the eight words of a chaining value. -/
def Chain (s : Build) (ws : List (List Nat)) (cv : List Word) : Prop := HoldAll s ws cv ∧ cv.length = 8

theorem Chain.mono {s t : Build} {ws : List (List Nat)} {cv : List Word} (h : Chain s ws cv) (le : s ≤ t) :
    Chain t ws cv := ⟨h.1.mono le, h.2⟩

def Block (s : Build) (w : List (List Nat) × Nat) (b : List Word × Nat) : Prop :=
  HoldAll s w.1 b.1 ∧ w.2 = b.2 ∧ b.1.length = 16

theorem blocks_mono {s t : Build} {w : List (List (List Nat) × Nat)} {b : List (List Word × Nat)}
    (h : List.Forall₂ (Block s) w b) (le : s ≤ t) : List.Forall₂ (Block t) w b :=
  h.imp fun _ _ h => ⟨h.1.mono le, h.2⟩

theorem chunks_mono {s t : Build} {w : List (List (List (List Nat) × Nat))}
    {b : List (List (List Word × Nat))} (h : List.Forall₂ (List.Forall₂ (Block s)) w b) (le : s ≤ t) :
    List.Forall₂ (List.Forall₂ (Block t)) w b := h.imp fun _ _ h => blocks_mono h le

def SameNode (s : Build) (w : Node (List Nat)) (n : Node Word) : Prop :=
  Chain s w.cv n.cv ∧ HoldAll s w.block n.block ∧ n.block.length = 16 ∧
    w.counter = n.counter ∧ w.len = n.len ∧ w.flags = n.flags

section
variable {f : List (List Nat) → List (List Nat) → Nat → Nat → Nat → M (List (List Nat))}
  (hf : Compresses f) {s : Build}
include hf

private theorem take_does {wc wb : List (List Nat)} {cv block : List Word} (hc : Chain s wc cv)
    (hb : HoldAll s wb block) (lb : block.length = 16) (counter len flags : Nat) :
    Does (do let out ← f wc wb counter len flags; pure (out.take 8)) s fun t out =>
      Chain t out ((compress cv block counter len flags).take 8) :=
  .bind (hf hc.1 hb hc.2 lb counter len flags) fun _ _ _ h =>
    .pure ⟨List.forall₂_take 8 h, by simp [compress]⟩

theorem chain_does {w : Node (List Nat)} {n : Node Word} (h : SameNode s w n) :
    Does (w.chain f) s fun t out => Chain t out (n.chain plain).run := by
  obtain ⟨hc, hb, lb, e1, e2, e3⟩ := h
  unfold Node.chain
  rw [e1, e2, e3]
  exact take_does hf hc hb lb _ _ _

theorem root_does {w : Node (List Nat)} {n : Node Word} (h : SameNode s w n) :
    Does (w.root f) s fun t out => Chain t out (n.root plain).run := by
  obtain ⟨hc, hb, lb, _, e2, e3⟩ := h
  unfold Node.root
  rw [e2, e3]
  exact take_does hf hc hb lb _ _ _

theorem chunk_does (counter start : Nat) {wc : List (List Nat)} {cv : List Word} (hc : Chain s wc cv)
    {wb : List (List (List Nat) × Nat)} {blocks : List (List Word × Nat)}
    (hb : List.Forall₂ (Block s) wb blocks) (ne : blocks ≠ []) :
    Does (chunkNode f counter wc start wb) s fun t n =>
      SameNode t n (chunkNode plain counter cv start blocks).run := by
  induction wb generalizing s wc cv start blocks with
  | nil => cases hb; exact absurd rfl ne
  | cons w wb ih =>
    obtain _ | @⟨_, b, _, blocks, h, hb⟩ := hb
    obtain ⟨w, n⟩ := w
    obtain ⟨b, k⟩ := b
    obtain ⟨h, rfl, l⟩ := h
    cases hb with
    | nil => exact .pure ⟨hc, h, l, rfl, rfl, rfl⟩
    | cons h' hb =>
      refine .bind (hf hc.1 h hc.2 l counter 64 start) fun out t le r => ?_
      exact ih 0 ⟨List.forall₂_take 8 r, by simp [compress]⟩ (blocks_mono (.cons h' hb) le) (by simp)

omit hf in
private theorem parent_same {wk wl wr : List (List Nat)} {key left right : List Word}
    (hk : Chain s wk key) (hl : Chain s wl left) (hr : Chain s wr right) :
    SameNode s (parent wk wl wr) (parent key left right) :=
  ⟨hk, List.rel_append hl.1 hr.1, by simp [parent, hl.2, hr.2], rfl, rfl, rfl⟩

theorem push_does (fuel total : Nat) {wk wv : List (List Nat)} {key cv : List Word}
    {ws : List (List (List Nat))} {stack : List (List Word)} (hk : Chain s wk key)
    (hs : List.Forall₂ (Chain s) ws stack) (hv : Chain s wv cv) :
    Does (push f wk fuel total ws wv) s fun t out =>
      List.Forall₂ (Chain t) out (push plain key fuel total stack cv).run := by
  induction fuel generalizing s total ws stack wv cv with
  | zero => exact .pure (.cons hv hs)
  | succ fuel ih =>
    cases hs with
    | nil => exact .pure (.cons hv .nil)
    | @cons wl left ws stack hl hs =>
      unfold push
      split
      · refine .bind (chain_does hf (parent_same hk hl hv)) fun up t le r => ?_
        exact ih _ (hk.mono le) (hs.imp fun _ _ h => h.mono le) r
      · exact .pure (.cons hv (.cons hl hs))

theorem finish_chain_does {wk : List (List Nat)} {key : List Word} {ws : List (List (List Nat))}
    {stack : List (List Word)} {w : Node (List Nat)} {n : Node Word} (hk : Chain s wk key)
    (hs : List.Forall₂ (Chain s) ws stack) (h : SameNode s w n) :
    Does (finish f wk ws w) s fun t out => SameNode t out (finish plain key stack n).run := by
  induction ws generalizing s stack w n with
  | nil => cases hs; exact .pure h
  | cons wl ws ih =>
    obtain _ | @⟨_, left, _, stack, hl, hs⟩ := hs
    refine .bind (chain_does hf h) fun right t le r => ?_
    exact ih (stack := stack) (n := parent key left (n.chain plain).run) (hk.mono le)
      (hs.imp fun _ _ h => h.mono le) (parent_same (hk.mono le) (hl.mono le) r)

theorem hash_from_does (i : Nat) {wk : List (List Nat)} {key : List Word}
    {ws : List (List (List Nat))} {stack : List (List Word)}
    {wc : List (List (List (List Nat) × Nat))} {chunks : List (List (List Word × Nat))}
    (hk : Chain s wk key) (hs : List.Forall₂ (Chain s) ws stack)
    (hc : List.Forall₂ (List.Forall₂ (Block s)) wc chunks) (full : ∀ c ∈ chunks, c ≠ [])
    (ne : chunks ≠ []) :
    Does (hashFrom f wk i ws wc) s fun t out => Chain t out (hashFrom plain key i stack chunks).run := by
  induction wc generalizing s i ws stack chunks with
  | nil => cases hc; exact absurd rfl ne
  | cons w wc ih =>
    obtain _ | @⟨_, c, _, chunks, h, hc⟩ := hc
    obtain ⟨here, full⟩ := List.forall_mem_cons.mp full
    cases hc with
    | nil =>
      refine .bind (chunk_does hf i 1 hk h here) fun n t le r => ?_
      refine .bind (finish_chain_does hf (hk.mono le) (hs.imp fun _ _ h => h.mono le) r)
        fun n u _ r => root_does hf r
    | cons h' hc =>
      refine .bind (chunk_does hf i 1 hk h here) fun n t le r => ?_
      refine .bind (chain_does hf r) fun v u le1 r => ?_
      have le2 := Build.le_trans le le1
      refine .bind (push_does hf _ _ (hk.mono le2) (hs.imp fun _ _ h => h.mono le2) r) fun st p le3 r => ?_
      have le := Build.le_trans le2 le3
      exact ih (i+1) (hk.mono le) r (chunks_mono (.cons h' hc) le) full (by simp)

end

/-! ### Splitting the message -/

/-- The wires carry the bits of the bytes in order. -/
abbrev Bytes (s : Build) (ws : List Nat) (msg : List Blake3.Byte) : Prop := Rds s ws (msg.flatMap bitsOf)

theorem bytes_length (msg : List Blake3.Byte) : (msg.flatMap bitsOf).length = 8 * msg.length := by
  induction msg with
  | nil => rfl
  | cons b msg ih => rw [List.flatMap_cons, List.length_append, ih, length_bits, List.length_cons]; omega

theorem bytes_drop (k : Nat) (msg : List Blake3.Byte) :
    (msg.flatMap bitsOf).drop (8*k) = (msg.drop k).flatMap bitsOf := by
  induction k generalizing msg with
  | zero => rfl
  | succ k ih =>
    cases msg with
    | nil => simp
    | cons b msg =>
      rw [List.flatMap_cons, List.drop_append, length_bits, List.drop_of_length_le (by rw [length_bits]; omega),
        List.nil_append, show 8 * (k+1) - 8 = 8 * k by omega, ih, List.drop_succ_cons]

theorem bytes_take (k : Nat) (msg : List Blake3.Byte) :
    (msg.flatMap bitsOf).take (8*k) = (msg.take k).flatMap bitsOf := by
  induction k generalizing msg with
  | zero => rfl
  | succ k ih =>
    cases msg with
    | nil => simp
    | cons b msg =>
      rw [List.flatMap_cons, List.take_append, length_bits, List.take_of_length_le (by rw [length_bits]; omega),
        show 8 * (k+1) - 8 = 8 * k by omega, ih, List.take_succ_cons, List.flatMap_cons]

theorem Bytes.length {s : Build} {ws : List Nat} {msg : List Blake3.Byte} (h : Bytes s ws msg) :
    ws.length = 8 * msg.length := by rw [h.length_eq, bytes_length]

theorem pieces_rel {s : Build} {n : Nat} (hn : 0 < n) (fuel fuel' : Nat) {ws : List Nat}
    {msg : List Blake3.Byte} (h : Bytes s ws msg) (hw : ws.length ≤ fuel') (hm : msg.length ≤ fuel) :
    List.Forall₂ (Bytes s) (pieces (8*n) fuel' ws) (pieces n fuel msg) := by
  have len := h.length
  induction fuel generalizing ws msg fuel' with
  | zero =>
    obtain rfl : msg = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    cases fuel' <;> exact .cons h .nil
  | succ fuel ih =>
    by_cases small : msg.length ≤ n
    · have e : pieces (8*n) fuel' ws = [ws] := by
        cases fuel' with
        | zero => rfl
        | succ k => simp only [pieces]; rw [ite_eq_left (by omega)]
      rw [e]
      simp only [pieces]
      rw [ite_eq_left small]
      exact .cons h .nil
    · obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
      simp only [pieces]
      rw [ite_eq_right (by omega), ite_eq_right small]
      have ht := List.forall₂_take (8*n) h
      have hd := List.forall₂_drop (8*n) h
      rw [bytes_take] at ht
      rw [bytes_drop] at hd
      refine .cons ht (ih k hd ?_ ?_ (Bytes.length hd)) <;> simp only [List.length_drop] <;> omega

theorem pieces_ne {α : Type} (n fuel : Nat) (xs : List α) : pieces n fuel xs ≠ [] := by
  cases fuel <;> simp only [pieces]
  · simp
  · split <;> simp

theorem bits_pad {n : Nat} {bs : List Bool} (h : bs.length ≤ n) :
    bitsOf (ofBits n bs) = bs ++ List.replicate (n - bs.length) false := by
  refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
  rw [getElem_bits, getLsbD_ofBits _ _ (by simpa using hi), List.getElem_append]
  split
  · rename_i lt; rw [List.getD_eq_getElem _ _ lt]
  · rw [List.getElem_replicate, List.getD_eq_default _ _ (by omega)]

theorem words_does {s : Build} (wf : s.WF) {ws : List Nat} {msg : List Blake3.Byte} (h : Bytes s ws msg) :
    HoldAll s (wireWords ws) (wordsOf msg) := by
  unfold HoldAll wireWords wordsOf
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro i _
  have r := List.forall₂_take 32 (List.forall₂_drop (32*i) h)
  rw [show 32*i = 8*(4*i) by omega, bytes_drop, show 32 = 8*4 from rfl, bytes_take] at r
  have len : ((msg.drop (4*i)).take 4).length ≤ 4 := by simp
  change Rds s _ _
  rw [bits_pad (by rw [bytes_length]; omega)]
  refine List.rel_append ?_ ?_
  · rw [show 32*i = 8*(4*i) by omega]; exact r
  · rw [← r.length_eq, ← show 32*i = 8*(4*i) by omega]
    generalize 32 - _ = k
    induction k with
    | zero => exact .nil
    | succ k ih => exact .cons (zero_rd wf) ih

theorem chunks_does {s : Build} (wf : s.WF) {ws : List Nat} {msg : List Blake3.Byte} (h : Bytes s ws msg) :
    List.Forall₂ (List.Forall₂ (Block s)) (wireChunks ws) (chunksOf msg) := by
  unfold wireChunks chunksOf
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine (pieces_rel (n := 1024) (by decide) _ _ h (Nat.le_refl _) (Nat.le_refl _)).imp fun a b h => ?_
  unfold blocksOf
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine (pieces_rel (n := 64) (by decide) _ _ h (Nat.le_refl _) (Nat.le_refl _)).imp fun a b h => ?_
  exact ⟨words_does wf h, by have := h.length; simp only; omega, by simp [wordsOf]⟩

/-- The wires of the digest carry the Blake3 digest of the message, for every
message length. -/
theorem hash_does {L : Library} (hf : Compresses L.compress) {s : Build} {ws : List Nat}
    {msg : List Blake3.Byte} (h : Bytes s ws msg) :
    Does (L.hash ws) s fun t out => Chain t out (hash msg) := by
  rw [hash_reference]
  refine .wf fun wf => hash_from_does hf 0 ⟨?_, rfl⟩ .nil (chunks_does wf h) ?_ ?_
  · unfold HoldAll
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    exact fun x _ => constant_rds x wf
  · intro c hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    simp only [blocksOf, ne_eq, List.map_eq_nil_iff]
    exact pieces_ne _ _ _
  · simp only [chunksOf, ne_eq, List.map_eq_nil_iff]
    exact pieces_ne _ _ _

end BitcoinTape
