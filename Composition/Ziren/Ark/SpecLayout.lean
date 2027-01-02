module

public import Composition.Ziren.Ark.SpecMoves
public import Composition.Ziren.Ark.Layout
public import Composition.Ziren.Ark.Grind.Compress

/-!
# `Layout.nodes` against the paths of ArkLib's WHIR spec, for the pinned schedules

`Layout.nodes` lists the nodes of a batch opening in the order of ArkLib's stages. It was
written from ArkLib's stage definitions. Here the order, the sizes and the proof-of-work bits
are derived from the two objects themselves.

* `Move` is a move of WHIR with its sizes as numbers, and `Move.entry F` is its typed form: an
  ArkLib position (`OraclePos.message X`, `.oracle X I` or `.challenge C`, with the type
  written out from the numbers) and the bits of a challenge.
* `shapeMoves seq s bs cfb cqb` lists the moves of a shape, with sequential (`seq = true`) or
  block out-of-domain samples.
* `block_spec` and `seq_spec`: on **every path** of the protocol spec that the Fiat–Shamir
  claims are stated for (`ScheduleBits.W`, `Seq.W`), the moves with the bits `whirBits` of
  `ScheduleBits.checks` are `shapeMoves` of the shape, in typed form. So the number of folding
  rounds, the row and domain bits of every committed word, the number and the coordinates of
  the out-of-domain points, the number of positions and their domain, the length of the final
  message and the bits of every challenge are those of the shape and of `schedBits`.
* `loaded_nodes`: for every schedule that the recursive verifier loads with a configuration
  `cfg` at height `n`, `Layout.nodes` is the claims, `λ` with `batchPow` bits and then
  `cfgMoves cfg n` under `Move.nodes`. `cfgMoves` is computed from the configuration alone: the
  shape `shapeOf cfg n` and the proof-of-work widths `Config.widths` in the order in which the
  verifier reads them.
* `core_moves`, `shrink_moves`, `compress_moves`: for the three generated configurations,
  `cfgMoves` is `shapeMoves false` of the shape and bits that the block claims use. The pinned
  Ziren draws all out-of-domain points of a level before it absorbs their answers (PR #670).
  `shapeMoves true`, the sequential order of the analysis before that change, has the same
  challenges in the same order, with the same bits, and the same prover messages in the same
  order. The two orders differ only in how the out-of-domain points and answers of a level are
  interleaved.

The configurations are `Generated/Schedules.lean`, which `tools/ark_schedules.py` produces from
the pinned Rust parameter derivation.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged
open Whir Whir.ACFY24 Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor
  FreeM Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved
  Composition.Ziren.Ark.NodeBound Composition.Ziren.Ark.ScheduleBits
  Composition.Ziren.Ark.SpecMoves Composition.Ziren.Ark.Layout

namespace Composition.Ziren.Ark.SpecLayout

/-- A move of WHIR with its sizes as numbers. -/
inductive Move where
  /-- The pre-challenge of a scalar folding round. It has one value. -/
  | foldPre
  /-- The message of a scalar folding round: two field elements. -/
  | foldMsg
  /-- The challenge of a folding round: a field element, with its bits. -/
  | foldChal (bits : ℕ)
  /-- A committed word with `2 ^ rows` rows on a domain of `2 ^ domain` points. -/
  | commit (rows domain : ℕ)
  /-- A block of `s` out-of-domain points of `coords` coordinates each. -/
  | oodBlock (s coords : ℕ)
  /-- The `s` answers to a block. -/
  | oodBlockAns (s : ℕ)
  /-- One out-of-domain point of `coords` coordinates. -/
  | oodPoint (coords : ℕ)
  /-- The answer to one out-of-domain point. -/
  | oodAns
  /-- `t` positions of a domain of `2 ^ domain` points, with their bits. -/
  | positions (t domain bits : ℕ)
  /-- The batching seed of a level: a field element. -/
  | seed
  /-- The final message: `2 ^ vars` field elements. -/
  | final (vars : ℕ)
  deriving DecidableEq, Repr

/-- **The typed form of a move**: its position in ArkLib's oracle protocol, and the bits of a
    challenge. -/
def Move.entry (F : Type) : Move → Entry
  | .foldPre => (OraclePos.challenge PUnit.{1}, some 0)
  | .foldMsg => (OraclePos.message (F × F), none)
  | .foldChal b => (OraclePos.challenge F, some b)
  | .commit rows n =>
    (OraclePos.oracle (Fin (2 ^ n) → Fin (2 ^ rows) → F) (wordInterface F (Fin (2 ^ n)) rows),
      none)
  | .oodBlock s κ => (OraclePos.challenge (Fin s → Fin κ → F), some 0)
  | .oodBlockAns s => (OraclePos.message (Fin s → Fin 1 → F), none)
  | .oodPoint κ => (OraclePos.challenge (Fin κ → F), some 0)
  | .oodAns => (OraclePos.message (Fin 1 → F), none)
  | .positions t n b => (OraclePos.challenge (Fin t → Fin (2 ^ n)), some b)
  | .seed => (OraclePos.challenge F, some 0)
  | .final c => (OraclePos.message (Fin (2 ^ c + 0) → F), none)

/-- The folding rounds of a stage in execution order. ArkLib's loop counts down, so its round
    `j` of `k` is executed as round `k - 1 - j`. -/
def rounds (k : ℕ) (fb : ℕ → ℕ) : List Move :=
  downList (fun j => [.foldPre, .foldMsg, .foldChal (fb j)]) k

/-- The out-of-domain stage of `s` samples: sequential or as one block. -/
def oodMoves (seq : Bool) (s κ : ℕ) : List Move :=
  if seq then (List.replicate s [Move.oodPoint κ, Move.oodAns]).flatten
  else [.oodBlock s κ, .oodBlockAns s]

section Params

variable {F : Type} [Field F]

/-- The moves of interleaved parameters. -/
def iMoves (seq : Bool) : {k c n : ℕ} → IParams F k c n → LevelBitsSeq → (ℕ → ℕ) → ℕ → List Move
  | k, c, n, .close _ t, _, cfb, cqb => rounds k cfb ++ [.final c, .positions t n cqb]
  | _, _, _, @IParams.level _ _ k k' c' n n' _ p rest, bs, cfb, cqb =>
    rounds k (bs 0).1 ++ [.commit k' n'] ++ oodMoves seq p.ood (k' + c') ++
      [.positions p.queries n (bs 0).2, .seed] ++ iMoves seq rest (bs ∘ Nat.succ) cfb cqb

variable [Fintype F] [DecidableEq F]

theorem rounds_entries (n c k : ℕ) (fb : ℕ → ℕ) :
    downList (fun j => roundList (FoldingRound.scalar F (Fin (2 ^ n)) c) (fb j)) k =
      (rounds k fb).map (Move.entry F) := by
  rw [rounds, downList_map]
  rfl

omit [Field F] [Fintype F] [DecidableEq F] in
theorem ood_entries (s κ : ℕ) :
    oodList F (Fin κ → F) [()].length (.block s) = (oodMoves false s κ).map (Move.entry F) ∧
    oodList F (Fin κ → F) [()].length (.seq s) = (oodMoves true s κ).map (Move.entry F) := by
  refine ⟨rfl, ?_⟩
  simp only [oodList, oodMoves, ite_true, List.map_flatten, List.map_replicate]
  rfl

theorem level_entries {k k' c' n n' : ℕ} (s t : ℕ) (mode : OodMode) (seq : Bool) (fb : ℕ → ℕ)
    (qb : ℕ) (ho : oodList F (Fin (k' + c') → F) [()].length mode =
      (oodMoves seq s (k' + c')).map (Move.entry F)) :
    levelList (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) k (Fin (2 ^ n')) k'
        (Fin (k' + c') → F) [()].length mode (Fin t → Fin (2 ^ n)) F fb qb =
      (rounds k fb ++ [Move.commit k' n'] ++ oodMoves seq s (k' + c') ++
        [Move.positions t n qb, Move.seed]).map (Move.entry F) := by
  rw [levelList, ho, rounds_entries]
  simp only [List.map_append, List.append_assoc]
  rfl

theorem close_entries (En : Encoder F) {k c n : ℕ} (D : Fin (2 ^ n) ↪ F) (t : ℕ)
    (fb : ℕ → ℕ) (qb : ℕ) :
    closeList (closeSpec' En (k := k) (c := c) D t) fb qb =
      (rounds k fb ++ [Move.final c, Move.positions t n qb]).map (Move.entry F) := by
  rw [closeList, rounds_entries]
  simp only [List.map_append, List.nil_append, List.append_nil]
  rfl

/-- The block model is plain and its moves are `iMoves false`. -/
theorem block_entries (En : Encoder F) : {k c n : ℕ} → (P : IParams F k c n) →
    (bs : LevelBitsSeq) → (cfb : ℕ → ℕ) → (cqb : ℕ) →
    Plain (Interleaved.whirSpec' En P) ∧
    levelsList (Interleaved.whirSpec' En P).levels bs ++
      closeList (Interleaved.whirSpec' En P).close cfb cqb =
        (iMoves false P bs cfb cqb).map (Move.entry F)
  | _, _, _, .close D t, _, cfb, cqb => ⟨⟨trivial, rfl, rfl⟩, close_entries En D t cfb cqb⟩
  | _, _, _, @IParams.level _ _ k k' c' n n' D p rest, bs, cfb, cqb => by
    obtain ⟨⟨hl, hc, ht⟩, ih⟩ := block_entries En rest (bs ∘ Nat.succ) cfb cqb
    refine ⟨⟨⟨rfl, hl⟩, hc, ht⟩, ?_⟩
    show (levelList _ k (Fin (2 ^ n')) k' (Fin (k' + c') → F) [()].length (.block p.ood)
        (Fin p.queries → Fin (2 ^ n)) F (bs 0).1 (bs 0).2 ++
      levelsList (Interleaved.whirSpec' En rest).levels (bs ∘ Nat.succ)) ++
      closeList (Interleaved.whirSpec' En rest).close cfb cqb = _
    rw [List.append_assoc, ih, level_entries p.ood p.queries _ false _ _ (ood_entries _ _).1,
      iMoves]
    simp only [List.map_append, List.append_assoc]

/-- The sequential model is plain and its moves are `iMoves true`. -/
theorem seq_entries (En : Encoder F) : {k c n : ℕ} → (P : IParams F k c n) →
    (bs : LevelBitsSeq) → (cfb : ℕ → ℕ) → (cqb : ℕ) →
    Plain (Seq.whirSpec' En P) ∧
    levelsList (Seq.whirSpec' En P).levels bs ++ closeList (Seq.whirSpec' En P).close cfb cqb =
      (iMoves true P bs cfb cqb).map (Move.entry F)
  | _, _, _, .close D t, _, cfb, cqb => ⟨⟨trivial, rfl, rfl⟩, close_entries En D t cfb cqb⟩
  | _, _, _, @IParams.level _ _ k k' c' n n' D p rest, bs, cfb, cqb => by
    obtain ⟨⟨hl, hc, ht⟩, ih⟩ := seq_entries En rest (bs ∘ Nat.succ) cfb cqb
    refine ⟨⟨⟨rfl, hl⟩, hc, ht⟩, ?_⟩
    show (levelList _ k (Fin (2 ^ n')) k' (Fin (k' + c') → F) [()].length (.seq p.ood)
        (Fin p.queries → Fin (2 ^ n)) F (bs 0).1 (bs 0).2 ++
      levelsList (Seq.whirSpec' En rest).levels (bs ∘ Nat.succ)) ++
      closeList (Seq.whirSpec' En rest).close cfb cqb = _
    rw [List.append_assoc, ih, level_entries p.ood p.queries _ true _ _ (ood_entries _ _).2,
      iMoves]
    simp only [List.map_append, List.append_assoc]

end Params

/-- The moves of a shape. Word `(k, c, n)` of a level folds `k` rounds, commits the next word,
    samples points of `c` coordinates out of domain and draws positions of its domain of
    `2 ^ n` points. -/
def shapeMoves (seq : Bool) : Shape → LevelBitsSeq → (ℕ → ℕ) → ℕ → List Move
  | .close w t, _, cfb, cqb => rounds w.rows cfb ++ [.final w.code, .positions t w.folded cqb]
  | .level w s t rest, bs, cfb, cqb =>
    rounds w.rows (bs 0).1 ++ [.commit rest.word.rows rest.word.folded] ++
      oodMoves seq s w.code ++ [.positions t w.folded (bs 0).2, .seed] ++
      shapeMoves seq rest (bs ∘ Nat.succ) cfb cqb

theorem iMoves_level {F : Type} [Field F] (seq : Bool) {k n : ℕ} (D : Fin (2 ^ n) ↪ F)
    (p : ACFY24LevelParams) (r : Σ k c n, IParams F k c n) {a b c : ℕ} (h1 : r.1 = a)
    (h2 : r.2.2.1 = b) (h3 : r.1 + r.2.1 = c) (bs : LevelBitsSeq) (cfb : ℕ → ℕ) (cqb : ℕ) :
    iMoves seq (IParams.level (k := k) D p r.2.2.2) bs cfb cqb =
      rounds k (bs 0).1 ++ [Move.commit a b] ++ oodMoves seq p.ood c ++
        [Move.positions p.queries n (bs 0).2, Move.seed] ++
        iMoves seq r.2.2.2 (bs ∘ Nat.succ) cfb cqb := by
  obtain ⟨k', c', n', P⟩ := r
  subst h1 h2 h3
  rfl

/-- The moves of the parameters built from a chained shape are the moves of the shape. -/
theorem toIParams_moves {F : Type} [Field F] {m : ℕ} (D : ∀ j, j ≤ m → (Fin (2 ^ j) ↪ F))
    (seq : Bool) : ∀ (s : Shape) (h : s.Folded m), s.Chained → ∀ (bs : LevelBitsSeq)
      (cfb : ℕ → ℕ) (cqb : ℕ),
      iMoves seq (toIParams D s h).2.2.2 bs cfb cqb = shapeMoves seq s bs cfb cqb
  | .close _ _, _, _, _, _, _ => rfl
  | .level w s t rest, h, hc, bs, cfb, cqb => by
    obtain ⟨h1, h2, h3⟩ := toIParams_fst D rest (Shape.folded_level h).2
    have ih := toIParams_moves D seq rest (Shape.folded_level h).2 hc.2 (bs ∘ Nat.succ) cfb cqb
    have e : (toIParams D rest (Shape.folded_level h).2).1 +
        (toIParams D rest (Shape.folded_level h).2).2.1 = w.code := by
      have := h3 hc.2
      have := hc.1
      omega
    refine (iMoves_level seq (D w.folded (Shape.folded_level h).1) ⟨s, t⟩
      (toIParams D rest (Shape.folded_level h).2) h1 h2 e bs cfb cqb).trans ?_
    rw [ih]
    rfl

section Spec

variable (En : Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5)

/-- **The block-order spec has the moves of the shape.** On every path of the protocol spec of
    `ScheduleBits.W`, the moves with the bits of `ScheduleBits.checks` are
    `shapeMoves false s` with the bits of the configuration, in typed form. -/
theorem block_spec (cfg : Config) (s : Shape) (h : s.Folded 24) (hc : s.Chained)
    (path : Path (whirSpec (ScheduleBits.W En φ s h))) :
    moves oracleRoles (whirSpec (ScheduleBits.W En φ s h))
        (whirBits (ScheduleBits.W En φ s h) (schedBits cfg) (closeFoldBits cfg) cfg.finalPow)
        path =
      (shapeMoves false s (schedBits cfg) (closeFoldBits cfg) cfg.finalPow).map
        (Move.entry KoalaBear.Ext5) := by
  obtain ⟨hp, he⟩ := block_entries En (GenOrder.zirenP φ s h) (schedBits cfg)
    (closeFoldBits cfg) cfg.finalPow
  rw [whir_moves _ hp, he, toIParams_moves _ false s h hc]

/-- **The sequential spec has the moves of the shape.** The same for `Seq.W` and
    `shapeMoves true s`. -/
theorem seq_spec (cfg : Config) (s : Shape) (h : s.Folded 24) (hc : s.Chained)
    (path : Path (whirSpec (Seq.W En φ s h))) :
    moves oracleRoles (whirSpec (Seq.W En φ s h))
        (whirBits (Seq.W En φ s h) (schedBits cfg) (closeFoldBits cfg) cfg.finalPow) path =
      (shapeMoves true s (schedBits cfg) (closeFoldBits cfg) cfg.finalPow).map
        (Move.entry KoalaBear.Ext5) := by
  obtain ⟨hp, he⟩ := seq_entries En (GenOrder.zirenP φ s h) (schedBits cfg)
    (closeFoldBits cfg) cfg.finalPow
  rw [whir_moves _ hp, he, toIParams_moves _ true s h hc]

end Spec

/-! ## The layout of a loaded schedule -/

/-- **The map from moves to layout nodes.** Sizes that Ziren's events do not carry (the rows
    and the domain of a commitment, the domain of the positions) are dropped. A block of `s`
    points is `s` point nodes. -/
def Move.nodes : Move → List Layout.Node
  | .foldPre => [.foldPre]
  | .foldMsg => [.foldMsg]
  | .foldChal b => [.foldChal b]
  | .commit _ _ => [.commit]
  | .oodBlock s κ => List.replicate s (.oodChal κ)
  | .oodBlockAns s => List.replicate s .oodAns
  | .oodPoint κ => [.oodChal κ]
  | .oodAns => [.oodAns]
  | .positions t _ b => [.positions t b]
  | .seed => [.seed]
  | .final c => [.final (2 ^ c)]

/-- Folding rounds with their bits in execution order. -/
def flatRounds (bits : List ℕ) : List Move :=
  bits.flatMap fun b => [.foldPre, .foldMsg, .foldChal b]

/-- The moves of a shape, block order, with the proof-of-work bits taken in order from one
    list: one per folding round, then one for the positions of a level. The final positions
    have `cqb` bits. -/
def flatMoves : Shape → List ℕ → ℕ → List Move
  | .close w t, bits, cqb =>
    flatRounds (bits.take w.rows) ++ [.final w.code, .positions t w.folded cqb]
  | .level w s t rest, bits, cqb =>
    flatRounds (bits.take w.rows) ++ [.commit rest.word.rows rest.word.folded] ++
      oodMoves false s w.code ++ [.positions t w.folded ((bits.drop w.rows).headD 0), .seed] ++
      flatMoves rest (bits.drop (w.rows + 1)) cqb

/-- The bits of the slots of a shape, in the order of `Spec.Ziren.Whir.slots`. -/
def shapeSlots : Shape → List (List ℕ × ℕ) → List ℕ → List ℕ
  | .close w _, _, last => (List.range w.rows).map fun i => last[i]?.getD 0
  | .level w _ _ rest, c :: cs, last =>
    (List.range w.rows).map (fun i => c.1[i]?.getD 0) ++ [c.2] ++ shapeSlots rest cs last
  | .level _ _ _ _, [], _ => []

/-- **The moves of a configuration at a height**, computed from the configuration alone. -/
def cfgMoves (cfg : Config) (n : ℕ) : List Move :=
  flatMoves (Schedules.shapeOf cfg n)
    (shapeSlots (Schedules.shapeOf cfg n) cfg.widths.layers cfg.widths.last) cfg.finalPow

variable {E : Type}

theorem rounds_nodes : ∀ (ms : List (Message E)) (ws : List Work), ms.length = ws.length →
    (ms.zip ws).flatMap roundNodes = (flatRounds (ws.map Work.bits)).flatMap Move.nodes
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | m :: ms, w :: ws, h => by
    have ih := rounds_nodes ms ws (by simpa using h)
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_cons, flatRounds,
      List.flatMap_append] at ih ⊢
    rw [ih]
    rfl

theorem ood_nodes (κ : ℕ) (vs : List (E × List E)) (h : ∀ z ∈ vs, z.2.length = κ) :
    Layout.oodNodes vs = (oodMoves false vs.length κ).flatMap Move.nodes := by
  have hc : vs.map (fun v => Layout.Node.oodChal v.2.length) =
      List.replicate vs.length (Layout.Node.oodChal κ) := by
    rw [List.eq_replicate_iff]
    exact ⟨by simp, fun b hb => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      rw [h v hv]⟩
  have ha : vs.map (fun _ => Layout.Node.oodAns) = List.replicate vs.length Layout.Node.oodAns := by
    simp
  simp [Layout.oodNodes, oodMoves, hc, ha, Move.nodes]

theorem take_work (ms : List Work) (q : Work) (xs : List Work) (k : ℕ) (h : k = ms.length) :
    ((ms ++ ([q] ++ xs)).map Work.bits).take k = ms.map Work.bits := by
  subst h
  simp

theorem head_work (ms : List Work) (q : Work) (xs : List Work) (k : ℕ) (h : k = ms.length) :
    (((ms ++ ([q] ++ xs)).map Work.bits).drop k).headD 0 = q.bits := by
  subst h
  simp

theorem drop_work (ms : List Work) (q : Work) (xs : List Work) (k : ℕ) (h : k = ms.length) :
    ((ms ++ ([q] ++ xs)).map Work.bits).drop (k + 1) = xs.map Work.bits := by
  subst h
  have e : (ms.map Work.bits).length = ms.length := by simp
  rw [List.map_append, ← e, List.drop_append]
  simp

/-- The nodes of the levels and of the closing stage are the moves of the schedule's shape, with
    the bits of the grinding inputs in the order of `flatWork`. -/
theorem layers_nodes (tr : Schedule E) (wm : List Work) (cqb : ℕ)
    (hm : tr.messages.length = wm.length) (hpoly : tr.poly.length = 2 ^ tr.finalLog) :
    ∀ (ls : List (Layer E)) (ws : List WorkList) (rate : ℕ), ls.length = ws.length →
      (∀ p ∈ ls.zip ws, p.1.messages.length = p.2.messages.length) → Positioned tr ls rate →
      (ls.zip ws).flatMap levelNodes ++ ((tr.messages.zip wm).flatMap roundNodes ++
          [.final tr.poly.length, .positions tr.openings.indices.length cqb]) =
        (flatMoves (shape tr ls rate)
          ((ws.flatMap (fun l => l.messages ++ [l.queries]) ++ wm).map Work.bits)
          cqb).flatMap Move.nodes
  | [], [], rate, _, _, _ => by
    simp only [List.zip_nil_left, List.flatMap_nil, List.nil_append, shape, flatMoves,
      List.flatMap_append]
    rw [List.take_of_length_le (by simp [hm]), rounds_nodes _ _ hm, hpoly]
    rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | l :: ls, wl :: ws, rate, hlen, halign, hpos => by
    have hl : l.messages.length = wl.messages.length := halign (l, wl) (by simp)
    have ih := layers_nodes tr wm cqb hm hpoly ls ws l.nextRate (by simpa using hlen)
      (fun p hp => halign p (by simp [hp])) hpos.2.2
    have hood := ood_nodes _ l.ood hpos.2.1
    simp only [shape, Shape.word] at hood
    simp only [List.zip_cons_cons, List.flatMap_cons, levelNodes, shape, flatMoves, Shape.word,
      List.flatMap_append, List.append_assoc]
    rw [take_work _ _ _ _ hl, head_work _ _ _ _ hl, drop_work _ _ _ _ hl, ← ih,
      rounds_nodes _ _ hl, hood]
    rfl

theorem slots_bits (count : ℕ) (bits : List ℕ) :
    (messageSlots count bits).map slotBits = (List.range count).map fun i => bits[i]?.getD 0 := by
  simp [messageSlots, slotBits, Function.comp_def]

/-- The bits of the slots depend on the schedule only through its shape. -/
theorem slots_shape (tr : Schedule E) (last : List ℕ) :
    ∀ (ls : List (Layer E)) (cs : List (List ℕ × ℕ)) (rate : ℕ), ls.length = cs.length →
      (((ls.zip cs).flatMap fun p => messageSlots p.1.messages.length p.2.1 ++
          [PowSlot.query p.2.2]) ++ messageSlots tr.messages.length last).map slotBits =
        shapeSlots (shape tr ls rate) cs last
  | [], [], _, _ => by simp [shape, shapeSlots, slots_bits]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | l :: ls, c :: cs, rate, h => by
    have ih := slots_shape tr last ls cs l.nextRate (by simpa using h)
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_append, shape, shapeSlots,
      slots_bits, List.append_assoc] at ih ⊢
    rw [ih]
    simp [slotBits]

/-- **The layout of a loaded schedule is computed from its configuration.** For every schedule
    that the recursive verifier loads from `cfg` at height `n`, the nodes of a batch opening
    are the claims, `λ` with `batchPow` bits, and the moves `cfgMoves cfg n`. -/
theorem loaded_nodes {cfg : Config} {n : ℕ} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) (bs : List (List E)) :
    nodes bs tr w = [.claims bs.flatten.length, .batch cfg.batchPow] ++
      (cfgMoves cfg n).flatMap Move.nodes := by
  obtain ⟨hb, hcl, hbits⟩ := loaded_bits h
  obtain ⟨_, _, _, hpos, _⟩ := loaded_configShape h
  have hslots : (flatWork w).map Work.bits =
      shapeSlots (shape tr tr.layers tr.firstRate) cfg.widths.layers cfg.widths.last := by
    rw [hbits, ← slots_shape tr cfg.widths.last tr.layers cfg.widths.layers tr.firstRate h.work.1]
    rfl
  have hl := layers_nodes tr w.messages w.closing.bits h.work.2.1.2.2
    (by rw [h.poly, h.degree]) tr.layers w.layers tr.firstRate h.work.2.1.1 h.work.2.1.2.1 hpos
  rw [show (w.layers.flatMap (fun l => l.messages ++ [l.queries]) ++ w.messages) = flatWork w
    from rfl, hslots, Schedules.loaded_shape h, hcl] at hl
  rw [nodes, hb, cfgMoves, ← hl]
  simp [List.append_assoc, hcl]

/-! ## The generated configurations -/

open Generated Schedules

/-- The challenges of a list of moves with their bits, in order. -/
def challenges (ms : List Move) : List Layout.Node :=
  (ms.flatMap Move.nodes).filter fun nd => nd.bits.isSome

/-- The prover messages of a list of moves, in order. -/
def messages (ms : List Move) : List Layout.Node :=
  (ms.flatMap Move.nodes).filter fun nd => nd.bits.isNone

/-- The moves of a generated configuration: sequential and block order with the bits of the
    Fiat–Shamir claims. -/
def schedMoves (seq : Bool) (cfg : Config) (n : ℕ) : List Move :=
  shapeMoves seq (shapeOf cfg n) (schedBits cfg) (closeFoldBits cfg) cfg.finalPow

/-- The configuration agrees with the model: `cfgMoves` is the block order with the bits of
    the claims, and the sequential order of the analysis before Ziren PR #670 has the same
    challenges and the same messages. -/
def Agrees (cfg : Config) (n : ℕ) : Prop :=
  cfgMoves cfg n = schedMoves false cfg n ∧
    challenges (schedMoves true cfg n) = challenges (cfgMoves cfg n) ∧
    messages (schedMoves true cfg n) = messages (cfgMoves cfg n)

instance (cfg : Config) (n : ℕ) : Decidable (Agrees cfg n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

set_option maxRecDepth 100000 in
theorem core_moves : Agrees core coreHeight := by decide

set_option maxRecDepth 100000 in
theorem shrink_moves : Agrees shrink shrinkHeight := by decide

set_option maxRecDepth 100000 in
theorem compress_moves : Agrees compress compressHeight := by decide

/-! Negative cases. -/

/-- The moves of one configuration are not those of another. -/
example : cfgMoves core coreHeight ≠ schedMoves false shrink shrinkHeight := by decide

/-- With the bits of a level indexed by ArkLib's round and not reversed, the moves differ. -/
example : cfgMoves core coreHeight ≠ shapeMoves false (shapeOf core coreHeight)
    (fun i => (fun j => (core.rounds.getD i ⟨0, [], 0, 0, 0, 0⟩).foldPow.getD j 0,
      (core.rounds.getD i ⟨0, [], 0, 0, 0, 0⟩).queryPow))
    (closeFoldBits core) core.finalPow := by decide

/-- The sequential order is not the order of the layout. -/
example : (schedMoves true core coreHeight).flatMap Move.nodes ≠
    (cfgMoves core coreHeight).flatMap Move.nodes := by decide

end Composition.Ziren.Ark.SpecLayout
