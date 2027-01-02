module

public import Composition.Ziren.Ark.Grind.Core
public import Composition.Ziren.Ark.Grind.Shrink
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Transcript

/-!
# Transcript layout: Ziren's challenger order against ArkLib's node order, and `batchPow`

Ziren's challenger order is the extracted event list `Spec.Ziren.Whir.events`
(`Formal.whir_event_order`). ArkLib's WHIR protocol is a tree whose paths visit, per level, the
folding rounds (pre-challenge, message, challenge), the commitment, the out-of-domain stage, the
positions and the batching seed, and in the closing stage the folding rounds, the final message
and the positions (`Whir.levelSpec`, `Whir.closeSpec`, `Whir.foldRoundOf`).

`nodes bs tr w` lists nodes in ArkLib's stage order for the schedule `tr` and the grinding inputs
`w`, with two additions in front that ArkLib's WHIR protocol does not have: the claimed
evaluations and the batching challenge `λ`. `expand` is the explicit map from a node to Ziren's
events, with values erased (`tok`). `events_tok` proves that Ziren's event list is the
concatenation of the expansions. So both sides absorb the same messages and sample the same
challenges in the same order, under `expand`.

Every challenge node carries its proof-of-work bits (`Node.bits`): Ziren's bits where it
grinds, and 0 at the fold pre-challenge, the out-of-domain points and the batching seed.
`assign_bits` and `loaded_batch_bits` tie these to the generated configuration: the batch node
has `batchPow` bits, the final positions `finalPow`, and the folding and query nodes the widths
that `Assigned` reads from `Config.widths`.

`batch_good` is the per-node bound for `λ`: the fraction `(l + 2^n·l)/|F|` of exceptional `λ`
(`Soundness.interleaved_lambda_count`) times the pass probability `2^-batchPow` is at most
`2^-128`, for core and shrink and a bounded number of stripes.

The out-of-domain stage here is the block order of the pinned Ziren (PR #670): all points of a
level are drawn, then all answers are absorbed, which is ArkLib's `OodMode.block` of the
verified model of `Interleaved.lean`. See `docs/pcs-soundness.md` section 13.11.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged Composition.Ziren.Ark.NodeBound
open scoped ENNReal

namespace Composition.Ziren.Ark.Layout

/-- A transcript event with its value erased. -/
inductive Tok where
  /-- A field element absorbed from the prover. -/
  | msg
  /-- A Merkle root absorbed from the prover. -/
  | commit
  /-- A field element sampled as a challenge. -/
  | chal
  /-- Sampled output that is discarded. -/
  | skip
  /-- A proof-of-work check with the given bits. -/
  | pow (bits : ℕ)
  /-- One sampled query index. -/
  | index
  deriving DecidableEq, Repr

variable {E : Type}

/-- Erase the value of an event. -/
def tok : Event E → Tok
  | .absorb _ => .msg
  | .root _ => .commit
  | .draw _ => .chal
  | .discard => .skip
  | .work w => .pow w.bits
  | .bits _ => .index

/-- A node of the protocol in ArkLib's stage order. -/
inductive Node where
  /-- The claimed evaluations, sent before `λ`. Not part of ArkLib's WHIR protocol. -/
  | claims (count : ℕ)
  /-- The batching challenge `λ` with its grinding bits. Not part of ArkLib's WHIR protocol. -/
  | batch (bits : ℕ)
  /-- The pre-challenge of a scalar folding round. ArkLib has it; Ziren has no event for it. -/
  | foldPre
  /-- The message of a folding round. -/
  | foldMsg
  /-- The challenge of a folding round. -/
  | foldChal (bits : ℕ)
  /-- The next committed word. -/
  | commit
  /-- One out-of-domain point with the given number of coordinates. -/
  | oodChal (coords : ℕ)
  /-- The answer to one out-of-domain point. -/
  | oodAns
  /-- The `t` query positions. -/
  | positions (t bits : ℕ)
  /-- The batching seed `ρ` of a level. -/
  | seed
  /-- The final message with the given number of entries. -/
  | final (len : ℕ)
  deriving DecidableEq, Repr

/-- The proof-of-work bits of a challenge node, and `none` for a prover message. -/
def Node.bits : Node → Option ℕ
  | .batch b | .foldChal b | .positions _ b => some b
  | .foldPre | .oodChal _ | .seed => some 0
  | .claims _ | .foldMsg | .commit | .oodAns | .final _ => none

/-- **The map from nodes to Ziren's events.** A proof-of-work check precedes the challenge it
    protects. Ziren sends three coefficients per folding round and draws one index per query. -/
def expand : Node → List Tok
  | .claims c => List.replicate c .msg
  | .batch b => [.pow b, .chal, .skip]
  | .foldPre => []
  | .foldMsg => [.msg, .msg, .msg]
  | .foldChal b => [.pow b, .chal]
  | .commit => [.commit]
  | .oodChal c => List.replicate c .chal
  | .oodAns => [.msg]
  | .positions t b => .pow b :: List.replicate t .index
  | .seed => [.chal]
  | .final len => List.replicate len .msg

/-- A folding round: pre-challenge, message, challenge. -/
def roundNodes (p : Message E × Work) : List Node := [.foldPre, .foldMsg, .foldChal p.2.bits]

/-- The out-of-domain stage of a level: all points, then all answers (block order). -/
def oodNodes (vs : List (E × List E)) : List Node :=
  vs.map (fun v => .oodChal v.2.length) ++ vs.map (fun _ => .oodAns)

/-- A level: folding rounds, commitment, the out-of-domain points and then their answers,
    positions, seed. -/
def levelNodes (p : Layer E × WorkList) : List Node :=
  (p.1.messages.zip p.2.messages).flatMap roundNodes ++ [.commit] ++ oodNodes p.1.ood ++
    [.positions p.1.openings.indices.length p.2.queries.bits, .seed]

/-- The nodes of a batch opening: claims and `λ`, the levels, and the closing stage. -/
def nodes (bs : List (List E)) (tr : Schedule E) (w : Parameters) : List Node :=
  [.claims bs.flatten.length, .batch w.batch.bits] ++
    (tr.layers.zip w.layers).flatMap levelNodes ++
    (tr.messages.zip w.messages).flatMap roundNodes ++
    [.final tr.poly.length, .positions tr.openings.indices.length w.closing.bits]

theorem absorb_tok (xs : List E) :
    (xs.map Event.absorb).map tok = List.replicate xs.length Tok.msg := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tok, List.replicate_succ, ih]

theorem draw_tok (xs : List E) :
    (xs.map Event.draw).map tok = List.replicate xs.length Tok.chal := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tok, List.replicate_succ, ih]

theorem bits_tok (xs : List (List Bool)) :
    (xs.map (Event.bits (E := E))).map tok = List.replicate xs.length Tok.index := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tok, List.replicate_succ, ih]

theorem rounds_tok (ps : List (Message E × Work)) :
    (ps.flatMap messageEvents).map tok = (ps.flatMap roundNodes).flatMap expand := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.map_append, List.flatMap_append, ih]
    simp [messageEvents, roundNodes, expand, tok]

theorem ood_draw_tok (vs : List (E × List E)) :
    (vs.flatMap fun v => v.2.map Event.draw).map tok =
      (vs.map fun v => Node.oodChal v.2.length).flatMap expand := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, List.flatMap_append, ih,
      draw_tok]
    simp [expand]

theorem ood_absorb_tok (vs : List (E × List E)) :
    (vs.map fun v => Event.absorb v.1).map tok =
      (vs.map fun _ => Node.oodAns).flatMap expand := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [expand, tok]

theorem ood_tok (vs : List (E × List E)) :
    (vs.flatMap (fun v => v.2.map Event.draw) ++ vs.map (fun v => Event.absorb v.1)).map tok =
      (oodNodes vs).flatMap expand := by
  rw [List.map_append, oodNodes, List.flatMap_append, ood_draw_tok, ood_absorb_tok]

theorem level_tok (p : Layer E × WorkList) :
    (layerEvents p).map tok = (levelNodes p).flatMap expand := by
  have hood := ood_tok p.1.ood
  simp only [List.map_append, List.flatMap_append] at hood
  simp only [layerEvents, levelNodes, List.map_append, List.flatMap_append, rounds_tok, bits_tok,
    List.append_assoc]
  rw [← List.append_assoc (List.map tok (List.flatMap _ _)), hood]
  simp [expand, tok]

theorem levels_tok (ps : List (Layer E × WorkList)) :
    (ps.flatMap layerEvents).map tok = (ps.flatMap levelNodes).flatMap expand := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.flatMap_cons, List.map_append, List.flatMap_append, ih, level_tok]

/-- **Layout correspondence.** Ziren's event list, with values erased, is the concatenation of the
    expansions of the nodes in ArkLib's stage order. -/
theorem events_tok (bs : List (List E)) (tr : Schedule E) (w : Parameters) :
    (events bs tr w).map tok = (nodes bs tr w).flatMap expand := by
  simp only [events, nodes, List.map_append, List.flatMap_append, levels_tok, rounds_tok,
    absorb_tok, bits_tok]
  simp [expand, tok]

/-- The proof-of-work bits of the challenge nodes, in order. -/
def challengeBits (ns : List Node) : List ℕ := ns.filterMap Node.bits

/-- The bits of a slot of the flat grinding array. -/
def slotBits : PowSlot → ℕ
  | .message b => b.getD 0
  | .query b => b

/-- The grinding inputs assigned from the flat array have the bits of their slots. -/
theorem assign_bits : ∀ (ss : List PowSlot) (tape : List Base) (ws : List Work),
    assignWork ss tape = some ws → ws.map Work.bits = ss.map slotBits
  | [], _, ws, h => by
    simp only [assignWork, Option.some.injEq] at h
    subst h
    rfl
  | _ :: _, [], _, h => by simp [assignWork] at h
  | slot :: rest, x :: xs, ws, h => by
    simp only [assignWork, Option.map_eq_some_iff] at h
    obtain ⟨ws', hws', rfl⟩ := h
    have ih := assign_bits rest xs ws' hws'
    cases slot <;> simp [slotBits, ih]

/-- **The grinding bits come from the configuration.** For a loaded schedule the `λ` node has
    `batchPow` bits, the final positions have `finalPow` bits, and the folding and query inputs
    have the bits of the slots of `Config.widths`. -/
theorem loaded_bits {cfg : Config} {n : ℕ} {p : ProofData E} {tr : Schedule E} {w : Parameters}
    (h : Loaded cfg n p tr w) :
    w.batch.bits = cfg.batchPow ∧ w.closing.bits = cfg.finalPow ∧
      (flatWork w).map Work.bits = (slots tr cfg.widths).map slotBits :=
  ⟨by rw [h.batch], by rw [h.closing], assign_bits _ _ _ h.work.2.2⟩

/-- The first two nodes of a loaded schedule: the claims, then `λ` with `batchPow` bits. -/
theorem loaded_batch_node {cfg : Config} {n : ℕ} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) (bs : List (List E)) :
    (nodes bs tr w).take 2 = [.claims bs.flatten.length, .batch cfg.batchPow] := by
  simp [nodes, (loaded_bits h).1]

/-- The fraction of exceptional `λ` for `l + 1` stripes on `2 ^ n` positions. -/
noncomputable def lambdaError (n l : ℕ) : ℝ≥0∞ :=
  ((l + 2 ^ n * l : ℕ) : ℝ≥0∞) / Fintype.card KoalaBear.Ext5

theorem good_of_nat (a c b : ℕ) (hc : 0 < c) (h : a * 2 ^ 128 ≤ c * 2 ^ b) :
    Good ((a : ℝ≥0∞) / c) b := by
  unfold Good
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have h' : (a : ℝ≥0∞) * 2 ^ 128 ≤ c * 2 ^ b := by exact_mod_cast h
  rw [ENNReal.le_inv_iff_mul_le]
  calc (a : ℝ≥0∞) / c * ((2 : ℝ≥0∞) ^ b)⁻¹ * 2 ^ 128 = (a * 2 ^ 128) / (c * 2 ^ b) := by
        rw [div_eq_mul_inv, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl hc0) (Or.inl (ENNReal.natCast_ne_top c))]
        ring
    _ ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using h')

theorem card_ext5 : Fintype.card KoalaBear.Ext5 = KoalaBear.fieldSize ^ 5 := by simp

/-- The `λ` node meets the target when `(l + 2^n·l)·2^128 ≤ |F|·2^b`. -/
theorem lambda_good (n l b : ℕ)
    (h : (l + 2 ^ n * l) * 2 ^ 128 ≤ KoalaBear.fieldSize ^ 5 * 2 ^ b) :
    Good (lambdaError n l) b :=
  good_of_nat _ _ _ Fintype.card_pos (card_ext5 ▸ h)

/-- **The `λ` node of the core schedule meets the target**: with at most `2^21 + 1` stripes,
    `(l + 2^19·l)/|F| · 2^-batchPow ≤ 2^-128`, where `batchPow = 14`. -/
theorem core_batch_good (l : ℕ) (hl : l ≤ 2 ^ 21) :
    Good (lambdaError 19 l) Generated.core.batchPow := by
  refine lambda_good 19 l 14 ?_
  calc (l + 2 ^ 19 * l) * 2 ^ 128 ≤ (2 ^ 21 + 2 ^ 19 * 2 ^ 21) * 2 ^ 128 := by gcongr
    _ ≤ KoalaBear.fieldSize ^ 5 * 2 ^ 14 := by
      simp only [KoalaBear.fieldSize]; norm_num

/-- **The `λ` node of the shrink schedule meets the target**: with at most `2^20 + 1` stripes,
    `(l + 2^20·l)/|F| · 2^-batchPow ≤ 2^-128`, where `batchPow = 14`. -/
theorem shrink_batch_good (l : ℕ) (hl : l ≤ 2 ^ 20) :
    Good (lambdaError 20 l) Generated.shrink.batchPow := by
  refine lambda_good 20 l 14 ?_
  calc (l + 2 ^ 20 * l) * 2 ^ 128 ≤ (2 ^ 20 + 2 ^ 20 * 2 ^ 20) * 2 ^ 128 := by gcongr
    _ ≤ KoalaBear.fieldSize ^ 5 * 2 ^ 14 := by
      simp only [KoalaBear.fieldSize]; norm_num

end Composition.Ziren.Ark.Layout
