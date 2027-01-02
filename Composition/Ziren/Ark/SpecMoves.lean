module

public import Composition.Ziren.Ark.Seq

/-!
# The moves of ArkLib's WHIR protocol spec, read off its paths

`Layout.nodes` was written from ArkLib's stage definitions. This file derives the node order
from the protocol tree itself.

`moves roles p bits path` walks a path of a protocol tree and lists, for every node it meets,
the position of the node (for an oracle protocol: `OraclePos.message X`, `OraclePos.oracle X I`
or `OraclePos.challenge C`, so the type of the move is part of the entry) and, at a challenge
node, the value of `bits` there. A prover message has no bits.

`whir_moves` computes this list for `Whir.whirSpec W` with the bits `NodeBound.whirBits`, for
every `W` whose levels are ordinary levels without a reply stage and whose closing stage has
the direct check and no tail (`Plain`). The list does not depend on the path: the move types of
WHIR do not depend on earlier prover messages. It is the concatenation of `levelList` per level
and `closeList`, whose entries are stated with ArkLib's own types.
-/

@[expose] public section

open Whir Whir.ACFY24 Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor
  FreeM Interaction.TwoParty.Lens Composition.Ziren.Ark.NodeBound

namespace Composition.Ziren.Ark.SpecMoves

section Generic

variable {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- The moves along a path: the position of each node and, at a challenge node, its bits. -/
def moves : (p : FreeM P Unit) → (ChallengeNode roles p → ℕ) → Path p → List (P.A × Option ℕ)
  | .pure _, _, _ => []
  | .liftBind a next, bits, ⟨b, path⟩ =>
    (a, match h : owner roles a with
        | .receiver => some (bits ⟨.inl ⟨⟩, h⟩)
        | .sender => none) ::
      moves (next b) (fun c => bits ⟨.inr ⟨b, c.val⟩, c.property⟩) path

/-- The moves of an appended protocol with combined bits are the moves of the two parts. -/
theorem moves_append : (p₁ : FreeM P Unit) → (p₂ : Path p₁ → FreeM P Unit) →
    (b₁ : ChallengeNode roles p₁ → ℕ) →
    (b₂ : (path : Path p₁) → ChallengeNode roles (p₂ path) → ℕ) →
    (path : Path (p₁.append p₂)) →
    moves roles (p₁.append p₂) (combineDraw (m := fun _ => ℕ) roles p₁ p₂ b₁ b₂) path =
      moves roles p₁ b₁ (Path.split p₁ p₂ path).1 ++
        moves roles (p₂ (Path.split p₁ p₂ path).1) (b₂ _) (Path.split p₁ p₂ path).2
  | .pure _, _, _, _, _ => rfl
  | .liftBind _ next, p₂, b₁, b₂, ⟨b, path⟩ =>
    congrArg (List.cons _) (moves_append (next b) (fun path' => p₂ ⟨b, path'⟩)
      (fun c => b₁ ⟨.inr ⟨b, c.val⟩, c.property⟩) (fun path' => b₂ ⟨b, path'⟩) path)

/-- The same with one value of the bits at every node. -/
theorem moves_append_bit (x : ℕ) : (p₁ : FreeM P Unit) → (p₂ : Path p₁ → FreeM P Unit) →
    (path : Path (p₁.append p₂)) →
    moves roles (p₁.append p₂) (fun _ => x) path =
      moves roles p₁ (fun _ => x) (Path.split p₁ p₂ path).1 ++
        moves roles (p₂ (Path.split p₁ p₂ path).1) (fun _ => x) (Path.split p₁ p₂ path).2
  | .pure _, _, _ => rfl
  | .liftBind _ next, p₂, ⟨b, path⟩ =>
    congrArg (List.cons _) (moves_append_bit x (next b) (fun path' => p₂ ⟨b, path'⟩) path)

variable {roles}

/-- If the moves of both parts do not depend on the path, neither do those of the whole. -/
theorem moves_append_const {p₁ : FreeM P Unit} {p₂ : Path p₁ → FreeM P Unit}
    {b₁ : ChallengeNode roles p₁ → ℕ} {b₂ : (path : Path p₁) → ChallengeNode roles (p₂ path) → ℕ}
    {l₁ l₂ : List (P.A × Option ℕ)} (h₁ : ∀ path, moves roles p₁ b₁ path = l₁)
    (h₂ : ∀ path₁ path, moves roles (p₂ path₁) (b₂ path₁) path = l₂)
    (path : Path (p₁.append p₂)) :
    moves roles (p₁.append p₂) (combineDraw (m := fun _ => ℕ) roles p₁ p₂ b₁ b₂) path =
      l₁ ++ l₂ := by
  rw [moves_append, h₁, h₂]

theorem moves_append_bit_const {x : ℕ} {p₁ : FreeM P Unit} {p₂ : Path p₁ → FreeM P Unit}
    {l₁ l₂ : List (P.A × Option ℕ)} (h₁ : ∀ path, moves roles p₁ (fun _ => x) path = l₁)
    (h₂ : ∀ path₁ path, moves roles (p₂ path₁) (fun _ => x) path = l₂)
    (path : Path (p₁.append p₂)) :
    moves roles (p₁.append p₂) (fun _ => x) path = l₁ ++ l₂ := by
  rw [moves_append_bit, h₁, h₂]

/-- The rounds `l (n - 1), …, l 0` of a loop that counts down. -/
def downList.{u} {α : Type u} (l : ℕ → List α) : ℕ → List α
  | 0 => []
  | n + 1 => l n ++ downList l n

theorem downList_map.{u, v} {α : Type u} {β : Type v} (f : α → β) (l : ℕ → List α) (n : ℕ) :
    (downList l n).map f = downList (fun j => (l j).map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [downList, List.map_append, ih, downList]

/-- The moves of a loop that counts down: those of round `n - 1`, …, round `0`, then the tail. -/
theorem moves_repeatDown {p : ℕ → FreeM P Unit} (l : ℕ → List (P.A × Option ℕ))
    (lq : List (P.A × Option ℕ)) : (n : ℕ) → (q : FreeM P Unit) →
    (f : (k : Fin n) → ChallengeNode roles (p k) → ℕ) → (g : ChallengeNode roles q → ℕ) →
    (∀ (k : Fin n) path, moves roles (p k) (f k) path = l k) →
    (∀ path, moves roles q g path = lq) →
    ∀ path, moves roles (repeatDownProtocolSpec p n q)
      (repeatDownNodes (M := fun _ => ℕ) n q f g) path = downList l n ++ lq
  | 0, _, _, _, _, hg, path => hg path
  | n + 1, q, f, g, hf, hg, path => by
    unfold repeatDownNodes
    rw [downList, List.append_assoc]
    exact moves_append_const (hf (Fin.last n))
      (fun _ => moves_repeatDown l lq n q (fun k => f k.castSucc) g (fun k => hf k.castSucc) hg)
      path

/-- The moves of a loop that counts up, with one value of the bits: `n` rounds, then the tail. -/
theorem moves_repeat_bit {x : ℕ} {p : ℕ → FreeM P Unit} (l : List (P.A × Option ℕ)) :
    (n : ℕ) → (q : FreeM P Unit) → (lq : List (P.A × Option ℕ)) →
    (∀ k path, moves roles (p k) (fun _ => x) path = l) →
    (∀ path, moves roles q (fun _ => x) path = lq) →
    ∀ path, moves roles (repeatProtocolSpec p n q) (fun _ => x) path =
      (List.replicate n l).flatten ++ lq
  | 0, _, _, _, hq, path => by simpa using hq path
  | n + 1, q, lq, hp, hq, path => by
    have h := moves_repeat_bit l n (FreeM.append (p n) fun _ => q) (l ++ lq) hp
      (moves_append_bit_const (hp n) fun _ => hq) path
    exact h.trans (by simp [List.replicate_succ'])

end Generic

section Whir

variable {F : Type} [Field F]

/-- An entry of the move list of an oracle protocol. -/
abbrev Entry : Type 1 := OraclePoly.A × Option ℕ

/-- A folding round: the pre-challenge with 0 bits, the round message, the challenge with `b`
    bits. -/
def roundList {ι : Type} {c : ℕ} (R : FoldingRound F ι c) (b : ℕ) : List Entry :=
  [(OraclePos.challenge R.PreChal, some 0), (OraclePos.message R.Msg, none),
    (OraclePos.challenge R.Chal, some b)]

theorem loop_moves {ι : Type} {c : ℕ} (R : FoldingRound F ι c) (k : ℕ) (fb : ℕ → ℕ)
    (path : Path (foldLoopSpec R k)) :
    moves oracleRoles (foldLoopSpec R k) (loopBits R k fb) path =
      downList (fun j => roundList R (fb j)) k := by
  have h := moves_repeatDown (roles := oracleRoles) (p := fun _ => foldRoundSpec R)
    (fun j => roundList R (fb j)) [] k OracleProtocolSpec.done
    (fun j nd => if nd.val matches .inl _ then 0 else fb j) (fun _ => 0)
    (fun _ _ => rfl) (fun _ => rfl) path
  rw [List.append_nil] at h
  exact h

/-- The out-of-domain stage: nothing, one block of `s` points and then `s` answers, or `s` times
    a point and its answer. Every challenge has 0 bits. -/
def oodList (F Chal : Type) (len : ℕ) : OodMode → List Entry
  | .none => []
  | .block s => [(OraclePos.challenge (Fin s → Chal), some 0),
      (OraclePos.message (Fin s → Fin len → F), none)]
  | .seq s => (List.replicate s [((OraclePos.challenge Chal : OraclePoly.A), some 0),
      (OraclePos.message (Fin len → F), none)]).flatten

theorem ood_moves (F Chal : Type) (len : ℕ) : (mode : OodMode) →
    ∀ path, moves oracleRoles (oodStageSpec F Chal len mode) (fun _ => 0) path =
      oodList F Chal len mode
  | .none, _ => rfl
  | .block _, _ => rfl
  | .seq s, path => by
    have h := moves_append_bit_const (roles := oracleRoles) (x := 0)
      (p₁ := oodSeqSpec F Chal s len) (p₂ := fun _ => OracleProtocolSpec.done)
      (moves_repeat_bit (roles := oracleRoles) (p := fun _ => oodStepSpec F Chal len)
        [((OraclePos.challenge Chal : OraclePoly.A), some 0),
          (OraclePos.message (Fin len → F), none)] s OracleProtocolSpec.done []
        (fun _ _ => rfl) (fun _ => rfl))
      (l₂ := []) (fun _ _ => rfl) path
    exact h.trans (by simp [oodList])

/-- The moves of a level: the folding rounds, the commitment, the out-of-domain stage, the
    positions with `qb` bits and the batching seed with 0 bits. -/
def levelList {ι : Type} {c : ℕ} (R : FoldingRound F ι c) (k : ℕ) (ι' : Type) (k' : ℕ)
    (OodChal : Type) (len : ℕ) (mode : OodMode) (PosChal BatchChal : Type) (fb : ℕ → ℕ)
    (qb : ℕ) : List Entry :=
  downList (fun j => roundList R (fb j)) k ++
    (([(OraclePos.oracle (ι' → Fin (2 ^ k') → F) (wordInterface F ι' k'), none)] : List Entry) ++
      (oodList F OodChal len mode ++
        (([(OraclePos.challenge PosChal, some qb)] : List Entry) ++
          ([(OraclePos.challenge BatchChal, some 0)] : List Entry))))

theorem commit_moves (F ι' : Type) (k' : ℕ) (path : Path (commitSpec F ι' k')) :
    moves oracleRoles (commitSpec F ι' k') (fun _ => 0) path =
      [(OraclePos.oracle (ι' → Fin (2 ^ k') → F) (wordInterface F ι' k'), none)] := rfl

theorem positions_moves (C : Type) (qb : ℕ) (path : Path (positionsSpec C)) :
    moves oracleRoles (positionsSpec C) (fun _ => qb) path =
      [(OraclePos.challenge C, some qb)] := rfl

theorem done_moves (path : Path OracleProtocolSpec.done) :
    moves oracleRoles OracleProtocolSpec.done (fun _ => 0) path = [] := rfl

omit [Field F] in
theorem level_tail (BatchChal : Type) : (mode : ReplyMode) → mode = .none →
    ∀ path, moves oracleRoles (FreeM.append (replyStageSpec F mode) fun _ =>
        FreeM.append readSpec fun _ => batchStageSpec BatchChal) (fun _ => 0) path =
      [(OraclePos.challenge BatchChal, some 0)]
  | _, rfl, _ => rfl

theorem level_moves [DecidableEq F] {ι ι' : Type} [Fintype ι] [DecidableEq ι] {k k' c' : ℕ}
    {C₀ : EvaluableCode F (k' + c') ι} {C' : EvaluableCode F c' ι'}
    (L : LevelSpec F k k' C₀ C') (hr : L.replyMode = .none) (fb : ℕ → ℕ) (qb : ℕ)
    (path : Path (Whir.levelSpec L)) :
    moves oracleRoles (Whir.levelSpec L) (levelBits L fb qb) path =
      levelList L.R k ι' k' L.OodChal L.oodIdx.length L.oodMode L.PosChal L.BatchChal fb qb := by
  unfold levelBits levelList
  exact moves_append_const (loop_moves L.R k fb) (fun _ =>
    moves_append_const (commit_moves F ι' k') (fun _ =>
    moves_append_const (ood_moves F L.OodChal L.oodIdx.length L.oodMode) (fun _ =>
    moves_append_const (positions_moves L.PosChal qb)
      (fun _ => level_tail L.BatchChal L.replyMode hr)))) path

/-- The moves of the closing stage: the folding rounds, the final message and the positions
    with `qb` bits. -/
def closeList [DecidableEq F] {ι : Type} {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) (fb : ℕ → ℕ) (qb : ℕ) : List Entry :=
  ([] : List Entry) ++ (downList (fun j => roundList S.R (fb j)) k ++
    (([(OraclePos.message (Fin (2 ^ n + S.ℓ) → F), none)] : List Entry) ++
      (([(OraclePos.challenge S.PosChal, some qb)] : List Entry) ++ ([] : List Entry))))

theorem closeMessage_moves [DecidableEq F] {ι : Type} {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) (path : Path (closeMessageSpec S)) :
    moves oracleRoles (closeMessageSpec S) (fun _ => 0) path =
      [(OraclePos.message (Fin (2 ^ n + S.ℓ) → F), none)] := rfl

theorem close_tail [DecidableEq F] {c : ℕ} : (cm : CheckMode F) → (tm : TailMode F c) →
    cm = .direct → tm = .none →
    ∀ path, moves oracleRoles (FreeM.append readSpec fun _ =>
        FreeM.append (closeCheckSpec cm) fun _ =>
        FreeM.append OracleProtocolSpec.done fun _ => tailSpec tm) (fun _ => 0) path = []
  | _, _, rfl, rfl, _ => rfl

theorem close_moves [DecidableEq F] {ι : Type} [Fintype ι] {k n : ℕ} {C : EvaluableCode F n ι}
    (S : CloseSpec F k C) (hc : S.checkMode = .direct) (ht : S.tailMode = .none)
    (fb : ℕ → ℕ) (qb : ℕ) (path : Path (closeSpec S)) :
    moves oracleRoles (closeSpec S) (closeBits S fb qb) path = closeList S fb qb := by
  unfold closeBits closeList
  exact moves_append_const done_moves (fun _ =>
    moves_append_const (loop_moves S.R k fb) (fun _ =>
    moves_append_const (closeMessage_moves S) (fun _ =>
    moves_append_const (positions_moves S.PosChal qb)
      (fun _ => close_tail S.checkMode S.tailMode hc ht)))) path

variable [DecidableEq F]

/-- Every level is an ordinary level without a reply stage. -/
def PlainLevels {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → Prop
  | .nil _ => True
  | .cons L rest => L.replyMode = .none ∧ PlainLevels rest
  | .overflow _ _ => False

/-- The moves of the levels, level `i` with the bits `bs i`. -/
def levelsList {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} : Levels F D k C Df kf Cf → LevelBitsSeq → List Entry
  | .nil _, _ => []
  | @Levels.cons _ _ _ D' _ k k' _ _ _ _ _ _ L rest, bs =>
    levelList L.R k D'.carrier k' L.OodChal L.oodIdx.length L.oodMode L.PosChal L.BatchChal
      (bs 0).1 (bs 0).2 ++ levelsList rest (bs ∘ Nat.succ)
  | .overflow _ _, _ => []

theorem levels_moves {D Df : FinDomain} {k kf n nf : ℕ} {C : EvaluableCode F n D.carrier}
    {Cf : EvaluableCode F nf Df.carrier} :
    (Ls : Levels F D k C Df kf Cf) → PlainLevels Ls → (bs : LevelBitsSeq) →
    ∀ path, moves oracleRoles (whirLevelsSpec Ls) (levelsBits Ls bs) path = levelsList Ls bs
  | .nil _, _, _, _ => rfl
  | .cons L rest, h, bs, path => by
    unfold levelsBits levelsList
    exact moves_append_const (level_moves L h.1 _ _)
      (fun _ => levels_moves rest h.2 (bs ∘ Nat.succ)) path
  | .overflow _ _, h, _, _ => h.elim

/-- The levels are ordinary without a reply stage, and the closing stage checks directly and has
    no tail. -/
def Plain {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier} (W : WhirSpec F D k C) :
    Prop :=
  PlainLevels W.levels ∧ W.close.checkMode = .direct ∧ W.close.tailMode = .none

/-- **The moves of ArkLib's WHIR protocol spec.** On every path of `whirSpec W` the moves, with
    the bits `whirBits W bs cfb cqb` at the challenges, are the moves of the levels followed by
    those of the closing stage. -/
theorem whir_moves {D : FinDomain} {k n : ℕ} {C : EvaluableCode F n D.carrier}
    (W : WhirSpec F D k C) (h : Plain W) (bs : LevelBitsSeq) (cfb : ℕ → ℕ) (cqb : ℕ)
    (path : Path (whirSpec W)) :
    moves oracleRoles (whirSpec W) (whirBits W bs cfb cqb) path =
      levelsList W.levels bs ++ closeList W.close cfb cqb := by
  unfold whirBits
  exact moves_append_const (levels_moves W.levels h.1 bs)
    (fun _ => close_moves W.close h.2.1 h.2.2 cfb cqb) path

end Whir

end Composition.Ziren.Ark.SpecMoves
