module

public import Composition.Ziren.Ark.Interleaved

/-!
# ArkLib's WHIR verifier on a transcript, for the interleaved instance

`oracleVerifier_verifyWith_eq` reduces ArkLib's oracle verifier to the list of checks of
`Choreo.eval`. This file computes that list for `whirSpec' En P`.

* `eval_levelStep`: on a transcript, one level makes the checks "history length" and
  "batch arity" and outputs the power-batched combination of `levelClaims`: the folded claim, the
  out-of-domain claims and the read claims, in that order. Both checks hold on every transcript
  (`levelStep_checks`): the history has the `k` challenges of the folding loop, and the level has
  `1 + s + t` claims.
* `eval_closeStage`: the closing stage makes the checks "history length", "final claims" and
  "direct sum". The first holds on every transcript. "final claims" says that every read claim
  holds on the final message, and "direct sum" that the folded claim does (`closeStage_checks`).

A transcript is given in appended form. Every transcript has that form
(`Generic.Transcript.append_split`).
-/

@[expose] public section

open Whir Whir.ACFY24 Interactive Interactive.Choreo Interaction PFunctor

namespace Composition.Ziren.Ark.Eval

/-- `eval` of a bind on an appended transcript, from the value of the first script. -/
theorem eval_bind_of {c : Choreo.OracleScope} {Mid Out : OracleBundle}
    {P Q R StmtMid StmtOut : Type} {p₁ p₂ : OracleProtocolSpec}
    {s₁ : Choreo .oracle c Mid P Q StmtMid p₁}
    {s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂}
    {d : c.bundle.Data} {tr₁ : OracleTranscript p₁} {tr₂ : OracleTranscript p₂}
    {cs : List Choreo.VerifierCheck} {x : StmtMid} {d' : Mid.Data}
    (h : s₁.eval d tr₁ = (cs, x, d')) :
    (s₁.bind s₂).eval d (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) =
      (cs ++ ((s₂ x).eval d' tr₂).1, ((s₂ x).eval d' tr₂).2) := by
  rw [Choreo.eval_bind, h]

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Stages in front of a continuation -/

section Stages
variable {Out : OracleBundle} {R' StmtOut : Type} {p₂ : OracleProtocolSpec}

omit [DecidableEq F] in
theorem eval_commit_bind {St : Type} {B : OracleBundle} {ι' : Type} {c' : ℕ}
    (C' : EvaluableCode F c' ι') (k' : ℕ) (x : St)
    (s₂ : St → Choreo .oracle (.base (B.sum (wordSlot F ι' k').bundle)) Out
      (Fin (2 ^ (k' + c')) → F) R' StmtOut p₂)
    (o : B.Data) (w : ι' → Fin (2 ^ k') → F) (tr₂ : OracleTranscript p₂) :
    ((commit (B := B) C' k' x).bind s₂).eval o
        (Generic.Transcript.append (commitSpec F ι' k') (fun _ => p₂) ⟨w, ⟨⟩⟩ tr₂) =
      (s₂ x).eval (o, w) tr₂ :=
  (eval_bind_of (eval_commit C' k' x o w)).trans (by simp)

omit [DecidableEq F] in
theorem eval_oodBlockStage_bind {B : OracleBundle} {ι : Type} {c : ℕ} {R : FoldingRound F ι c}
    {Chal Idx : Type} (P : OutOfDomainSample F c Chal Idx) (idx : List Idx) (s : ℕ)
    (fs : FoldStmt R c)
    (s₂ : ReadStmt R → Choreo .oracle (.base B) Out (Fin (2 ^ c) → F) R' StmtOut p₂)
    (o : B.Data) (z : Fin s → Chal) (ans : Fin s → Fin idx.length → F)
    (tr₂ : OracleTranscript p₂) :
    ((oodStage (B := B) P idx (.block s) fs).bind s₂).eval o
        (Generic.Transcript.append (oodStageSpec F Chal idx.length (.block s)) (fun _ => p₂)
          ⟨z, ans, ⟨⟩⟩ tr₂) =
      (s₂ ⟨fs.history, [], none, [fs.claim] ++ oodBlockClaims P s idx z ans⟩).eval o tr₂ :=
  (eval_bind_of (cs := []) (x := ReadStmt.mk fs.history [] none
    ([fs.claim] ++ oodBlockClaims P s idx z ans)) (d' := o) rfl).trans (by simp)

theorem eval_positions_bind {St : Type} {B : OracleBundle} {W : Type} {ι C : Type}
    {S : PositionSampler ι C} (O : PositionOrder S) (x : St)
    (s₂ : St × List ι → Choreo .oracle (.base B) Out W R' StmtOut p₂)
    (o : B.Data) (ch : C) (tr₂ : OracleTranscript p₂) :
    ((positions (B := B) (W := W) O x).bind s₂).eval o
        (Generic.Transcript.append (positionsSpec C) (fun _ => p₂) ⟨ch, ⟨⟩⟩ tr₂) =
      (s₂ (x, O.order ch)).eval o tr₂ :=
  (eval_bind_of (eval_positions O x o ch)).trans (by simp)

omit [DecidableEq F] in
theorem eval_replyNone_bind {B : OracleBundle} {ι : Type} {c : ℕ} {R : FoldingRound F ι c}
    (C : EvaluableCode F c ι) (st : ReadStmt R) (pos : List ι)
    (s₂ : ReadStmt R → Choreo .oracle (.base B) Out (Fin (2 ^ c) → F) R' StmtOut p₂)
    (o : B.Data) (tr₂ : OracleTranscript p₂) :
    ((replyStage (B := B) C .none (st, pos)).bind s₂).eval o
        (Generic.Transcript.append (replyStageSpec F .none) (fun _ => p₂) ⟨⟩ tr₂) =
      (s₂ ⟨st.history, pos, none, st.claims⟩).eval o tr₂ :=
  (eval_bind_of (cs := []) (x := ReadStmt.mk st.history pos none st.claims) (d' := o) rfl).trans
    (by simp)

/-- The statement after a read with no announced symbols. -/
def readOut {ι : Type} {c k : ℕ} {R : FoldingRound F ι c} (dom : ι → F) (C : EvaluableCode F c ι)
    (st : ReadStmt R) (f : ι → Fin (2 ^ k) → F) : ReadStmt R :=
  ⟨st.history, st.positions, st.expected, st.claims ++
    readClaims C st (readValues dom st fun i => f (st.positions.get i))⟩

theorem eval_readColumns_bind {B : OracleBundle} {W : Type} {ι : Type} {c : ℕ}
    (R : FoldingRound F ι c)
    (dom : ι → F) (C : EvaluableCode F c ι) (k : ℕ) (M : OracleMap B (wordSlot F ι k).bundle)
    (st : ReadStmt R) (hst : st.expected = none)
    (s₂ : ReadStmt R → Choreo .oracle (.base B) Out W R' StmtOut p₂)
    (o : B.Data) (tr₂ : OracleTranscript p₂) :
    ((readColumns (W := W) R dom C k M st).bind s₂).eval o
        (Generic.Transcript.append readSpec (fun _ => p₂) ⟨⟩ tr₂) =
      (⟨"history length", decide (st.history.length = k)⟩ ::
          ((s₂ (readOut dom C st (M.f o))).eval o tr₂).1,
        ((s₂ (readOut dom C st (M.f o))).eval o tr₂).2) := by
  refine (eval_bind_of (eval_readColumns R dom C k M st o)).trans ?_
  simp [hst, announcedChecks, readOut]

omit [DecidableEq F] in
theorem eval_batchExact {Bo Bn : OracleBundle} {ι : Type} {c : ℕ} {R : FoldingRound F ι c}
    {C : Type} {t : ℕ} (B : BatchSchedule F C t) (rs : ReadStmt R) (o : Bo.Data) (w : Bn.Data)
    (ρ : C) :
    (batchStage (Bo := Bo) (Bn := Bn) (.exact B) rs).eval (o, w) ⟨ρ, ⟨⟩⟩ =
      ([⟨"batch arity", decide (rs.claims.length = t)⟩],
        LinearClaim.combine (B.coeffs ρ) (fun i => LinearClaim.nth rs.claims i), w) := rfl

end Stages

/-! ### The folding loop -/

omit [DecidableEq F] in
/-- The loop appends one history entry per round. -/
theorem foldLoopEval_history_length {ι : Type} {c : ℕ} (R : FoldingRound F ι c) :
    ∀ (k : ℕ) (s : FoldStmt R (k + c)) (tr : OracleTranscript (foldLoopSpec R k)),
      (foldLoopEval R k s tr).history.length = s.history.length + k
  | 0, _, _ => rfl
  | k + 1, s, tr => by
    rw [foldLoopEval, foldLoopEval_history_length R k]
    simp only [List.length_append, List.length_singleton]
    omega

/-! ### One level -/

section Level
variable [Fintype F] (En : Interleaved.Encoder F)
variable {k k' c' n n' : ℕ} (D : Fin (2 ^ n) ↪ F) (D' : Fin (2 ^ n') ↪ F) (s t : ℕ)

/-- The moves of a level after its folding loop: the new word, the out-of-domain points and
    answers, the positions and the batching seed. -/
abbrev levelTailSpec (F : Type) (n k' n' κ s t : ℕ) : OracleProtocolSpec :=
  FreeM.append (commitSpec F (Fin (2 ^ n')) k') fun _ =>
  FreeM.append (oodStageSpec F (Fin κ → F) 1 (.block s)) fun _ =>
  FreeM.append (positionsSpec (Fin t → Fin (2 ^ n))) fun _ =>
  FreeM.append (replyStageSpec F .none) fun _ =>
  FreeM.append readSpec fun _ =>
  batchStageSpec F

/-- The read statement of a level before the read: the history of the loop, the positions and
    the folded claim followed by the out-of-domain claims. -/
def levelRead (fs : FoldStmt (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) (k' + c'))
    (z : Fin s → Fin (k' + c') → F) (ans : Fin s → Fin 1 → F) (pos : Fin t → Fin (2 ^ n)) :
    ReadStmt (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) :=
  ⟨fs.history, List.ofFn pos, none,
    [fs.claim] ++ oodBlockClaims (OutOfDomainSample.eq F (k' + c')) s [()] z ans⟩

/-- **The claims of a level**, in ArkLib's order: the folded claim, the out-of-domain claims and
    the read claims. -/
def levelClaims (fs : FoldStmt (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) (k' + c'))
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (z : Fin s → Fin (k' + c') → F) (ans : Fin s → Fin 1 → F) (pos : Fin t → Fin (2 ^ n)) :
    List (LinearClaim F (k' + c')) :=
  (readOut (⇑(En.enc D (k' + c')).dom) (Interleaved.icode En D (k' + c'))
    (levelRead s t fs z ans pos) o).claims

/-- The output claim of a level: the power-batched combination of its claims. -/
def levelOut (fs : FoldStmt (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) (k' + c'))
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (z : Fin s → Fin (k' + c') → F) (ans : Fin s → Fin 1 → F) (pos : Fin t → Fin (2 ^ n))
    (ρ : F) : LinearClaim F (k' + c') :=
  LinearClaim.combine ((BatchSchedule.power F (1 + s + t)).coeffs ρ)
    (fun i => LinearClaim.nth (levelClaims En D s t fs o z ans pos) i)

/-- **A level on a transcript.** It makes the checks "history length" and "batch arity", outputs
    the batched claim, and keeps the new word as its oracle. -/
theorem eval_levelStep (cl : LinearClaim F (k + (k' + c'))) (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (tr₁ : OracleTranscript (foldLoopSpec (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) k))
    (w : Fin (2 ^ n') → Fin (2 ^ k') → F) (z : Fin s → Fin (k' + c') → F)
    (ans : Fin s → Fin 1 → F) (pos : Fin t → Fin (2 ^ n)) (ρ : F) :
    let fs := foldLoopEval (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) k ⟨cl, []⟩ tr₁
    (levelStep (Interleaved.levelSpec En (k := k) (k' := k') (c' := c') D D' s t) cl).eval o
        (Generic.Transcript.append (foldLoopSpec _ k) (fun _ => levelTailSpec F n k' n' (k' + c') s t)
          tr₁ ⟨w, z, ans, pos, ρ, ⟨⟩⟩) =
      ([⟨"history length", decide (fs.history.length = k)⟩,
        ⟨"batch arity", decide ((levelClaims En D s t fs o z ans pos).length = 1 + s + t)⟩],
       levelOut En D s t fs o z ans pos ρ, w) := by
  intro fs
  unfold levelStep
  refine (eval_bind_of (eval_foldLoop _ _ _ _ _)).trans ?_
  rw [List.nil_append]
  refine (eval_commit_bind _ _ _ _ _ _ _).trans ?_
  refine (eval_oodBlockStage_bind _ _ _ _ _ _ _ _ _).trans ?_
  refine (eval_positions_bind _ _ _ _ _ _).trans ?_
  refine (eval_replyNone_bind _ _ _ _ _ _).trans ?_
  refine (eval_readColumns_bind _ _ _ _ _ _ rfl _ _ _).trans ?_
  rfl

omit [DecidableEq F] [Fintype F] in
theorem length_oodBlockClaims {c : ℕ} {Chal Idx : Type} (P : OutOfDomainSample F c Chal Idx)
    (s : ℕ) (idx : List Idx) (z : Fin s → Chal) (ans : Fin s → Fin idx.length → F) :
    (oodBlockClaims P s idx z ans).length = s * idx.length := by
  simp [oodBlockClaims, oodClaims, List.length_flatMap]

omit [DecidableEq F] [Fintype F] in
theorem length_readClaims {ι : Type} {c k : ℕ} {R : FoldingRound F ι c} (dom : ι → F)
    (C : EvaluableCode F c ι) (st : ReadStmt R) (f : ι → Fin (2 ^ k) → F) :
    (readClaims C st (readValues dom st fun i => f (st.positions.get i))).length =
      st.positions.length := by
  simp [readClaims, readValues]

/-- A level has `1 + s + t` claims. -/
theorem length_levelClaims (fs : FoldStmt (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) (k' + c'))
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (z : Fin s → Fin (k' + c') → F) (ans : Fin s → Fin 1 → F) (pos : Fin t → Fin (2 ^ n)) :
    (levelClaims En D s t fs o z ans pos).length = 1 + s + t := by
  simp only [levelClaims, readOut, List.length_append, length_readClaims, levelRead,
    length_oodBlockClaims, List.length_ofFn, List.length_cons, List.length_nil]
  omega

/-- **The checks of a level hold on every transcript.** -/
theorem levelStep_checks (cl : LinearClaim F (k + (k' + c'))) (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (tr : OracleTranscript
      (Whir.levelSpec (Interleaved.levelSpec En (k := k) (k' := k') (c' := c') D D' s t))) :
    ∀ ch ∈ ((levelStep (Interleaved.levelSpec En (k := k) (k' := k') (c' := c') D D' s t)
      cl).eval o tr).1, ch.holds = true := by
  rw [← Generic.Transcript.append_split (foldLoopSpec _ k)
    (fun _ => levelTailSpec F n k' n' (k' + c') s t) tr]
  obtain ⟨tr₁, w, z, ans, pos, ρ, ⟨⟩⟩ := Generic.Transcript.split (foldLoopSpec _ k)
    (fun _ => levelTailSpec F n k' n' (k' + c') s t) tr
  rw [eval_levelStep]
  simp [length_levelClaims, foldLoopEval_history_length]

end Level

/-! ### The closing stage -/

section Close
variable [Fintype F] (En : Interleaved.Encoder F)
variable {k c n : ℕ} (D : Fin (2 ^ n) ↪ F) (t : ℕ)

/-- The moves of the closing stage after its folding loop: the final message and the
    positions. -/
abbrev closeTailSpec (F : Type) (n c t : ℕ) : OracleProtocolSpec :=
  FreeM.append (OracleProtocolSpec.message (Fin (2 ^ c + 0) → F) fun _ =>
    OracleProtocolSpec.done) fun _ =>
  FreeM.append (positionsSpec (Fin t → Fin (2 ^ n))) fun _ =>
  FreeM.append readSpec fun _ =>
  FreeM.append OracleProtocolSpec.done fun _ =>
  FreeM.append OracleProtocolSpec.done fun _ =>
  OracleProtocolSpec.done

/-- The read claims of the closing stage. -/
def closeClaims (fs : FoldStmt (FoldingRound.scalar F (Fin (2 ^ n)) c) c)
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (pos : Fin t → Fin (2 ^ n)) : List (LinearClaim F c) :=
  (readOut (R := FoldingRound.scalar F (Fin (2 ^ n)) c) (⇑(En.enc D c).dom)
    (Interleaved.icode En D c) ⟨fs.history, List.ofFn pos, none, []⟩ o).claims

/-- The final message as a table on `2 ^ c` entries. -/
def finalTable (m : Fin (2 ^ c + 0) → F) : Fin (2 ^ c) → F := fun i => m ⟨i, i.isLt⟩

theorem rejoin_eq (m : Fin (2 ^ c + 0) → F) :
    (Interleaved.closeSpec' En (k := k) (c := c) D t).rejoin m = finalTable m := by
  funext i
  simp [CloseSpec.rejoin, extendZero, finalTable]

/-- **The closing stage on a transcript.** It makes the checks "history length", "final claims"
    and "direct sum". -/
theorem eval_closeStage (cl : LinearClaim F (k + c)) (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (tr₁ : OracleTranscript (foldLoopSpec (FoldingRound.scalar F (Fin (2 ^ n)) c) k))
    (m : Fin (2 ^ c + 0) → F) (pos : Fin t → Fin (2 ^ n)) :
    let S := Interleaved.closeSpec' En (k := k) (c := c) D t
    let fs := foldLoopEval (FoldingRound.scalar F (Fin (2 ^ n)) c) k ⟨S.initial cl, []⟩ tr₁
    ((closeStage S cl).eval o
        (Generic.Transcript.append OracleProtocolSpec.done (fun _ => _) ⟨⟩
          (Generic.Transcript.append (foldLoopSpec _ k) (fun _ => closeTailSpec F n c t)
            tr₁ ⟨m, pos, ⟨⟩⟩))).1 =
      [⟨"history length", decide (fs.history.length = k)⟩,
        ⟨"final claims", decide (AllHold (closeClaims En D t fs o pos) (S.rejoin m))⟩,
        ⟨"direct sum", decide ((S.correct (S.rejoin m) fs.claim).Holds (S.low (S.rejoin m)))⟩] := by
  intro S fs
  unfold closeStage
  refine (congrArg Prod.fst (eval_bind_of (cs := []) (x := S.initial cl) (d' := o) rfl)).trans ?_
  rw [List.nil_append]
  refine (congrArg Prod.fst (eval_bind_of (eval_foldLoop _ _ _ _ _))).trans ?_
  rw [List.nil_append]
  refine (congrArg Prod.fst (eval_bind_of (p₁ := closeMessageSpec S) (tr₁ := ⟨m, ⟨⟩⟩) (cs := [])
    (x := (fs, m)) (d' := o) rfl)).trans ?_
  rw [List.nil_append]
  refine (congrArg Prod.fst (eval_positions_bind _ _ _ _ _ _)).trans ?_
  refine (congrArg Prod.fst (eval_readColumns_bind _ _ _ _ _ _ rfl _ _ _)).trans ?_
  refine congrArg (List.cons _) ?_
  refine (congrArg Prod.fst (eval_bind_of (p₁ := OracleProtocolSpec.done) (tr₁ := ⟨⟩)
    (eval_finalCheck _ _ _))).trans ?_
  refine congrArg (List.cons _) ?_
  refine (congrArg Prod.fst (eval_bind_of (p₁ := OracleProtocolSpec.done) (tr₁ := ⟨⟩) (cs := [])
    (x := (fs.claim.correct S.size (highPart m), S.low (S.rejoin m))) (d' := o) rfl)).trans ?_
  rw [List.nil_append, CloseSpec.correct_rejoin]
  exact congrArg Prod.fst (eval_terminal_direct _ _ _)

/-- At equal widths the closing stage starts from the input claim. -/
theorem initial_eq (cl : LinearClaim F (k + c)) :
    (Interleaved.closeSpec' En (k := k) (c := c) D t).initial cl = cl := by
  simp [CloseSpec.initial, LinearClaim.cast]

/-- **The checks of the closing stage.** They hold exactly when every read claim and the folded
    claim hold on the final message. -/
theorem closeStage_checks (cl : LinearClaim F (k + c)) (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (tr₁ : OracleTranscript (foldLoopSpec (FoldingRound.scalar F (Fin (2 ^ n)) c) k))
    (m : Fin (2 ^ c + 0) → F) (pos : Fin t → Fin (2 ^ n)) :
    let fs := foldLoopEval (FoldingRound.scalar F (Fin (2 ^ n)) c) k ⟨cl, []⟩ tr₁
    (∀ ch ∈ ((closeStage (Interleaved.closeSpec' En (k := k) (c := c) D t) cl).eval o
        (Generic.Transcript.append OracleProtocolSpec.done (fun _ => _) ⟨⟩
          (Generic.Transcript.append (foldLoopSpec _ k) (fun _ => closeTailSpec F n c t)
            tr₁ ⟨m, pos, ⟨⟩⟩))).1, ch.holds = true) ↔
      AllHold (closeClaims En D t fs o pos) (finalTable m) ∧ fs.claim.Holds (finalTable m) := by
  intro fs
  rw [eval_closeStage, initial_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    decide_eq_true_eq, CloseSpec.correct_iff, rejoin_eq, foldLoopEval_history_length,
    List.length_nil, zero_add, true_and]
  rfl

end Close

/-! ### The whole protocol -/

section Whir
open Interleaved
variable [Fintype F] (En : Interleaved.Encoder F)

/-- The moves of one level. -/
structure LevelData (F : Type) [Field F] [Fintype F] [DecidableEq F] (k k' κ n n' s t : ℕ) where
  folds : OracleTranscript (foldLoopSpec (FoldingRound.scalar F (Fin (2 ^ n)) κ) k)
  word : Fin (2 ^ n') → Fin (2 ^ k') → F
  z : Fin s → Fin κ → F
  ans : Fin s → Fin 1 → F
  pos : Fin t → Fin (2 ^ n)
  rho : F

/-- The moves of the closing stage. -/
structure CloseData (F : Type) [Field F] [Fintype F] [DecidableEq F] (k c n t : ℕ) where
  folds : OracleTranscript (foldLoopSpec (FoldingRound.scalar F (Fin (2 ^ n)) c) k)
  msg : Fin (2 ^ c + 0) → F
  pos : Fin t → Fin (2 ^ n)

/-- The moves of a run of `whirSpec' En P`, level by level. -/
def IData : {k c n : ℕ} → IParams F k c n → Type
  | k, c, n, .close _ t => CloseData F k c n t
  | _, _, _, @IParams.level _ _ k k' c' n n' _ p rest =>
    LevelData F k k' (k' + c') n n' p.ood p.queries × IData rest

/-- The transcript of the levels. -/
def levelsTr : {k c n : ℕ} → (P : IParams F k c n) → IData P →
    OracleTranscript (whirLevelsSpec (whirSpec' En P).levels)
  | _, _, _, .close _ _, _ => ⟨⟩
  | _, _, _, @IParams.level _ _ k k' c' n n' D p rest, (d, ds) =>
    Generic.Transcript.append
      (Whir.levelSpec (Interleaved.levelSpec En (k := k) (c' := c') D rest.domain p.ood p.queries))
      (fun _ => whirLevelsSpec (whirSpec' En rest).levels)
      (Generic.Transcript.append (foldLoopSpec _ k)
        (fun _ => levelTailSpec F n k' n' (k' + c') p.ood p.queries)
        d.folds ⟨d.word, d.z, d.ans, d.pos, d.rho, ⟨⟩⟩)
      (levelsTr rest ds)

/-- The transcript of the closing stage. -/
def closeTr : {k c n : ℕ} → (P : IParams F k c n) → IData P →
    OracleTranscript (closeSpec (whirSpec' En P).close)
  | k, c, n, .close _ t, d =>
    Generic.Transcript.append OracleProtocolSpec.done (fun _ => _) ⟨⟩
      (Generic.Transcript.append (foldLoopSpec _ k) (fun _ => closeTailSpec F n c t)
        d.folds ⟨d.msg, d.pos, ⟨⟩⟩)
  | _, _, _, .level _ _ rest, d => closeTr rest d.2

/-- **The transcript of a run.** -/
def toTr {k c n : ℕ} (P : IParams F k c n) (d : IData P) :
    OracleTranscript (whirSpec (whirSpec' En P)) :=
  Generic.Transcript.append (whirLevelsSpec (whirSpec' En P).levels)
    (fun _ => closeSpec (whirSpec' En P).close) (levelsTr En P d) (closeTr En P d)

/-- **ArkLib's acceptance condition in closed form.** Each level replaces the claim by the
    batched claim and the word by the new word. At the end, every read claim and the folded claim
    hold on the final message. -/
def Accepts : {k c n : ℕ} → (P : IParams F k c n) → IData P → LinearClaim F (k + c) →
    (Fin (2 ^ n) → Fin (2 ^ k) → F) → Prop
  | k, c, n, .close D t, d, cl, o =>
    let fs := foldLoopEval (FoldingRound.scalar F (Fin (2 ^ n)) c) k ⟨cl, []⟩ d.folds
    AllHold (closeClaims En D t fs o d.pos) (finalTable d.msg) ∧ fs.claim.Holds (finalTable d.msg)
  | _, _, _, @IParams.level _ _ k k' c' n _ D p rest, d, cl, o =>
    Accepts rest d.2
      (levelOut En D p.ood p.queries
        (foldLoopEval (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) k ⟨cl, []⟩ d.1.folds)
        o d.1.z d.1.ans d.1.pos d.1.rho) d.1.word

theorem checks_bind_bind {c : Choreo.OracleScope} {Mid₁ Mid₂ Out : OracleBundle}
    {P Q R S T₁ T₂ StmtOut : Type} {p₁ p₂ p₃ : OracleProtocolSpec}
    (s₁ : Choreo .oracle c Mid₁ P Q T₁ p₁)
    (s₂ : T₁ → Choreo .oracle (.base Mid₁) Mid₂ Q R T₂ p₂)
    (s₃ : T₂ → Choreo .oracle (.base Mid₂) Out R S StmtOut p₃)
    (d : c.bundle.Data) (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂)
    (tr₃ : OracleTranscript p₃) :
    (((s₁.bind s₂).bind s₃).eval d
        (Generic.Transcript.append (FreeM.append p₁ fun _ => p₂) (fun _ => p₃)
          (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) tr₃)).1 =
      (s₁.eval d tr₁).1 ++
        (((s₂ (s₁.eval d tr₁).2.1).bind s₃).eval (s₁.eval d tr₁).2.2
          (Generic.Transcript.append p₂ (fun _ => p₃) tr₂ tr₃)).1 := by
  rw [Choreo.eval_bind, Choreo.eval_bind, Choreo.eval_bind]
  simp only [List.append_assoc]

/-- **ArkLib's verifier checks on a run.** Every check of `whir (whirSpec' En P)` holds exactly
    when `Accepts` does. -/
theorem whir_checks_iff : ∀ {k c n : ℕ} (P : IParams F k c n) (d : IData P)
    (cl : LinearClaim F (k + c)) (o : Fin (2 ^ n) → Fin (2 ^ k) → F),
    (∀ ch ∈ ((whir (whirSpec' En P) cl).eval o (toTr En P d)).1, ch.holds = true) ↔
      Accepts En P d cl o
  | k, c, n, .close D t, d, cl, o => by
    refine Iff.trans ?_ (closeStage_checks En D t cl o d.folds d.msg d.pos)
    have h : (whir (whirSpec' En (.close (k := k) (c := c) D t)) cl).eval o
        (toTr En (.close (k := k) (c := c) D t) d) = _ :=
      eval_bind_of (p₁ := OracleProtocolSpec.done) (tr₁ := ⟨⟩) (cs := []) (x := cl) (d' := o) rfl
    rw [h, List.nil_append]
    rfl
  | _, _, _, @IParams.level _ _ k k' c' n n' D p rest, (d, ds), cl, o => by
    have ih := whir_checks_iff rest ds
      (levelOut En D p.ood p.queries
        (foldLoopEval (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) k ⟨cl, []⟩ d.folds)
        o d.z d.ans d.pos d.rho) d.word
    refine Iff.trans ?_ ih
    have h := checks_bind_bind
      (levelStep (Interleaved.levelSpec En (k := k) (c' := c') D rest.domain p.ood p.queries) cl)
      (whirLevels (whirSpec' En rest).levels) (closeStage (whirSpec' En rest).close) o
      (Generic.Transcript.append (foldLoopSpec _ k)
        (fun _ => levelTailSpec F n k' n' (k' + c') p.ood p.queries)
        d.folds ⟨d.word, d.z, d.ans, d.pos, d.rho, ⟨⟩⟩) (levelsTr En rest ds) (closeTr En rest ds)
    rw [eval_levelStep] at h
    have h' : ((whir (whirSpec' En (.level D p rest)) cl).eval o
        (toTr En (.level D p rest) (d, ds))).1 = _ := h
    rw [h']
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      or_imp, forall_and, forall_eq, decide_eq_true_eq, length_levelClaims,
      foldLoopEval_history_length, List.length_nil, zero_add, true_and]
    rfl

/-- **Every transcript is a run.** So `whir_checks_iff` describes the verifier on every
    transcript. -/
theorem toTr_surjective : ∀ {k c n : ℕ} (P : IParams F k c n)
    (tr : OracleTranscript (whirSpec (whirSpec' En P))), ∃ d, toTr En P d = tr
  | k, c, n, .close D t, tr => by
    have h0 := Generic.Transcript.append_split
      (whirLevelsSpec (whirSpec' En (.close (k := k) (c := c) D t)).levels)
      (fun _ => closeSpec (whirSpec' En (.close (k := k) (c := c) D t)).close) tr
    generalize Generic.Transcript.split
      (whirLevelsSpec (whirSpec' En (.close (k := k) (c := c) D t)).levels)
      (fun _ => closeSpec (whirSpec' En (.close (k := k) (c := c) D t)).close) tr = sp0 at h0
    obtain ⟨⟨⟩, trc⟩ := sp0
    have h1 := Generic.Transcript.append_split OracleProtocolSpec.done
      (fun _ => FreeM.append (foldLoopSpec (FoldingRound.scalar F (Fin (2 ^ n)) c) k)
        fun _ => closeTailSpec F n c t) trc
    generalize Generic.Transcript.split OracleProtocolSpec.done
      (fun _ => FreeM.append (foldLoopSpec (FoldingRound.scalar F (Fin (2 ^ n)) c) k)
        fun _ => closeTailSpec F n c t) trc = sp at h1
    obtain ⟨⟨⟩, tr2⟩ := sp
    have h2 := Generic.Transcript.append_split
      (foldLoopSpec (FoldingRound.scalar F (Fin (2 ^ n)) c) k)
      (fun _ => closeTailSpec F n c t) tr2
    generalize Generic.Transcript.split
      (foldLoopSpec (FoldingRound.scalar F (Fin (2 ^ n)) c) k)
      (fun _ => closeTailSpec F n c t) tr2 = sp2 at h2
    obtain ⟨tr₁, m, pos, ⟨⟩⟩ := sp2
    refine ⟨⟨tr₁, m, pos⟩, ?_⟩
    rw [← h0, ← h1, ← h2]
    rfl
  | _, _, _, @IParams.level _ _ k k' c' n n' D p rest, tr => by
    have h1 := Generic.Transcript.append_split (whirLevelsSpec (whirSpec' En (.level D p rest)).levels)
      (fun _ => closeSpec (whirSpec' En (.level D p rest)).close) tr
    generalize Generic.Transcript.split (whirLevelsSpec (whirSpec' En (.level D p rest)).levels)
      (fun _ => closeSpec (whirSpec' En (.level D p rest)).close) tr = sp at h1
    obtain ⟨trL, trC⟩ := sp
    have h2 := Generic.Transcript.append_split
      (Whir.levelSpec (Interleaved.levelSpec En (k := k) (c' := c') D rest.domain p.ood p.queries))
      (fun _ => whirLevelsSpec (whirSpec' En rest).levels) trL
    generalize Generic.Transcript.split
      (Whir.levelSpec (Interleaved.levelSpec En (k := k) (c' := c') D rest.domain p.ood p.queries))
      (fun _ => whirLevelsSpec (whirSpec' En rest).levels) trL = sp2 at h2
    obtain ⟨trl, trR⟩ := sp2
    have h3 := Generic.Transcript.append_split (foldLoopSpec _ k)
      (fun _ => levelTailSpec F n k' n' (k' + c') p.ood p.queries) trl
    generalize Generic.Transcript.split (foldLoopSpec _ k)
      (fun _ => levelTailSpec F n k' n' (k' + c') p.ood p.queries) trl = sp3 at h3
    obtain ⟨tr₁, w, z, ans, pos, ρ, ⟨⟩⟩ := sp3
    obtain ⟨ds, hds⟩ := toTr_surjective rest
      (Generic.Transcript.append (whirLevelsSpec (whirSpec' En rest).levels)
        (fun _ => closeSpec (whirSpec' En rest).close) trR trC)
    have hs := (Generic.Transcript.split_append (whirLevelsSpec (whirSpec' En rest).levels)
        (fun _ => closeSpec (whirSpec' En rest).close) (levelsTr En rest ds)
        (closeTr En rest ds)).symm.trans
      ((congrArg (Generic.Transcript.split (whirLevelsSpec (whirSpec' En rest).levels)
        (fun _ => closeSpec (whirSpec' En rest).close)) hds).trans
        (Generic.Transcript.split_append (whirLevelsSpec (whirSpec' En rest).levels)
        (fun _ => closeSpec (whirSpec' En rest).close) trR trC))
    obtain ⟨hl, hc⟩ := Sigma.mk.inj hs
    subst hl
    obtain rfl := eq_of_heq hc
    refine ⟨show IData (.level D p rest) from
      ((LevelData.mk tr₁ w z ans pos ρ : LevelData F k k' (k' + c') n n' p.ood p.queries), ds), ?_⟩
    rw [← h1, ← h2, ← h3]
    rfl

/-- **ArkLib's oracle verifier accepts a run exactly when `Accepts` holds.** -/
theorem verify_iff {k c n : ℕ} (P : IParams F k c n) (d : IData P)
    (cl : LinearClaim F (k + c)) (o : Fin (2 ^ n) → Fin (2 ^ k) → F) :
    ((oracleVerifier (whir (whirSpec' En P))).verifyWith cl (toView _ (toTr En P d))
      (o, viewMessages _ (toTr En P d))).isSome ↔ Accepts En P d cl o := by
  rw [(oracleVerifier_verifyWith_eq (whir (whirSpec' En P)) cl o (toTr En P d)).1,
    ← whir_checks_iff]
  split <;> simp_all

end Whir

end Composition.Ziren.Ark.Eval
