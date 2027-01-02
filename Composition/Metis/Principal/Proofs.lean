import Composition.Metis.Principal.Model

namespace Metis.ERC20.Principal
open Lib.Bridge

/-- A successful batch can only prepend committed effects. -/
theorem extends_history (h : History) (batch : List Command) :
    ∃ added, (bridge.run h batch).state = added ++ h := by
  change ∃ added, (bridge.batch h batch).getD h = added ++ h
  cases outcome : bridge.batch h batch with
  | none => exact ⟨[], rfl⟩
  | some t =>
    have run := (bridge.batch_iff h t batch).mp outcome
    clear outcome
    change ∃ added, t = added ++ h
    induction run with
    | nil => exact ⟨[], rfl⟩
    | @cons h c u tail t step _ ih =>
      obtain ⟨ys, rfl⟩ := ih
      simp only [bridge] at step
      cases act : decideEffect c.1 (localLog c.1 h).head? c.2 with
      | none => simp [act] at step
      | some v =>
        cases v with
        | none => simp [act] at step; exact ⟨ys, by rw [step]⟩
        | some e => simp [act] at step; exact ⟨ys ++ [(c.1, e)], by simp [step]⟩

theorem changes_exact (h : History) (batch : List Command) :
    let post := (bridge.run h batch).state
    (changes h post).reverse ++ h = post := by
  obtain ⟨added, eq⟩ := extends_history h batch
  simp [changes, eq]

theorem replay_length (s : Scope) (h : History) (txs : List (List Command)) (rs : List (Option Receipt))
    (ok : replay s h txs rs = true) : txs.length = rs.length := by
  induction txs generalizing h rs with
  | nil => cases rs <;> simp_all [replay]
  | cons tx tail ih =>
    match rs with
    | [] | none :: _ => simp [replay] at ok
    | some r :: rest =>
      simp only [replay, Bool.and_eq_true] at ok
      exact congrArg Nat.succ (ih _ _ ok.2)

theorem receipt_at (s : Scope) (h : History) (prior : List (List Command)) (batch : List Command)
    (tail : List (List Command)) (rs : List (Option Receipt))
    (ok : replay s h (prior ++ batch :: tail) rs = true) :
    ∃ r, rs[prior.length]? = some (some r) ∧
      matchesReceipt s (bridge.trace view h prior).2 batch r = true := by
  induction prior generalizing h rs with
  | nil =>
    match rs with
    | [] | none :: _ => simp [replay] at ok
    | some r :: rest =>
      simp only [List.nil_append, replay, Bool.and_eq_true] at ok
      exact ⟨r, rfl, ok.1⟩
  | cons tx prior ih =>
    match rs with
    | [] | none :: _ => simp [replay] at ok
    | some r :: rest =>
      simp only [List.cons_append, replay, Bool.and_eq_true] at ok
      simpa [Lib.Execution.Model.trace, view] using ih _ rest ok.2

/-- Facts about one independent account observation at a transaction boundary. -/
structure Reconciled (s : Scope) (h : History) (batch : List Command) (r : Receipt) : Prop where
  result : r.ok = (bridge.run h batch).ok
  pair : r.pair = s.pair
  covered : ∀ e ∈ (bridge.run h batch).state, e.1 ∈ s.keys
  lines : r.entries.map Reading.line = (changes h (bridge.run h batch).state).map (expected s)
  measured : ∀ entry ∈ r.entries, entry.accurate = true
  cash : balances s (bridge.run h batch).state r.accounts = true

theorem reconciled {s : Scope} {h : History} {batch : List Command} {r : Receipt}
    (ok : matchesReceipt s h batch r = true) : Reconciled s h batch r := by
  simp only [matchesReceipt, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨result, pair⟩, covered⟩, lines⟩, measured⟩, cash⟩ := ok
  exact ⟨result, pair, covered, lines, measured, cash⟩

theorem matched_leg {s : Scope} {h : History} {batch : List Command} {r : Receipt} {e : Event}
    (ok : Reconciled s h batch r) (added : e ∈ changes h (bridge.run h batch).state) :
    ∃ reading ∈ r.entries, reading.line = expected s e ∧ reading.accurate = true := by
  have member := List.mem_map_of_mem (f := expected s) added
  rw [← ok.lines] at member
  obtain ⟨reading, mem, eq⟩ := List.mem_map.mp member
  exact ⟨reading, mem, eq, ok.measured reading mem⟩

theorem rollback_empty {s : Scope} {h : History} {batch : List Command} {r : Receipt}
    (ok : Reconciled s h batch r) (failed : r.ok = false) : r.entries = [] := by
  rw [ok.result] at failed
  have unchanged := bridge.rollback h batch failed
  simpa [changes, unchanged] using ok.lines

/-- A verified debit records the full amount at the sender and a separate
native fee. Deposits transfer to escrow and withdrawals burn to zero. -/
theorem debit_account {s : Scope} {h : History} {batch : List Command} {r : Receipt} {k : Key}
    (ok : Reconciled s h batch r) (added : (k, .debit) ∈ changes h (bridge.run h batch).state) :
    let p := s.pair
    let asset := if inbound k then p.token else p.representation
    let charge := Charge.mk (if inbound k then p.l1Vault else p.l2Vault) (s.fee k)
    ∃ b a, Reading.mk ⟨(k, .debit), some ⟨asset, k.sender, if inbound k then p.escrow else 0,
      k.asset.amount⟩, some charge⟩ (some ⟨asset, k.sender, b, a⟩) ∈ r.entries ∧
      a + k.asset.amount = b := by
  obtain ⟨⟨line, ch⟩, mem, eq, actual⟩ := matched_leg ok added
  change line = _ at eq
  subst line
  cases ch with
  | none => cases side : inbound k <;> simp [Reading.accurate, expected, side] at actual
  | some c =>
    obtain ⟨token, owner, b, a⟩ := c
    refine ⟨b, a, ?_⟩
    cases side : inbound k <;> simp [Reading.accurate, expected, side] at actual mem ⊢ <;>
      obtain ⟨rfl, rfl, amount⟩ := actual <;> exact ⟨mem, amount⟩

/-- Every delivery credits the transfer recipient. Every reversal pays
the separately encoded refund recipient. Neither subtracts a fee. -/
theorem payout_account {s : Scope} {h : History} {batch : List Command} {r : Receipt} {k : Key}
    (ok : Reconciled s h batch r) (kind : Payout) (word : Nat)
    (added : (k, if kind == .Delivery then .deliver else .refund word) ∈
      changes h (bridge.run h batch).state) :
    let e := if kind == .Delivery then Effect.deliver else .refund word
    let mint := if kind == .Delivery then inbound k else !inbound k
    let asset := if mint then s.pair.representation else s.pair.token
    let owner := if kind == .Delivery then k.asset.recipient else k.asset.refundRecipient
    ∃ b a, Reading.mk ⟨(k, e), some ⟨asset, if mint then 0 else s.pair.escrow, owner,
      k.asset.amount⟩, none⟩ (some ⟨asset, owner, b, a⟩) ∈ r.entries ∧
      b + k.asset.amount = a := by
  obtain ⟨⟨line, ch⟩, mem, eq, actual⟩ := matched_leg ok added
  change line = _ at eq
  subst line
  cases ch with
  | none =>
    cases kind <;> cases side : inbound k <;> simp [Reading.accurate, expected, side] at actual
  | some c =>
    obtain ⟨token, owner, b, a⟩ := c
    refine ⟨b, a, ?_⟩
    cases kind <;> cases side : inbound k <;>
      simp [Reading.accurate, expected, side, payee] at actual mem ⊢ <;>
      obtain ⟨rfl, rfl, amount⟩ := actual <;> exact ⟨mem, amount⟩

structure Funded (s : Scope) (h : History) (a : Accounts) : Prop where
  scope : admissible s = true
  flows : ExactFlows s.start.principal a.principal (deposits s h) (withdrawals s h)
  underlying : a.principal.balance + (withdrawals s h).delivered + (deposits s h).refunded =
    s.start.principal.balance + (deposits s h).principal
  l1 : a.l1Fees = s.start.l1Fees + fees s h .EthereumToMetis
  l2 : a.l2Fees = s.start.l2Fees + fees s h .MetisToEthereum
  counter : a.principal.locked + s.start.principal.supply =
    s.start.principal.locked + liabilities s h a
  actual : a.principal.balance + s.start.principal.supply =
    s.start.principal.balance + liabilities s h a
  solvent : liabilities s h a ≤ a.principal.lockedPrincipal
  single : ∀ k, h.countP (delivered k) + h.countP (refunded k) ≤ 1

theorem funded {s : Scope} {h : History} {a : Accounts}
    (initial : admissible s = true) (run : Observed h) (ok : balances s h a = true) :
    Funded s h a := by
  simp only [balances, decide_eq_true_eq] at ok
  obtain ⟨lock, real, token, l1, l2⟩ := ok
  have flows : ExactFlows s.start.principal a.principal (deposits s h) (withdrawals s h) :=
    ⟨lock, token⟩
  have eq := conservation run s.keys (fun _ => true) s.start.principal a.principal flows
  change _ = s.start.principal.locked + a.principal.supply +
    (deposits s h).outstanding + (withdrawals s h).outstanding at eq
  have bounds := (Bool.and_eq_true_iff.mp initial).2
  simp only [decide_eq_true_eq] at bounds
  refine ⟨initial, flows, real, l1, l2, ?_, ?_, ?_, ?_⟩
  · unfold liabilities; omega
  · unfold liabilities; omega
  · unfold liabilities Snapshot.lockedPrincipal; omega
  · intro k
    rw [← split_count roles]
    exact once run k

/-- Distinct images make the map injective on the list. The proof avoids list indices, whose
lemmas depend on `Classical.choice` on Lean v4.37.0. -/
private theorem eq_of_map_nodup {α β : Type} {f : α → β} {l : List α} (distinct : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (same : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    cases hx with
    | head =>
      cases hy with
      | head => rfl
      | tail _ hy => exact absurd (same ▸ List.mem_map_of_mem hy) distinct.1
    | tail _ hx =>
      cases hy with
      | head => exact absurd (same ▸ List.mem_map_of_mem hx) distinct.1
      | tail _ hy => exact ih distinct.2 hx hy

/-- A source nonce in this scope determines one full key, including
sender, amount and both payees. The same nonce may exist on the other side. -/
theorem bound_identity {s : Scope} {k : Key} (scope : admissible s = true) (mem : k ∈ s.keys) :
    k.asset.mappingCommitment = s.pair.commitment ∧
    k.domain = (if inbound k then s.inbound else s.outbound) ∧
    ∀ k' ∈ s.keys, k'.domain = k.domain → k'.nonce = k.nonce → k' = k := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at scope
  obtain ⟨⟨⟨_, unique⟩, allowed⟩, _⟩ := scope
  refine ⟨Nat.eq_of_beq_eq_true (allowed k mem).1, eq_of_beq (allowed k mem).2, ?_⟩
  intro k' mem' dom nonce
  exact eq_of_map_nodup unique mem' mem (Prod.ext dom nonce)

end Metis.ERC20.Principal
