import Composition.BitVM.Principal.Model

namespace Composition.BitVM.Principal

variable {t : Terms} {s u : Stage} {m : Move} {xs : List Move}

theorem fee_covers_reward (p : Nat) : reward p ≤ fee p := by
  unfold reward fee
  omega

theorem exact_mint (valid : t.valid) :
    token (t.principal - fee t.principal) + token (fee t.principal) = token t.principal := by
  rw [token, token, token, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt valid.2)]

theorem payout {o : Output} (ok : o.bound t = true) :
    o.txid = t.take ∧ o.inputTx = t.pegin ∧ o.index = 0 ∧ o.destination = t.script ∧
    o.value = t.principal + (o.otherInputs - (o.miner + o.anchor)) ∧ t.principal ≤ o.value := by
  simp [Output.bound] at ok
  grind

theorem authorized (ok : step t s m = some u) :
    m = quote t s m.kind ∧ s.next m.kind = some u := by
  unfold step at ok
  split at ok
  · exact ⟨by assumption, ok⟩
  · contradiction

theorem add_step (ok : step t s m = some u) :
    add (account t.principal s) m = account t.principal u := by
  obtain ⟨eq, next⟩ := authorized ok
  rw [eq]
  cases k : m.kind <;> cases s <;> simp [k, Stage.next] at next <;>
    subst u <;> simp [quote, account, add, Nat.succ_mul]

theorem totals (ok : xs.foldlM (step t) s = some u) :
    xs.foldl add (account t.principal s) = account t.principal u := by
  induction xs generalizing s with
  | nil => simp at ok; subst u; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases h : step t s x with
    | none => simp [h] at ok
    | some a =>
      rw [List.foldl_cons, add_step h]
      exact ih (by simpa [h] using ok)

theorem conservative (valid : t.valid) (s : Stage) : Conserved (account t.principal s) := by
  have bound := valid.2
  have funded := fee_covers_reward t.principal
  cases s <;> simp [Conserved, account, Totals.custody, Totals.issuanceDue,
    Totals.outstanding, Totals.paymentDue, Totals.locked, Totals.retainedFees,
    Nat.succ_mul] <;> omega

theorem prefix_ok {ys : List Move} (hp : ys <+: xs)
    (ok : xs.foldlM (step t) s = some u) : ∃ v, ys.foldlM (step t) s = some v := by
  obtain ⟨zs, rfl⟩ := hp
  rw [List.foldlM_append] at ok
  cases h : ys.foldlM (step t) s with
  | none => simp [h] at ok
  | some v => exact ⟨v, rfl⟩

theorem committed_prefix (valid : t.valid) (ok : xs.foldlM (step t) .empty = some u)
    {ys : List Move} (hp : ys <+: xs) : Conserved (ys.foldl add {}) := by
  obtain ⟨v, past⟩ := prefix_ok hp ok
  change Conserved (ys.foldl add (account t.principal .empty))
  rw [totals past]
  exact conservative valid v

def Tracked (s : Stage) (m : Move) : Prop :=
  (m.kind = .refund → m.attempt ≤ s.canceled) ∧
  (m.kind = .release → m.attempt = s.canceled + 1 ∧ s.paid = true)

theorem authorized_at {before after : List Move}
    (ok : (before ++ m :: after).foldlM (step t) .empty = some u) :
    ∃ prior next, before.foldlM (step t) .empty = some prior ∧
      m = quote t prior m.kind ∧ prior.next m.kind = some next := by
  rw [List.foldlM_append] at ok
  cases h : before.foldlM (step t) .empty with
  | none => simp [h] at ok
  | some prior =>
    cases action : step t prior m with
    | none => simp [h, List.foldlM_cons, action] at ok
    | some next => exact ⟨prior, next, rfl, authorized action⟩

theorem single_principal (ok : xs.foldlM (step t) .empty = some u) :
    let a := xs.foldl add {}
    a.deposited ≤ t.principal ∧ a.burned ≤ t.principal ∧ a.released ≤ t.principal ∧
      a.rewards ≤ reward t.principal ∧ a.locked ≤ t.principal := by
  have eq : xs.foldl add {} = account t.principal u := totals ok
  dsimp only
  rw [eq]
  cases u <;> simp [account, Totals.locked, Nat.succ_mul] <;> omega

theorem tracked_step (ok : step t s m = some u) :
    Tracked u m ∧ ∀ a, Tracked s a → Tracked u a := by
  obtain ⟨eq, next⟩ := authorized ok
  rw [eq]
  cases k : m.kind <;> cases s <;> simp [k, Stage.next] at next <;>
    subst u <;> simp [Tracked, quote, Stage.canceled, Stage.paid] <;> grind

theorem tracked (ok : xs.foldlM (step t) s = some u) :
    (∀ m ∈ xs, Tracked u m) ∧ ∀ a, Tracked s a → Tracked u a := by
  induction xs generalizing s with
  | nil => simp at ok; subst u; simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases h : step t s x with
    | none => simp [h] at ok
    | some a =>
      obtain ⟨old, carry⟩ := tracked_step h
      obtain ⟨tail, keep⟩ := ih (s := a) (by simpa [h] using ok)
      exact ⟨by simpa using And.intro (keep x old) tail, fun r p => keep r (carry r p)⟩

/-- A cancellation can precede a later payout on this graph, but only for a
    strictly earlier successful initialization. -/
theorem separate (ok : xs.foldlM (step t) .empty = some u) {r d : Move}
    (hr : r ∈ xs) (hd : d ∈ xs) (refund : r.kind = .refund) (release : d.kind = .release) :
    r.attempt < d.attempt := by
  have lower := ((tracked ok).1 r hr).1 refund
  have upper := (((tracked ok).1 d hd).2 release).1
  omega

theorem matched {evidence : Bool} {o : Option Output}
    (ok : compare t evidence o xs = .matched) :
    evidence = true ∧ t.valid ∧ ∃ s, xs.foldlM (step t) .empty = some s ∧
      (s.paid = true → ∃ out, o = some out ∧ out.bound t = true) := by
  unfold compare at ok
  split at ok
  · contradiction
  · rename_i ev
    simp at ev
    split at ok
    · contradiction
    · rename_i valid
      refine ⟨ev, by unfold Terms.valid; omega, ?_⟩
      cases h : xs.foldlM (step t) .empty with
      | none => simp [h] at ok
      | some s =>
        refine ⟨s, rfl, ?_⟩
        intro paid
        cases o <;> simp [h, paid] at ok ⊢
        exact ok

end Composition.BitVM.Principal
