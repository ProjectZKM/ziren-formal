import Composition.BitVM.Principal.Gateway

open Composition.BitVM.Principal

namespace Formal

variable {t : Terms} {xs : List Move} {o : Option Output} {evidence : Bool}

/-- Every prefix of a matched account reconciles cumulative satoshi amounts. -/
theorem goat_principal_balances (ok : compare t evidence o xs = .matched)
    {ys : List Move} (hp : ys <+: xs) : Conserved (ys.foldl add {}) := by
  obtain ⟨_, valid, _, run, _⟩ := matched ok
  exact committed_prefix valid run hp

/-- Refund and BTC payment cannot close the same initialization. -/
theorem goat_principal_attempt (ok : compare t evidence o xs = .matched) {r d : Move}
    (hr : r ∈ xs) (hd : d ∈ xs) (refund : r.kind = .refund) (release : d.kind = .release) :
    r.attempt < d.attempt := by
  obtain ⟨_, _, _, run, _⟩ := matched ok
  exact separate run hr hd refund release

/-- For a reported release the observation includes a matching operator output
    and enough other inputs to cover the fee and the anchor. -/
theorem goat_principal_output (ok : compare t evidence o xs = .matched)
    {m : Move} (logged : m ∈ xs) (release : m.kind = .release) :
    evidence = true ∧ ∃ x, o = some x ∧ x.txid = t.take ∧ x.inputTx = t.pegin ∧ x.index = 0 ∧
      x.destination = t.script ∧ x.value = t.principal + (x.otherInputs - (x.miner + x.anchor)) ∧
      t.principal ≤ x.value := by
  obtain ⟨given, _, _, run, out⟩ := matched ok
  obtain ⟨x, eq, bound⟩ := out ((((tracked run).1 m logged).2 release).2)
  exact ⟨given, x, eq, payout bound⟩

/-- Every observed effect matches the role, account, amount and attempt
    quoted at its actual position in the history. -/
theorem goat_principal_authorized {before after : List Move} {m : Move}
    (ok : compare t evidence o (before ++ m :: after) = .matched) :
    ∃ prior next, before.foldlM (step t) .empty = some prior ∧
      m = quote t prior m.kind ∧ prior.next m.kind = some next := by
  obtain ⟨_, _, _, run, _⟩ := matched ok
  exact authorized_at run

end Formal
