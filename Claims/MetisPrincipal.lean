import Composition.Metis.Principal.Proofs

namespace Formal
open Metis.ERC20 Metis.ERC20.Principal

/-- Each transaction boundary of an accepted stream has one supplied
receipt. It identifies the exact committed movements and covers both
directions of outstanding principal with actual and recorded reserves. -/
theorem metis_principal_prefix (s : Scope) (prior : List (List Command))
    (batch : List Command) (tail : List (List Command)) (rs : List (Option Receipt))
    (pass : check s (prior ++ batch :: tail) rs = true) :
    let pre := (bridge.trace view [] prior).2
    let post := (bridge.run pre batch).state
    ∃ r, rs[prior.length]? = some (some r) ∧ Reconciled s pre batch r ∧
      (changes pre post).reverse ++ pre = post ∧ Funded s post r.accounts := by
  obtain ⟨initial, run⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨r, receipt, checked⟩ := receipt_at s [] prior batch tail rs run
  have ok := reconciled checked
  let pre := (bridge.trace view [] prior).2
  have post : Observed (bridge.run pre batch).state :=
    ⟨_, (bridge.trace_sound view [] prior).append (bridge.trace_sound view pre [batch])⟩
  exact ⟨r, receipt, ok, changes_exact pre batch, funded initial post ok.cash⟩

theorem metis_principal_complete (s : Scope) (txs : List (List Command))
    (rs : List (Option Receipt)) (pass : check s txs rs = true) :
    txs.length = rs.length := replay_length s [] txs rs (Bool.and_eq_true_iff.mp pass).2

end Formal
