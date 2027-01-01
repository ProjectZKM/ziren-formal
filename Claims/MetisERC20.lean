import Composition.Metis.ERC20.Accounting

namespace Formal
open Metis.ERC20 Lib.Bridge

theorem metis_erc20_settlement {s : History} (run : Observed s) (k : Key) :
    s.countP (delivered k) + s.countP (refunded k) ≤ 1 ∧
    s.countP (refunded k) ≤ s.countP (cancelled k) ∧
    s.countP (delivered k) + s.countP (cancelled k) ≤ s.countP (debited k) := by
  have facts := counts run k
  exact ⟨by rw [← split_count roles]; exact once run k, facts.2.2, facts.2.1⟩

/-- A balance attestation is essential even if the escrow counter balances. -/
theorem metis_erc20_solvency {s : History} (run : Observed s) (keys : List Key) (asset : Asset)
    (start finish : Snapshot)
    (opening : start.supply ≤ start.locked)
    (flows : ExactFlows start finish (totals s keys asset .EthereumToMetis)
      (totals s keys asset .MetisToEthereum))
    (reserve : finish.locked ≤ finish.balance) :
    finish.supply + (totals s keys asset .EthereumToMetis).outstanding +
      (totals s keys asset .MetisToEthereum).outstanding ≤ finish.lockedPrincipal := by
  have eq := conservation run keys asset start finish flows
  unfold Snapshot.lockedPrincipal
  omega

end Formal
