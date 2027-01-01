import Std

namespace Obligations

-- margin-normal sha256 e18913b230715f20a3387d445be464078cca33a47a142defa2cd1b37219fafb0
def margin : Prop :=
  ∀ (q_n q_leverage : Int),
  let q_cap := (if (q_n ≤ (15000000000000000000 : Int)) then (40 : Int) else (20 : Int))
  let q_allowed := ((q_leverage > (0 : Int)) ∧ (q_leverage ≤ q_cap))
  let q_maintenance := (q_n + (if (q_n > (15000000000000000000 : Int)) then (q_n - (15000000000000000000 : Int)) else (0 : Int)))
  let q_eligible := (((1 : Int) ≤ q_leverage) ∧ (q_leverage ≤ (40 : Int)) ∧ ((q_leverage ≤ (20 : Int)) ∨ (q_n ≤ (15000000000000000000 : Int))))
  ((q_n ≥ (0 : Int)) ∧ (q_leverage ≥ (0 : Int))) →
  ((¬ (q_allowed ↔ q_eligible)) ∨ (if (q_n ≤ (15000000000000000000 : Int)) then (q_maintenance ≠ q_n) else ((q_maintenance + (15000000000000000000 : Int)) ≠ ((2 : Int) * q_n)))) →
  False

-- funding-normal sha256 168da74dedfeca5b63ad15d850781cabb56776b7058531898fb845b610da3b46
def funding : Prop :=
  ∀ (q_gross : Int),
  let q_amount := (-q_gross)
  let q_q := (q_amount / (100000000000000000000000 : Int))
  let q_r := (q_amount % (100000000000000000000000 : Int))
  let q_cash := (if ((q_amount < (0 : Int)) ∧ (q_r ≠ (0 : Int))) then (q_q + (1 : Int)) else q_q)
  let q_magnitude := (if (q_gross ≥ (0 : Int)) then q_gross else (-q_gross))
  let q_paid := (if (q_gross ≥ (0 : Int)) then (-q_cash) else q_cash)
  (¬ ((((100000000000000000000000 : Int) * q_paid) ≤ q_magnitude) ∧ (q_magnitude < ((100000000000000000000000 : Int) * (q_paid + (1 : Int)))))) →
  False

-- liquidation-normal sha256 c63a5f5e7ec239d03649e06a224a5ab03f856c854915c7ddf166f01f38770979
def liquidation : Prop :=
  ∀ (q_lots q_equity q_required q_failed : Int),
  let q_active := (q_lots ≠ (0 : Int))
  let q_breached := (q_active ∧ (q_equity < q_required))
  let q_backstop := ((q_failed = (1 : Int)) ∧ q_breached ∧ (((3 : Int) * q_equity) < ((2 : Int) * q_required)))
  let q_gap := (q_required - q_equity)
  ((q_required ≥ (0 : Int)) ∧ ((q_failed = (0 : Int)) ∨ (q_failed = (1 : Int)))) →
  ((¬ (q_breached ↔ (q_active ∧ (q_gap > (0 : Int))))) ∨ (¬ (q_backstop ↔ (q_active ∧ (q_failed = (1 : Int)) ∧ (((3 : Int) * q_gap) > q_required))))) →
  False

-- goat-normal sha256 d9924469d01b3f4f0655cc05a6ecb8c78f140cfc5b12781c2bb994067607206e
def goat : Prop :=
  ∀ (q_src q_action q_ok q_dst q_again q_finalState q_src_withdrawal q_src_pegin q_src_gatewaySats q_src_operatorSats q_src_supplySats q_dst_withdrawal q_dst_pegin q_dst_gatewaySats q_dst_operatorSats q_dst_supplySats q_finalState_withdrawal q_finalState_pegin q_finalState_gatewaySats q_finalState_operatorSats q_finalState_supplySats : Int),
  let q_withdrawal (q_s : Int) := (if (q_s = (0 : Int)) then (0 : Int) else (if (q_s = (1 : Int)) then (2 : Int) else (if (q_s = (2 : Int)) then (3 : Int) else (1 : Int))))
  let q_pegin (q_s : Int) := (if (q_s = (0 : Int)) then (2 : Int) else (if (q_s = (1 : Int)) then (4 : Int) else (if (q_s = (2 : Int)) then (2 : Int) else (4 : Int))))
  let q_gatewaySats (q_s : Int) := (if (q_s = (0 : Int)) then (10000 : Int) else (if (q_s = (1 : Int)) then (1010000 : Int) else (if (q_s = (2 : Int)) then (10000 : Int) else (10000 : Int))))
  let q_operatorSats (q_s : Int) := (if (q_s = (0 : Int)) then (100000000 : Int) else (if (q_s = (1 : Int)) then (99000000 : Int) else (if (q_s = (2 : Int)) then (100000000 : Int) else (99000000 : Int))))
  let q_supplySats (q_s : Int) := (if (q_s = (0 : Int)) then (101000000 : Int) else (if (q_s = (1 : Int)) then (101000000 : Int) else (if (q_s = (2 : Int)) then (101000000 : Int) else (100000000 : Int))))
  let q_step (q_s : Int) (q_a : Int) (q_b : Int) (q_t : Int) := (((q_s = (0 : Int)) ∧
      (q_a = (0 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (1 : Int))) ∨
      ((q_s = (0 : Int)) ∧
      (q_a = (1 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (0 : Int))) ∨
      ((q_s = (0 : Int)) ∧
      (q_a = (2 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (0 : Int))) ∨
      ((q_s = (1 : Int)) ∧
      (q_a = (0 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (1 : Int))) ∨
      ((q_s = (1 : Int)) ∧
      (q_a = (1 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (2 : Int))) ∨
      ((q_s = (1 : Int)) ∧
      (q_a = (2 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (3 : Int))) ∨
      ((q_s = (2 : Int)) ∧
      (q_a = (0 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (1 : Int))) ∨
      ((q_s = (2 : Int)) ∧
      (q_a = (1 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (2 : Int))) ∨
      ((q_s = (2 : Int)) ∧
      (q_a = (2 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (2 : Int))) ∨
      ((q_s = (3 : Int)) ∧
      (q_a = (0 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (3 : Int))) ∨
      ((q_s = (3 : Int)) ∧
      (q_a = (1 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (3 : Int))) ∨
      ((q_s = (3 : Int)) ∧
      (q_a = (2 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (3 : Int))))
  let q_valid (q_s : Int) := (((q_withdrawal q_s) = (if (q_s = (0 : Int)) then (0 : Int) else (if (q_s = (1 : Int)) then (2 : Int) else (if (q_s = (2 : Int)) then (3 : Int) else (1 : Int))))) ∧ ((q_pegin q_s) = (if ((q_s = (1 : Int)) ∨ (q_s = (3 : Int))) then (4 : Int) else (2 : Int))) ∧ (((q_supplySats q_s) - (q_operatorSats q_s) - (q_gatewaySats q_s)) = (990000 : Int)))
  let q_conforms (q_s : Int) (q_a : Int) (q_b : Int) (q_t : Int) := (let q_lock := ((q_a = (0 : Int)) ∧ ((q_pegin q_s) = (2 : Int)))
      let q_cancel := ((q_a = (1 : Int)) ∧ ((q_withdrawal q_s) = (2 : Int)))
      let q_burn := ((q_a = (2 : Int)) ∧ ((q_withdrawal q_s) = (2 : Int)))
      ((q_b = (if (q_lock ∨ q_cancel ∨ q_burn) then (1 : Int) else (0 : Int))) ∧
      ((q_b = (0 : Int)) → (q_s = q_t)) ∧
      ((q_withdrawal q_t) = (if q_lock then (2 : Int) else (if q_cancel then (3 : Int) else (if q_burn then (1 : Int) else (q_withdrawal q_s))))) ∧
      ((q_gatewaySats q_t) = (((q_gatewaySats q_s) + (if q_lock then (1000000 : Int) else (0 : Int))) - (if (q_cancel ∨ q_burn) then (1000000 : Int) else (0 : Int)))) ∧
      ((q_operatorSats q_t) = (((q_operatorSats q_s) + (if q_cancel then (1000000 : Int) else (0 : Int))) - (if q_lock then (1000000 : Int) else (0 : Int)))) ∧
      ((q_supplySats q_t) = ((q_supplySats q_s) - (if q_burn then (1000000 : Int) else (0 : Int))))))
  let q_opening := (((q_gatewaySats (0 : Int)) = (10000 : Int)) ∧ ((q_operatorSats (0 : Int)) = (100000000 : Int)) ∧ ((q_supplySats (0 : Int)) = (101000000 : Int)))
  let q_retryOK (_ : Int) := (0 : Int)
  (q_src_withdrawal = (q_withdrawal q_src)) →
  (q_dst_withdrawal = (q_withdrawal q_dst)) →
  (q_finalState_withdrawal = (q_withdrawal q_finalState)) →
  (q_src_pegin = (q_pegin q_src)) →
  (q_dst_pegin = (q_pegin q_dst)) →
  (q_finalState_pegin = (q_pegin q_finalState)) →
  (q_src_gatewaySats = (q_gatewaySats q_src)) →
  (q_dst_gatewaySats = (q_gatewaySats q_dst)) →
  (q_finalState_gatewaySats = (q_gatewaySats q_finalState)) →
  (q_src_operatorSats = (q_operatorSats q_src)) →
  (q_dst_operatorSats = (q_operatorSats q_dst)) →
  (q_finalState_operatorSats = (q_operatorSats q_finalState)) →
  (q_src_supplySats = (q_supplySats q_src)) →
  (q_dst_supplySats = (q_supplySats q_dst)) →
  (q_finalState_supplySats = (q_supplySats q_finalState)) →
  (q_step q_src q_action q_ok q_dst) →
  (q_step q_dst q_action q_again q_finalState) →
  (¬ (q_opening ∧
      (q_valid q_src) ∧
      (q_valid q_dst) ∧
      (q_valid q_finalState) ∧
      (q_conforms q_src q_action q_ok q_dst) ∧
      (q_conforms q_dst q_action q_again q_finalState) ∧
      (q_dst = q_finalState) ∧
      (q_again = (q_retryOK q_action)))) →
  False

-- metis-normal sha256 4c70c51e9134cff6fe47e3e04df744a7b7bdd634d2690690cc776580d46ab5c8
def metis : Prop :=
  ∀ (q_src q_action q_ok q_dst q_again q_finalState q_src_amount q_src_delivered q_src_refunded q_src_outstanding q_src_cancelled q_dst_amount q_dst_delivered q_dst_refunded q_dst_outstanding q_dst_cancelled q_finalState_amount q_finalState_delivered q_finalState_refunded q_finalState_outstanding q_finalState_cancelled : Int),
  let q_amount (q_s : Int) := (if (q_s = (0 : Int)) then (30 : Int) else (if (q_s = (1 : Int)) then (30 : Int) else (if (q_s = (2 : Int)) then (30 : Int) else (30 : Int))))
  let q_delivered (q_s : Int) := (if (q_s = (0 : Int)) then (0 : Int) else (if (q_s = (1 : Int)) then (30 : Int) else (if (q_s = (2 : Int)) then (0 : Int) else (0 : Int))))
  let q_refunded (q_s : Int) := (if (q_s = (0 : Int)) then (0 : Int) else (if (q_s = (1 : Int)) then (0 : Int) else (if (q_s = (2 : Int)) then (0 : Int) else (30 : Int))))
  let q_outstanding (q_s : Int) := (if (q_s = (0 : Int)) then (30 : Int) else (if (q_s = (1 : Int)) then (0 : Int) else (if (q_s = (2 : Int)) then (30 : Int) else (0 : Int))))
  let q_cancelled (q_s : Int) := (if (q_s = (0 : Int)) then (0 : Int) else (if (q_s = (1 : Int)) then (0 : Int) else (if (q_s = (2 : Int)) then (1 : Int) else (1 : Int))))
  let q_step (q_s : Int) (q_a : Int) (q_b : Int) (q_t : Int) := (((q_s = (0 : Int)) ∧
      (q_a = (0 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (1 : Int))) ∨
      ((q_s = (0 : Int)) ∧
      (q_a = (1 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (1 : Int))) ∨
      ((q_s = (0 : Int)) ∧
      (q_a = (2 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (2 : Int))) ∨
      ((q_s = (0 : Int)) ∧
      (q_a = (3 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (0 : Int))) ∨
      ((q_s = (1 : Int)) ∧
      (q_a = (0 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (1 : Int))) ∨
      ((q_s = (1 : Int)) ∧
      (q_a = (1 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (1 : Int))) ∨
      ((q_s = (1 : Int)) ∧
      (q_a = (2 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (1 : Int))) ∨
      ((q_s = (1 : Int)) ∧
      (q_a = (3 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (1 : Int))) ∨
      ((q_s = (2 : Int)) ∧
      (q_a = (0 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (2 : Int))) ∨
      ((q_s = (2 : Int)) ∧
      (q_a = (1 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (2 : Int))) ∨
      ((q_s = (2 : Int)) ∧
      (q_a = (2 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (2 : Int))) ∨
      ((q_s = (2 : Int)) ∧
      (q_a = (3 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (3 : Int))) ∨
      ((q_s = (3 : Int)) ∧
      (q_a = (0 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (3 : Int))) ∨
      ((q_s = (3 : Int)) ∧
      (q_a = (1 : Int)) ∧
      (q_b = (1 : Int)) ∧
      (q_t = (3 : Int))) ∨
      ((q_s = (3 : Int)) ∧
      (q_a = (2 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (3 : Int))) ∨
      ((q_s = (3 : Int)) ∧
      (q_a = (3 : Int)) ∧
      (q_b = (0 : Int)) ∧
      (q_t = (3 : Int))))
  let q_valid (q_s : Int) := (((q_amount q_s) = (30 : Int)) ∧
      ((q_amount q_s) = ((q_delivered q_s) + (q_refunded q_s) + (q_outstanding q_s))) ∧
      (((q_delivered q_s) = (0 : Int)) ∨ ((q_refunded q_s) = (0 : Int))) ∧
      ((q_cancelled q_s) = (if (q_s ≥ (2 : Int)) then (1 : Int) else (0 : Int))) ∧
      (((q_delivered q_s) > (0 : Int)) ↔ (q_s = (1 : Int))) ∧
      (((q_refunded q_s) > (0 : Int)) ↔ (q_s = (3 : Int))))
  let q_conforms (q_s : Int) (q_a : Int) (q_b : Int) (q_t : Int) := (let q_deliver := ((q_a < (2 : Int)) ∧ ((q_cancelled q_s) = (0 : Int)) ∧ ((q_outstanding q_s) > (0 : Int)))
      let q_cancel := ((q_a = (2 : Int)) ∧ ((q_cancelled q_s) = (0 : Int)) ∧ ((q_outstanding q_s) > (0 : Int)))
      let q_refund := ((q_a = (3 : Int)) ∧ ((q_cancelled q_s) = (1 : Int)) ∧ ((q_outstanding q_s) > (0 : Int)))
      ((q_b = (if ((q_a = (1 : Int)) ∨
      q_deliver ∨
      q_cancel ∨
      q_refund) then (1 : Int) else (0 : Int))) ∧
      ((¬ (q_deliver ∨ q_cancel ∨ q_refund)) → (q_s = q_t)) ∧
      ((q_cancelled q_t) = (if q_cancel then (1 : Int) else (q_cancelled q_s))) ∧
      ((q_delivered q_t) = ((q_delivered q_s) + (if q_deliver then (q_amount q_s) else (0 : Int)))) ∧
      ((q_refunded q_t) = ((q_refunded q_s) + (if q_refund then (q_amount q_s) else (0 : Int))))))
  let q_opening := ((q_outstanding (0 : Int)) = (30 : Int))
  let q_retryOK (q_a : Int) := (if (q_a = (1 : Int)) then (1 : Int) else (0 : Int))
  (q_src_amount = (q_amount q_src)) →
  (q_dst_amount = (q_amount q_dst)) →
  (q_finalState_amount = (q_amount q_finalState)) →
  (q_src_delivered = (q_delivered q_src)) →
  (q_dst_delivered = (q_delivered q_dst)) →
  (q_finalState_delivered = (q_delivered q_finalState)) →
  (q_src_refunded = (q_refunded q_src)) →
  (q_dst_refunded = (q_refunded q_dst)) →
  (q_finalState_refunded = (q_refunded q_finalState)) →
  (q_src_outstanding = (q_outstanding q_src)) →
  (q_dst_outstanding = (q_outstanding q_dst)) →
  (q_finalState_outstanding = (q_outstanding q_finalState)) →
  (q_src_cancelled = (q_cancelled q_src)) →
  (q_dst_cancelled = (q_cancelled q_dst)) →
  (q_finalState_cancelled = (q_cancelled q_finalState)) →
  (q_step q_src q_action q_ok q_dst) →
  (q_step q_dst q_action q_again q_finalState) →
  (¬ (q_opening ∧
      (q_valid q_src) ∧
      (q_valid q_dst) ∧
      (q_valid q_finalState) ∧
      (q_conforms q_src q_action q_ok q_dst) ∧
      (q_conforms q_dst q_action q_again q_finalState) ∧
      (q_dst = q_finalState) ∧
      (q_again = (q_retryOK q_action)))) →
  False

end Obligations
