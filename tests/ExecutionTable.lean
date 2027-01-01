import Composition.BitVM.Execution.Fixture

open Composition.BitVM.Execution Composition.BitVM.Execution.Fixture

private def rows : List Command :=
  [entry .postPeginRequest, entry .answerPeginRequest, entry .postPeginData 0 1,
   entry .postGraphData 1, entry .initWithdraw, entry .committeeCancelWithdraw,
   entry .proceedWithdraw 0 2, entry .unlockOperatorStake,
   .finish 0 .take1 true, .finish 0 .take2 true, .finish 0 (.dispute .disprove) true]

private def cell (c : Command) (w : Composition.BitVM.Machine.WithdrawStatus)
    (p : Composition.BitVM.Machine.PeginStatus) : List Nat :=
  let g := match c with
    | .gateway .postGraphData _ => 1
    | _ => 0
  statusBytes (observe env 0 g 4 (step env (state w p) c))

#eval IO.println (String.join ((rows.flatMap fun c => withdrawals.flatMap fun w =>
  pegins.flatMap fun p => cell c w p).map fun n => s!"0{n}"))
