import Composition.Hyperliquid.Replay

namespace Formal
open Hyperliquid.Replay

/-- Correspondence to the conditional, per-fill and sampled-price model.
The evidence source, initial flat position and rate publication are external. -/
theorem hyperliquid_replay {xs : List Input} {log : List (Input × Output)}
    (ok : check xs log = .matched) :
    log.map Prod.fst = xs ∧
      Lib.StateMachine.Run (fun a io b =>
        model.Supported (fun x c => covered x c = true) a (view.calls io.1) ∧
        model.Observed view a io b) {} log (model.trace view {} xs).2 :=
  Lib.Conformance.checked_run model view covered _ supported ok

end Formal
