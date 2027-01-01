import Composition.Metis.Settlement.Proofs
import Lean.Data.Json

open Lean Lib.Simulation Metis.ERC20 Metis.ERC20.Settlement Metis.ERC20.Examples

private def label : Attempt → String
  | .strict => "strict"
  | .nonStrict => "non_strict"
  | .cancel => "cancel"
  | .refund => "refund"

private def encode (k : Key) (s : History) (f : Frame History Attempt Bool) : Json :=
  let t := amounts k f.state
  Json.mkObj [
    ("action", toJson (label f.input)), ("ok", toJson f.ok),
    ("changed", toJson (f.state != s)), ("principal", toJson t.principal),
    ("delivered", toJson t.delivered), ("refunded", toJson t.refunded),
    ("outstanding", toJson t.outstanding), ("cancelled", toJson (hasCancellation k f.state)),
    ("refund_verified", toJson (f.input == .refund && (refundSlot k s).verified))]

private def records (k : Key) (s : History) : List (Frame History Attempt Bool) → List Json
  | [] => []
  | f :: fs => encode k s f :: records k f.state fs

private def trial (k : Key) (xs : List Attempt) : IO Json := do
  let before := run k xs
  let after := retry k before
  unless (start k).ok && checkPrefixes (safe k) (start k).state after do
    throw (IO.userError "Settlement prefix failed verification")
  let rows := records k (start k).state after.frames
  let direction := if k.domain.direction == .EthereumToMetis then "deposit" else "withdrawal"
  return Json.mkObj [("direction", toJson direction), ("actions", toJson (xs.map label)),
    ("frames", toJson (rows.take xs.length)), ("retries", toJson (rows.drop xs.length))]

def main : IO Unit := do
  let traces ← (schedules.mapM (trial deposit))
  let reverse ← (schedules.mapM (trial withdrawal))
  IO.println (Json.mkObj [("amount", toJson fixtureAmount),
    ("traces", toJson (traces ++ reverse))]).compress
