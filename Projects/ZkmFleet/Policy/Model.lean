namespace Fleet.Policy

structure Candidate where
  id : String
  space : String
  priority : Int
  node_ip : String
  started_at : Option Float
  preemptible : Bool
  min_runtime_s : UInt64

structure Request where
  candidates : List Candidate
  space : String
  priority : Int
  now : Float

inductive Cause where
  | oom | preempted | other
  deriving DecidableEq

structure Attempt where
  ok : Bool
  cause : Option Cause

inductive State where
  | cancelled | preempted | other
  deriving DecidableEq

inductive Decision where
  | succeeded | stopped | failed | retrying (retries restarts : Int)
  deriving DecidableEq

end Fleet.Policy
