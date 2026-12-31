/-! Projection of the scheduler records used by quota admission. -/
namespace Fleet.Quota

structure Limits where
  gpus : Option Float := none
  cpus : Option Float := none

structure Namespace where
  quota : Limits
  tag_quotas : String → Option Limits

structure Allocation where
  id : String
  space : String
  tag : Option String
  gpus : Float
  cpus : Float
  deriving BEq

inductive Admission where
  | denied (code : Nat)
  | replay
  | write
  deriving DecidableEq, Repr, BEq

def Admission.ok : Admission → Bool
  | .denied _ => false
  | _ => true

structure Job where
  state : String
  worker : Bool
  quota_held : Bool
  deriving DecidableEq, Repr

structure Placement where
  job : Job
  launch : Bool
  deriving DecidableEq, Repr

inductive Reconcile where
  | retain
  | release
  | reserve (restore : Bool)
  deriving DecidableEq, Repr

end Fleet.Quota
