import Projects.ZkmFleet.Policy.Model

namespace Fleet.Policy

def takeable (c : Candidate) (now : Float) : Bool :=
  (c.preemptible && (Option.all (fun started => (Float.le (UInt64.toFloat c.min_runtime_s) (now - started))) c.started_at))

def eligible (request : Request) : List Candidate :=
  (List.filter (fun c => (((c.space == request.space) && (decide (c.priority < request.priority))) && (takeable c request.now))) request.candidates)

def pool (candidates : List Candidate) (ip space : String) (priority : Int)
    (now : Float) (selected : List String) : List Candidate :=
  (List.filter (fun c => (((((c.node_ip == ip) && (c.space == space)) && (decide (c.priority < priority))) && (!(List.contains selected c.id))) && (takeable c now))) candidates)

end Fleet.Policy
