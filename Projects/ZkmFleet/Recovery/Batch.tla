---------------------------- MODULE Batch ----------------------------
EXTENDS Naturals, FiniteSets
CONSTANT Jobs, Devices, Quota, Attempts
VARIABLES stage, generation, device, quota, cleaned, control, node
vars == <<stage, generation, device, quota, cleaned, control, node>>
None == 0
Leases == Jobs \X (1..Attempts)
Held(j) == j \in quota
Key(j) == <<j,generation[j]>>
Init ==
  /\ stage = [j \in Jobs |-> "waiting"]
  /\ generation = [j \in Jobs |-> 0]
  /\ device = [j \in Jobs |-> None]
  /\ quota = {} /\ cleaned = {}
  /\ control = TRUE /\ node = TRUE

Admit(j) ==
  /\ control /\ stage[j] = "waiting"
  /\ Cardinality(quota) < Quota /\ generation[j] < Attempts
  /\ quota' = quota \cup {j}
  /\ stage' = [stage EXCEPT ![j] = "assigned"]
  /\ generation' = [generation EXCEPT ![j] = @ + 1]
  /\ UNCHANGED <<device, cleaned, control, node>>

Launch(j, g) ==
  /\ control /\ node /\ stage[j] = "assigned"
  /\ \A k \in Jobs : device[k] # g
  /\ device' = [device EXCEPT ![j] = g]
  /\ stage' = [stage EXCEPT ![j] = "running"]
  /\ UNCHANGED <<quota, generation, cleaned, control, node>>

Stop(j) ==
  /\ node /\ stage[j] \in {"assigned","running"}
  /\ stage' = [stage EXCEPT ![j] = "stopping"]
  /\ UNCHANGED <<device, quota, generation, cleaned, control, node>>

Cleanup(j) ==
  /\ node /\ stage[j] = "stopping"
  /\ stage' = [stage EXCEPT ![j] = "clean"]
  /\ cleaned' = cleaned \cup {Key(j)}
  /\ device' = [device EXCEPT ![j] = None]
  /\ UNCHANGED <<quota, generation, control, node>>

Report(e) ==
  LET j == e[1] IN
  /\ control /\ node /\ e \in cleaned
  /\ IF e = Key(j) /\ Held(j)
        THEN /\ quota' = quota \ {j}
             /\ stage' = [stage EXCEPT ![j] =
                    IF generation[j] = Attempts THEN "done" ELSE "waiting"]
        ELSE UNCHANGED <<quota, stage>>
  /\ UNCHANGED <<device, generation, cleaned, control, node>>

\* Toggle process availability. Durable records survive, active jobs keep devices.
Restart ==
  /\ \/ /\ control' = ~control /\ UNCHANGED node
     \/ /\ node' = ~node /\ UNCHANGED control
  /\ UNCHANGED <<device, quota, generation, cleaned, stage>>

Ack(j) == Report(Key(j))
Next ==
  \/ Restart
  \/ \E j \in Jobs : Admit(j) \/ Stop(j) \/ Cleanup(j) \/ (\E g \in Devices : Launch(j,g))
  \/ \E e \in Leases : Report(e)
Spec == Init /\ [][Next]_vars
Safety ==
  /\ Cardinality(quota) <= Quota
  /\ \A j \in Jobs :
       /\ Held(j) <=> stage[j] \in {"assigned","running","stopping","clean"}
       /\ device[j] # None =>
            /\ device[j] \in Devices /\ Held(j)
            /\ stage[j] \in {"running","stopping"}
            /\ \A k \in Jobs \ {j} : device[k] # device[j]
       /\ stage[j] = "running" => device[j] # None
       /\ generation[j] > 0 => (Key(j) \in cleaned <=> stage[j] \in {"clean","waiting","done"})
       /\ \A n \in 1..(generation[j] - 1) : <<j,n>> \in cleaned

\* Liveness starts only once stopping has been requested.
Fair == \A j \in Jobs : WF_vars(Cleanup(j)) /\ WF_vars(Ack(j))
Drain == (<>[](control /\ node) /\ Fair) =>
         (\A j \in Jobs : (stage[j] = "stopping") ~> (~Held(j)))
======================================================================
