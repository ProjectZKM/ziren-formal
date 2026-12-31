import Projects.ZkmFleet.Policy.Model

namespace Fleet.Policy

def outcome (a : Attempt) (state : State) (retries restarts : Int) : Decision :=
  if a.ok then
    .succeeded
  else
    if ((state == .cancelled) || (state == .preempted)) then
      .stopped
    else
      if ((a.cause.isSome) && (a.cause == some .oom) && (decide (restarts > 0))) then
        let restarts := restarts - 1
        .retrying retries restarts
      else
        if (decide (retries > 0)) then
          let retries := retries - 1
          .retrying retries restarts
        else
          .failed

def debit (b : Int × Int) (a : Attempt) : Int × Int :=
  let (retries, restarts) := b
  if (a.ok || (a.cause == some .preempted)) then
    (retries, restarts)
  else
    if ((a.cause.isSome) && (a.cause == some .oom) && (decide (restarts > 0))) then
      let restarts := restarts - 1
      (retries, restarts)
    else
      let retries := retries - 1
      (retries, restarts)

def budgets (retries restarts : Int) (attempts : List Attempt) : Int × Int :=
  attempts.foldl debit (retries, restarts)

end Fleet.Policy
