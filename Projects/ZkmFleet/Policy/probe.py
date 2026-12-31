"""Run one bridge iteration with a synthetic local process and directory."""
from itertools import product
from pathlib import Path
import sys
from types import SimpleNamespace as Obj

sys.path.insert(0, str(Path(sys.argv[1]) / "bridge"))
from fleet_bridge.jobs import budgets, FailureCause, JobAttempt, JobRunner, JobState


def once(spec, result, observed):
    events = []

    def record(state, **kwargs):
        if state is JobState.RETRYING:
            values = sys._getframe(1).f_locals
            events.append(f".retrying ({values['retries']}) ({values['oom_restarts']})")
        else:
            if "attempts" not in kwargs:
                raise RuntimeError(kwargs)
            events.append("." + state.value)

    checks = iter([True, False])
    reads = iter([JobState.RUNNING, observed])
    directory = Obj(status=lambda: Obj(state=JobState.RUNNING, attempts=[]),
                    state=lambda: next(reads), update=record)
    runner = Obj(dir=directory, spec=spec, adopting=False,
                 local=Obj(check=lambda _: None, kill=lambda: None),
                 _wait_vram=lambda _: next(checks), _attempt=lambda _: result)
    JobRunner._run(runner)
    if not events:
        return ".stopped"
    event, = events
    return event


def row(attempt):
    cause = {
        None: "none", FailureCause.GPU_OOM: "some .oom", FailureCause.HOST_OOM: "some .oom",
        FailureCause.PREEMPTED: "some .preempted", FailureCause.EXIT_CODE: "some .other",
    }[attempt.cause]
    return f"⟨{str(attempt.ok).lower()}, {cause}⟩"


def probe():
    print("import Projects.ZkmFleet.Policy.Retry\nopen Fleet.Policy")
    cases = [JobAttempt(exit_code=n, cause=c) for n, c in [
        (0, None), (1, None), (1, FailureCause.EXIT_CODE), (137, FailureCause.GPU_OOM),
        (None, FailureCause.HOST_OOM), (None, FailureCause.PREEMPTED),
    ]]
    states = {JobState.RUNNING: ".other", JobState.CANCELLED: ".cancelled",
              JobState.PREEMPTED: ".preempted"}
    for retries, restarts in product([0, 2], [0, 1]):
        spec = Obj(id="test", retry=retries, restart_on_oom=restarts, need_mib=0)
        for result, observed in product(cases, states):
            event = once(spec, result, observed)
            print(f"#guard outcome {row(result)} {states[observed]} {retries} {restarts} == {event}")
        for first, second in product(cases, cases):
            left = budgets(spec, [first, second])
            print(f"#guard budgets {retries} {restarts} [{row(first)}, {row(second)}] == {left}")


if __name__ == "__main__":
    probe()
