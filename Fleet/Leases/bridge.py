"""Evaluate the pinned bridge methods over their finite guard inputs."""
from __future__ import annotations

import ast
import itertools
from threading import Lock
from types import SimpleNamespace as Record


def method(source, owner, name, **globals_):
    tree = ast.parse(source.read_text())
    cls, = (n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == owner)
    f, = (n for n in cls.body if isinstance(n, ast.FunctionDef) and n.name == name)
    if name == "launch":
        # Isolate the replay checks before the first read of the job request.
        cut, = (i for i, stmt in enumerate(f.body) if isinstance(stmt, ast.Assign)
                and isinstance(stmt.value, ast.Subscript)
                and isinstance(stmt.value.slice, ast.Constant)
                and stmt.value.slice.value == "request")
        f.body = f.body[:cut]
    module = ast.Module([f], type_ignores=[])
    exec(compile(module, str(source), "exec"), globals_)
    return globals_[name]


def replay(node, directory, terminal, running, started, gone):
    status = Record(state=Record(terminal=terminal), started_at=1 if started else None)
    job = Record(status=lambda: status)
    jobs = Record(JobDirectory=lambda *_: job, _going=lambda _: running)
    launch = method(node, "NodeExecutor", "launch", jobs=jobs,
                    read_json=lambda _: {"lease": "same"}, job_gone=lambda *_: gone)
    command = {"id": "job", "lease": "same"}
    try:
        answer = launch(Record(jobs_dir=directory), command)
    except ValueError:
        return ".refuse"
    if answer is None:
        return ".eligible"
    if answer != command:
        raise ValueError("replay response changed its identity")
    return ".acknowledge"


def cleanup(node, running, gone):
    jobs = Record(_going=lambda _: running, holder=lambda ident: ("job", ident))
    clean = method(node, "NodeExecutor", "cleanup", jobs=jobs, job_gone=lambda *_: gone)
    releases = []
    executor = Record(ledger=Record(release=releases.append), jobs_dir=None)
    confirmed = clean(executor, Record(id="job"))
    if releases != ([("job", "job")] if confirmed else []):
        raise ValueError("cleanup result and physical release disagree")
    return str(confirmed).lower()


def runner(jobs, running):
    start = method(jobs, "Runners", "start")
    previous = object()
    registry = Record(lock=Lock(), running={"job": previous} if running else {})
    calls = []
    task = Record(spec=Record(id="job"), start=lambda: calls.append("start"))
    start(registry, task)
    if len(calls) > 1 or registry.running["job"] is not (task if calls else previous):
        raise ValueError("runner registration does not match observed start")
    return str(bool(calls)).lower()


def table(name, variables, result_type, run):
    """Factor equal subtrees of a finite table without changing its rows."""
    def branch(names, rows):
        if not names:
            return rows[0]
        mid = len(rows) // 2
        low, high = (branch(names[1:], subset) for subset in (rows[:mid], rows[mid:]))
        if low == high:
            return low
        return f"(if {names[0]} then {high} else {low})"

    values = [run(*flags) for flags in itertools.product([False, True], repeat=len(variables))]
    result = branch(variables, values)
    return f"def {name} ({' '.join(variables)} : Bool) : {result_type} :=\n  {result}"


def extract(repo, directory):
    root = repo / "bridge/fleet_bridge"
    node = root / "node.py"
    return "\n\n".join([
        table("onReplay", ["terminal", "running", "started", "gone"], "Replay",
              lambda *bits: replay(node, directory, *bits)),
        table("onCleanup", ["running", "gone"], "Bool", lambda *bits: cleanup(node, *bits)),
        table("startsRunner", ["running"], "Bool", lambda bit: runner(root / "jobs.py", bit)),
    ])
