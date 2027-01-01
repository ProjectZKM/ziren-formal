"""Check the same finite TLA+ transition system with TLC and Apalache."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
from tempfile import mkdtemp
from time import monotonic_ns

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from transitions.generate import require, validate

TLC_DIGESTS = {"649f217632db06cd5ae2f6e4fc82a0ea0872e6471f7b6b59fe19a3e02db5abdf",
               "31fe0a81bb10c68f42b1a3fbfb9b3134122e866bfe6191869291b4d41a55191c"}
FIELDS = {"source", "action", "state", "tick", "ok"}


def encode(value):
    return (json.dumps(value, indent=2) + "\n").encode()


def specification(rules, depth, mutated):
    """All attempted actions consume one tick, including rejected calls."""
    validate(rules)
    require(type(depth) is int and depth > 0, "Expected a positive depth")
    require(type(mutated) is bool, "Mutation flag must be Boolean")
    rows = sorted(rules["rows"])
    initial = rules["initial"]
    m = len(rules["actions"])
    n = len(rules["states"])
    source, action = rules["mutate"]
    guard = " \\/ ".join(f"(s = {s} /\\ a = {a})" for s, a, ok, _ in rows if ok) or "FALSE"
    target = " ".join(f"IF s = {s} /\\ a = {a} THEN {t} ELSE" for s, a, _, t in rows if t != s)
    choices = " \\/ ".join(f"Attempt({a})" for a in range(m))
    return fr"""---- MODULE Bridge ----
\* Rule snapshot {sha256(encode(rules)).hexdigest()}
EXTENDS Naturals
VARIABLES
  \* @type: Int;
  source,
  \* @type: Int;
  action,
  \* @type: Int;
  state,
  \* @type: Int;
  tick,
  \* @type: Bool;
  ok
vars == <<source, action, state, tick, ok>>
Init == /\ state = {initial} /\ source = {initial} /\ action = {m} /\ ok = TRUE /\ tick = 0
Guard(s,a) == {guard}
Target(s,a) == {target} s
Attempt(a) ==
  /\ source' = state
  /\ action' = a
  /\ tick' = tick + 1
  /\ state' = Target(state,a)
  /\ ok' = IF {str(mutated).upper()} /\ state = {source} /\ a = {action}
           THEN ~Guard(state,a) ELSE Guard(state,a)
Next == IF tick < {depth} THEN {choices} ELSE UNCHANGED vars
Consistent == IF tick = 0 THEN Init ELSE
  /\ tick \in 1..{depth}
  /\ source \in 0..{n-1} /\ state \in 0..{n-1} /\ action \in 0..{m-1}
  /\ ok = Guard(source,action)
  /\ state = Target(source,action)
  /\ (ok \/ state = source)
====
"""


def states(backend, raw):
    """Validate and decode the solver-specific trace envelope."""
    if backend == "tlc":
        for i, (number, row) in enumerate(raw["counterexample"]["state"], 1):
            require(type(number) is int and number == i, "TLC state order")
            yield row
    elif backend == "apalache":
        require(raw["#meta"]["format"] == "ITF" and set(raw["vars"]) == FIELDS, "Expected ITF")
        for i, row in enumerate(raw["states"]):
            number = row["#meta"]["index"]
            require(type(number) is int and number == i and set(row) == FIELDS | {"#meta"},
                    "Apalache state order or fields")
            data = {"ok": row["ok"]}
            for key in FIELDS - {"ok"}:
                val = row[key]
                require(type(val) is dict and set(val) == {"#bigint"} and
                        re.fullmatch(r"[0-9]+", val["#bigint"]), "Invalid ITF integer")
                data[key] = int(val["#bigint"])
            yield data
    else:
        raise ValueError(f"Unsupported backend {backend}")


def convert(rules, depth, mutated, backend, raw):
    """Bind a real solver trace to the complete original rule table."""
    chain = list(states(backend, raw))
    require(1 < len(chain) <= depth + 1, "Incomplete or overlong counterexample")
    for step in chain:
        require(set(step) == FIELDS and type(step["ok"]) is bool and
                all(type(step[k]) is int for k in FIELDS - {"ok"}), "Invalid trace fields")
    current = rules["initial"]
    require(chain[0] == dict(source=current, action=len(rules["actions"]), tick=0,
                             state=current, ok=True), "Initial state")
    table = {(s, a): (ok, t) for s, a, ok, t in rules["rows"]}
    steps = []
    for index, row in enumerate(chain[1:], 1):
        action = row["action"]
        require(row["source"] == current and row["tick"] == index and (current, action) in table,
                "Malformed trace prefix")
        ok, target = table[current, action]
        flip = mutated and [current, action] == rules["mutate"]
        require(row["state"] == target and row["ok"] == (ok != flip), "Unmapped transition")
        require(flip == (index == len(chain) - 1), "Expected first difference on the final step")
        steps.append({"from": current, "action": action, "ok": row["ok"], "to": target})
        current = target
    return {"id": rules["id"], "kind": "injected", "initial": rules["initial"], "steps": steps}


def command(backend, depth):
    if backend == "tlc":
        default = ROOT / ".work/tools/tla2tools-v1.8.0.jar"
        jar = Path(os.getenv("TLA2TOOLS", default)).expanduser().resolve()
        require(sha256(jar.read_bytes()).hexdigest() in TLC_DIGESTS, "Unexpected TLC jar")
        return ["java", "-Xmx512m", "-XX:ActiveProcessorCount=2", "-XX:+UseParallelGC",
                "-jar", str(jar), "-workers", "1", "-noGenerateSpecTE",
                "-dumpTrace", "json", "counterexample.json", "Bridge.tla"]
    exe = os.environ.get("APALACHE", "apalache-mc")
    return [str(Path(exe).resolve()) if "/" in exe else exe, "check", "--init=Init", "--next=Next",
            "--inv=Consistent", f"--length={depth}", "Bridge.tla"]


def launch(cmd, folder, timeout):
    env = dict(os.environ, JVM_ARGS="-XX:ActiveProcessorCount=2 -Xmx1024m")
    with (folder / "solver.log").open("wb") as log:
        process = subprocess.Popen(cmd, cwd=folder, env=env, start_new_session=True,
                                   stdout=log, stderr=subprocess.STDOUT)
        try:
            return process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            return None


def classify(backend, code, log, depth):
    if code is None:
        return "timeout"
    if backend == "tlc":
        if code == 0 and "Model checking completed. No error has been found" in log:
            return "bounded-safe"
        if code == 12 and "Invariant Consistent is violated" in log:
            return "counterexample"
    else:
        if (code == 0 and "The outcome is: NoError" in log and
                re.search(rf"Checker reports no error up to computation length {depth}\b", log)):
            return "bounded-safe"
        if code == 12 and "Checker has found an error" in log:
            return "counterexample"
    if code == 0 or re.search("outcome is: (unknown|inconclusive)|solver returned unknown", log, re.I):
        return "unknown"
    return "error"


def check(backend, rules, model, depth, mutated, out, timeout):
    directory = Path(mkdtemp(prefix=f"{backend}-", dir=out))
    (directory / "rules.json").write_bytes(encode(rules))
    (directory / "Bridge.tla").write_bytes(model)
    if backend == "tlc":
        (directory / "Bridge.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Consistent\n")
    row = dict(backend=backend, depth=depth, mutated=mutated, status="error", version="unreported",
               input_sha256=sha256(model).hexdigest(), rules_sha256=sha256(encode(rules)).hexdigest(),
               command=[], first_difference=None, trace=None, artifacts=directory.name)
    start = monotonic_ns()
    try:
        row["command"] = command(backend, depth)
        code = launch(row["command"], directory, timeout)
        row["exit_code"] = code
        log = (directory / "solver.log").read_text(errors="replace")
        version = re.search(r"TLC2 Version ([^\n]+)|APALACHE version: ([\w.+-]+)", log)
        if version:
            row["version"] = version[1] or version[2]
        status = classify(backend, code, log, depth)
        if status == "counterexample":
            if backend == "tlc":
                raw = directory / "counterexample.json"
            else:
                [raw] = (directory / "_apalache-out").rglob("violation.itf.json")
            trace = convert(rules, depth, mutated, backend, json.loads(raw.read_bytes()))
            (directory / "trace.json").write_bytes(encode(trace))
            row.update(trace=f"{directory.name}/trace.json", first_difference=len(trace["steps"]) - 1)
        row["status"] = status
    except (KeyError, TypeError, ValueError, OSError) as exc:
        row["error"] = str(exc)
    row["elapsed_ms"] = (monotonic_ns() - start) // 1_000_000
    (directory / "result.json").write_bytes(encode(row))
    return row


def compare(rules: dict, depth: int, mutated: bool, out: Path, timeout: int) -> list[dict]:
    """Pair two independent checks with byte-identical TLA+ modules."""
    require(type(timeout) is int and timeout > 0, "Timeout must be a positive number of seconds")
    model = specification(rules, depth, mutated).encode()
    out.mkdir(parents=True, exist_ok=True)
    return [check(b, rules, model, depth, mutated, out, timeout) for b in ("tlc", "apalache")]
