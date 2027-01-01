"""Run the same obligation through each supported backend and retain independent evidence."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

WORKER = Path(__file__).with_name("worker.py")
CAPABILITIES = {"linear": ("z3", "cvc5"), "bounded": ("tlc", "apalache")}


def timed(cmd, body, timeout):
    start = perf_counter_ns()
    try:
        p = subprocess.run(cmd, input=body, text=True, capture_output=True, timeout=timeout)
        if p.returncode:
            row = dict(status="error", error=p.stderr[-1024:], returncode=p.returncode)
        else:
            row = json.loads(p.stdout)
            if row.get("status") not in ("sat", "unsat", "unknown"):
                raise ValueError("missing solver verdict")
    except subprocess.TimeoutExpired:
        row = dict(status="timeout")
    except (OSError, ValueError) as exc:
        row = dict(status="error", error=str(exc))
    row.update(elapsed_ms=(perf_counter_ns()-start)//1_000_000, command=[str(x) for x in cmd])
    return row


def linear(task, replay, out, timeout=15, memory=1024):
    if timeout <= 0 or memory < 128:
        raise ValueError("invalid budget")
    out.mkdir(parents=True, exist_ok=True)
    body = task["body"]
    (out/"query.smt2").write_text(body)
    digest = sha256(body.encode()).hexdigest()

    def execute(backend):
        cmd = [sys.executable, WORKER, backend, str(timeout*1000), str(memory), *task["variables"]]
        row = timed(cmd, body, timeout)
        row.update(id=task["id"], backend=backend, input_sha256=digest, depth=None, timeout_s=timeout,
                   address_space_mib=memory, expected=task["expected"], replayed=None)
        if row["status"] == "sat":
            row["replayed"] = replay(task, row["witness"])
        row["ok"] = row["status"] == row["expected"] and row["status"] in ("sat", "unsat") and (
            row["status"] != "sat" or row["replayed"] is True)
        (out/f"{backend}.json").write_text(json.dumps(row, indent=2)+"\n")
        return row

    with ThreadPoolExecutor(2) as pool:
        return list(pool.map(execute, CAPABILITIES["linear"]))
