"""Compare the pinned Python ledger with extracted GPU decisions and audit their proofs."""
import ast
from collections import Counter
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

from extract import require, source, translate

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from source import ROOT, WORK, unpack_fleet

HERE = Path(__file__).resolve().parent
THEOREMS = {"eligible", "admission", "replay", "changed", "fresh", "allocated",
            "preserved", "bind_again"}


def record(c):
    require(c.cpus == int(c.cpus), "differential vectors use integral CPU labels")
    return f"⟨{json.dumps(c.holder)}, {int(c.cpus)}, {json.dumps(c.gpus)}, {c.memory_bytes}, {c.disk_bytes}⟩"


def examples(repo, stage):
    """Use the actual lock, JSON codec and atomic write with an injected busy snapshot."""
    sys.path.insert(0, str(repo / "bridge"))
    from fleet_bridge.ledger import Capacity, Claim, Ledger, Need, NoRoom

    class RecordingLedger(Ledger):
        writes = 0

        def _write(self, claim):
            super()._write(claim)
            self.writes += 1

    cap = Capacity(8, ("C", "A", "B", "D"), 100, 100)
    cases = ["import Projects.ZkmFleet.GPU.Generated", "open Fleet.GPU"]
    counts = Counter()
    needs = [Need(gpus=g) for g in range(5)] + [
        Need(gpus=1, cpus=2), Need(gpus=1, memory_bytes=2), Need(gpus=1, disk_bytes=2),
        Need(cpus=9, gpus=1), Need(memory_bytes=2**30, gpus=0), Need(disk_bytes=2**30)]
    for i, (old, busy, replace, need) in enumerate(product(
            [False, True], [[], ["A"], ["C", "B", "D", "extra"]], [False, True], needs)):
        directory = stage / f"ledger-{i}"
        book = Ledger(directory, cap, busy=lambda: set())
        book.claim("other", Need(gpus=1))
        if old:
            book.claim("request", Need(gpus=1))
        book = RecordingLedger(directory, cap, busy=lambda: set(busy))
        before = list(book.claims())
        rows = ", ".join(record(r) for r in before)
        short = need.cpus > cap.cpus or need.memory_bytes > cap.memory_bytes or need.disk_bytes > cap.disk_bytes
        snap = f"⟨{json.dumps(cap.gpus)}, [{rows}], {json.dumps(busy)}, {str(short).lower()}⟩"
        requested = f"⟨{need.cpus}, {need.gpus}, {need.memory_bytes}, {need.disk_bytes}⟩"
        try:
            result = book.claim("request", need, replace=replace)
        except NoRoom:
            outcome = ".noRoom"
        except ValueError:
            outcome = ".conflict"
        else:
            require(book.get("request") == result, "wrong persisted result")
            outcome = (".write " if book.writes else ".replay ") + record(result)
        if not book.writes:
            require(all(book.get(r.holder) == r for r in before) and
                    len(list(book.claims())) == len(before), "non-write changed the ledger")
        counts[outcome.split()[0]] += 1
        cases.append(f'example : claim {snap} "request" {requested} {str(replace).lower()} = {outcome} := by decide +kernel')
    require(len(counts) == 4, "missing claim branch")
    # Recovery has its own interface and is deliberately outside the admission proofs.
    recovery = Ledger(stage / "recovery", cap, busy=lambda: {"A"})
    observed = Claim(holder="running", gpus=["A"])
    require(recovery.adopt(observed) == observed and
            recovery.adopt(Claim(holder="running", gpus=["B"])) == observed, "adoption changed")
    return "\n".join(cases) + "\n", counts


def audit(text):
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    entries = re.findall(r"^'Fleet\.GPU\.([^']+)' depends on axioms: \[([^\]]*)\]$", text, re.MULTILINE)
    require(len(entries) == len(THEOREMS) and set(dict(entries)) == THEOREMS, "incomplete GPU audit")
    for name, axioms in entries:
        require({a.strip() for a in axioms.split(",")} <= allowed, f"unexpected axioms in {name}")


def run(stage):
    repo = unpack_fleet(stage)
    tree = source(repo)
    generated = translate(tree)
    require(generated == translate(ast.parse(ast.unparse(tree))), "formatting-dependent extraction")
    require(generated == (HERE / "Generated.lean").read_text(), "stale GPU extraction")
    path = stage / HERE.relative_to(ROOT)
    path.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))

    def compile_module(name, code=None, negative=False):
        src = path / f"{name}.lean"
        src.write_text(code if code is not None else (HERE / src.name).read_text())
        result = subprocess.run(["lean", "-o", src.with_suffix(".olean"), src.relative_to(stage)],
                                cwd=stage, env=env, text=True, stdout=subprocess.PIPE)
        if negative:
            require(result.returncode != 0 and "Policy.lean:" in result.stdout and
                    "Did not find an occurrence" in result.stdout, result.stdout)
        else:
            if result.returncode:
                print(result.stdout)
            result.check_returncode()
        return result.stdout

    compile_module("Model")
    compile_module("Generated", generated)
    compile_module("Policy")
    compile_module("Invariant")
    output = compile_module("Audit")
    print(output, end="")
    audit(output)
    tests, counts = examples(repo, stage)
    compile_module("Examples", tests)
    print(f"PASS {sum(counts.values())} Python and Lean decisions {dict(counts)}")

    [condition] = [n for n in ast.walk(tree) if isinstance(n, ast.Compare)
                   and isinstance(n.ops[0], ast.NotIn) and isinstance(n.comparators[0], ast.Name)
                   and n.comparators[0].id == "foreign"]
    condition.ops[0] = ast.In()
    changed = translate(tree)
    require(generated != changed, "mutation missing from extraction")
    compile_module("Generated", changed)
    compile_module("Policy", negative=True)
    print("PASS reformatting and changed membership controls")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as temp:
        run(Path(temp))
