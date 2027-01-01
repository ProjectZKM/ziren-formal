"""Generate, exhaust and replay one deterministic finite projection."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from generate import label, lean, require, tla, validate

ROOT = Path(__file__).resolve().parents[2]
# Both release assets were published at the v1.8.0 URL. Fleet pins the first.
DIGESTS = {"649f217632db06cd5ae2f6e4fc82a0ea0872e6471f7b6b59fe19a3e02db5abdf",
           "31fe0a81bb10c68f42b1a3fbfb9b3134122e866bfe6191869291b4d41a55191c"}


def write(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def jar():
    path = Path(os.getenv("TLA2TOOLS", ROOT/".work/tools/tla2tools-v1.8.0.jar")).resolve()
    require(path.is_file(), "Set TLA2TOOLS to the pinned tla2tools.jar")
    require(sha256(path.read_bytes()).hexdigest() in DIGESTS, "Unexpected TLC binary")
    return path


def expected(d, row=None, parity=False):
    if row:
        s, a, ok, t = row
        args = label(d["actions"][a], "args")
    else:
        s = t = d["initial"]
        ok, a, args = True, len(d["actions"]), "initial"
    return dict(source=s, action=a, ok=ok, state=t, tick=parity, arguments=args,
                observation=label(d["states"][t], "values"))


def parse_dump(text):
    for item in re.split(r"^State \d+:\s*\n", text, flags=re.M)[1:]:
        state = {}
        for line in item.strip().splitlines():
            require(line.startswith("/\\ "), "unknown TLC field")
            key, value = line[3:].split(" = ", 1)
            require(key not in state, "duplicate variable")
            state[key] = json.loads(value.lower() if value in ("TRUE", "FALSE") else value)
        yield state


def canon(x):
    return json.dumps(x, sort_keys=True)


def exhaust(d, dump):
    # Also compute the two-colour closure so missing self-loops cannot be hidden.
    reachable = {(d["initial"], False)}
    states = {canon(expected(d))}
    while True:
        frontier = set()
        for s, parity in reachable:
            for row in d["rows"]:
                if row[0] == s:
                    states.add(canon(expected(d, row, not parity)))
                    frontier.add((row[3], not parity))
        if frontier <= reachable:
            break
        reachable |= frontier
    observed = {canon(x) for x in parse_dump(dump)}
    require(observed == states, f"TLC projection differs: {len(observed)} vs {len(states)} states")
    return len(states)


def convert(d, raw):
    """Ignore exact temporal stutters. Every attempted call must flip parity."""
    chain = raw["counterexample"]["state"]
    require(chain and canon(chain[0]) == canon([1, expected(d)]), "unexpected TLC initial state")
    prev = chain[0][1]
    table = {(s, a): (ok, t) for s, a, ok, t in d["rows"]}
    steps = []
    for index, (number, x) in enumerate(chain[1:], 2):
        require(number == index, "missing TLC state")
        if canon(prev) == canon(x):
            continue
        s, a = prev["state"], x["action"]
        require(type(a) is int and (s, a) in table, "unmapped environment action")
        ok, t = table[s, a]
        flipped = [s, a] == d["mutate"]
        require(flipped == (index == len(chain)), "unexpected violation position")
        want = expected(d, (s, a, ok != flipped, t), not prev["tick"])
        require(canon(x) == canon(want), "unmapped state, parameter, parity or observation")
        steps.append({"from": s, "action": a, "ok": x["ok"], "to": t})
        prev = x
    require(steps and [steps[-1]["from"], steps[-1]["action"]] == d["mutate"], "no counterexample")
    return {"injected": steps, "control": [*steps[:-1], dict(steps[-1], ok=not steps[-1]["ok"])]}


def tlc(d, out, inject):
    name = "injected" if inject else "baseline"
    with TemporaryDirectory() as tmp:
        wd = Path(tmp)
        (wd/"Bridge.tla").write_text(tla(d))
        config = f"SPECIFICATION Spec\nCONSTANT Inject = {str(inject).upper()}\nINVARIANT Consistent\n"
        (wd/"Bridge.cfg").write_text(config)
        (out/f"{name}.cfg").write_text(config)
        r = subprocess.run(["java", "-Xmx512m", "-XX:+UseParallelGC", "-jar", str(jar()),
                            "-workers", "1", "-noGenerateSpecTE", "-dump", "all",
                            "-dumpTrace", "json", "trace.json", "Bridge.tla"],
                           cwd=wd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
        (out/f"{name}.log").write_text(r.stdout)
        if inject:
            require(r.returncode == 12 and "Invariant Consistent is violated" in r.stdout, r.stdout[-1500:])
            raw = json.loads((wd/"trace.json").read_bytes())
            write(out/"counterexample.json", raw)
            return convert(d, raw)
        require(r.returncode == 0 and "Model checking completed. No error has been found" in r.stdout,
                r.stdout[-1500:])
        return exhaust(d, (wd/"all.dump").read_text())


def compile_lean(d, out, cases):
    path = out/"Bridge.lean"
    path.write_text(lean(d, cases))
    audit = subprocess.check_output(["lean", "-DwarningAsError=true", str(path)], text=True, timeout=120)
    (out/"lean.log").write_text(audit)
    lines = ["'rollback' does not depend on any axioms", "init " + expected(d)["observation"]]
    for row in sorted(d["rows"]):
        x = expected(d, row)
        lines.append(" ".join([label(d["states"][row[0]], "values"), x["arguments"],
                              str(x["ok"]).lower(), x["observation"]]))
    require(audit.splitlines() == lines, "Lean projection or rollback audit changed")


def run(out, adapter=None, native=False):
    rules = out/"rules.json"
    if adapter:
        subprocess.run([sys.executable, adapter, "export", rules], check=True)
    d = json.loads(rules.read_bytes())
    validate(d)
    (out/"Bridge.tla").write_text(tla(d))
    size = tlc(d, out, False)
    cases = tlc(d, out, True)
    compile_lean(d, out, cases)
    evidence = {}
    for kind, steps in cases.items():
        path = out/f"{kind}.json"
        write(path, dict(id=d["id"], initial=d["initial"], kind=kind, steps=steps))
        idx = len(steps)-1 if kind == "injected" else None
        evidence[kind] = {"generated": idx}
        if adapter:
            cmd = [sys.executable, adapter, "replay", rules, path] + (["--native"] if native else [])
            data = subprocess.check_output(cmd, text=True)
            (out/f"{kind}-replay.log").write_text(data)
            result = json.loads(data.splitlines()[-1])
            for backend in (["lean", "foundry"] if native else ["lean"]):
                require(backend in result and canon(result[backend]) == canon(idx), f"{kind} {backend} {result}")
            evidence[kind].update(result)
    summary = dict(project=d["id"], transitions=len(d["rows"]), states=size,
                   ruleDigest=sha256(rules.read_bytes()).hexdigest(), tlc=sha256(jar().read_bytes()).hexdigest(),
                   audit="rollback without axioms", firstDifference=evidence)
    write(out/"report.json", summary)
    print(json.dumps(summary))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--adapter", type=Path)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.native and not args.adapter:
        parser.error("--native needs a project adapter")
    args.out.mkdir(parents=True, exist_ok=True)
    run(args.out.resolve(), args.adapter, args.native)
