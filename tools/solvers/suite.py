"""Bounded checks on finite projections and independent first-difference replay."""
import json
import subprocess
from pathlib import Path
from bounded import compare
from runner import CAPABILITIES

ROOT = Path(__file__).resolve().parents[2]


def replay(project, path, folder, row, native, limit):
    # Never execute an adapter from a user-supplied data directory.
    script = ROOT/"Composition"/project/"Transitions/adapter.py"
    argv = ["lake", "env", "python3", str(script), "replay", str(path.resolve()),
            str((folder/row["trace"]).resolve())]
    if native:
        argv.append("--native")
    try:
        r = subprocess.run(argv, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, timeout=limit)
        (folder/row["artifacts"]/"replay.log").write_text(r.stdout)
        observed = json.loads(r.stdout.splitlines()[-1])
        ok = r.returncode == 0 and all(type(observed[k]) is int and observed[k] == row["first_difference"]
                                      for k in (["lean", "foundry"] if native else ["lean"]))
        return dict(ok=ok, differences=observed, command=argv)
    except (KeyError, IndexError, ValueError, OSError, subprocess.TimeoutExpired) as exc:
        return dict(ok=False, error=str(exc), command=argv)


def run_suite(inputs, out, timeout, native):
    evidence = []
    for project, path, rules in inputs:
        for depth in (1, 3):
            for changed in (False, True):
                folder = out/project/f"depth-{depth}-{'mutation' if changed else 'baseline'}"
                expected = "counterexample" if changed and depth == 3 else "bounded-safe"
                rows = compare(rules, depth, changed, folder, timeout)
                paired = (tuple(x["backend"] for x in rows) == CAPABILITIES["bounded"] and
                          len({x["input_sha256"] for x in rows}) == 1)
                for r in rows:
                    r.update(id=project, expected=expected, timeout_s=timeout,
                             case=str(folder.relative_to(out)))
                    r["ok"] = paired and r["status"] == expected and r["version"] != "unreported"
                    if r["status"] == "counterexample":
                        r["replay"] = replay(project, path, folder, r, native, max(180, timeout))
                        r["ok"] &= r["first_difference"] == 1 and r["replay"]["ok"]
                    print(project, depth, "injected" if changed else "reference", r["backend"],
                          r["status"], r["elapsed_ms"], "ms", r["first_difference"], flush=True)
                evidence.extend(rows)
    (out/"bounded.json").write_text(json.dumps(evidence, indent=2)+"\n")
    return evidence
