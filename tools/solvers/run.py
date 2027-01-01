"""Run project obligations and compare all backends within a task family."""
import argparse
from functools import partial
from importlib.util import spec_from_file_location, module_from_spec
import json
from pathlib import Path
from runner import linear
import bridge_queries

ROOT = Path(__file__).resolve().parents[2]


def module(path):
    spec = spec_from_file_location("obligations", path)
    m = module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def bridge_inputs(base):
    for project in ("BitVM", "Metis"):
        path = base/"Composition"/project/"Transitions"/"rules.json"
        if not path.is_file():
            raise SystemExit(f"Missing transition export {path}. See the bridge adapter prerequisites.")
        yield project, path, json.loads(path.read_bytes())


def tasks(args):
    for path in sorted(ROOT.glob("Projects/*/queries.py")):
        adapter = module(path)
        yield path.parent.name, adapter.cases(), adapter.replay
    if args.bridges:
        for project, _, rules in bridge_inputs(args.rules_root):
            yield project, bridge_queries.cases(rules), partial(bridge_queries.replay, rules)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT/".work/solvers")
    parser.add_argument("--timeout", type=int, default=15)
    parser.add_argument("--memory", type=int, default=1024)
    parser.add_argument("--bridges", action="store_true", help="Require GOAT and Metis transition exports")
    parser.add_argument("--rules-root", type=Path, default=ROOT)
    parser.add_argument("--bounded", action="store_true", help="Also require TLC and Apalache")
    parser.add_argument("--native", action="store_true", help="Replay bounded counterexamples with Foundry")
    parser.add_argument("--bounded-timeout", type=int, default=90)
    args = parser.parse_args()
    if args.native and not args.bounded:
        parser.error("--native needs --bounded")
    if args.bounded:
        args.bridges = True
    results = []
    for project, cases, replay in tasks(args):
        for case in cases:
            out = args.out/project/case["id"]
            rows = linear(case, replay, out, args.timeout, args.memory)
            results.extend(rows)
            print(case["id"], *(f"{r['backend']}={r['status']} {r['elapsed_ms']}ms" for r in rows))
    if not results:
        raise SystemExit("No tasks")
    (args.out/"linear.json").write_text(json.dumps(results, indent=2)+"\n")
    if args.bounded:
        from suite import run_suite
        results.extend(run_suite(bridge_inputs(args.rules_root), args.out, args.bounded_timeout, args.native))
    (args.out/"results.json").write_text(json.dumps(results, indent=2)+"\n")
    if not all(r["ok"] for r in results):
        raise SystemExit("Unconfirmed obligations. Inspect results.json.")
    print(f"PASS {len(results)} checks, {sum(r.get('replayed') is True or r.get('replay', {}).get('ok', False) for r in results)} reproduced witnesses")


if __name__ == "__main__":
    main()
