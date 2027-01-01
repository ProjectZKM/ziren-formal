"""Project obligation runner. All adapters and scripts come from this repository."""
import argparse
from importlib.util import spec_from_file_location, module_from_spec
import json
from pathlib import Path
from runner import linear

ROOT = Path(__file__).resolve().parents[2]


def module(path):
    spec = spec_from_file_location("obligations", path)
    m = module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT/".work/solvers")
    parser.add_argument("--timeout", type=int, default=15)
    parser.add_argument("--memory", type=int, default=1024)
    args = parser.parse_args()
    results = []
    for path in sorted(ROOT.glob("Projects/*/queries.py")):
        adapter = module(path)
        for case in adapter.cases():
            out = args.out/path.parent.name/case["id"]
            rows = linear(case, adapter.replay, out, args.timeout, args.memory)
            results.extend(rows)
            print(case["id"], *(f"{r['backend']}={r['status']} {r['elapsed_ms']}ms" for r in rows))
    if not results:
        raise SystemExit("No tasks")
    (args.out/"linear.json").write_text(json.dumps(results, indent=2)+"\n")
    if not all(r["ok"] for r in results):
        raise SystemExit("Unconfirmed obligations. Inspect linear.json.")
    print(f"PASS {len(results)} checks, {sum(r['replayed'] is True for r in results)} reproduced witnesses")


if __name__ == "__main__":
    main()
