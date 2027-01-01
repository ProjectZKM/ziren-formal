"""Inspect settlement timelines offline. No RPC, GitHub or prover access."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

import contract as c

ADAPTERS = Path(__file__).resolve().parents[2]/"registry/settlements"


def compare(record):
    """Return the first unequal field in trace order. Controls are separate."""
    def frames():
        for i, step in enumerate(record["history"]):
            yield "history", i, step
        for number, run in enumerate(record["schedules"]):
            if "send" in run:
                yield number, "send", run["send"]
            for i, step in enumerate(run["frames"] + run["retries"]):
                yield number, i, step

    for number, index, frame in frames():
        observed = frame["observed"]
        if observed is None:
            c.require(not record["observed"], "Missing external observation")
            continue
        want = frame["expected"]
        c.require(want.keys() == observed.keys() and want, "Incomplete field set")
        for key, value in want.items():
            if type(value) is not type(observed[key]) or value != observed[key]:
                return dict(schedule=number, step=index, action=frame["action"], field=key,
                            expected=value, observed=observed[key])
    return None


def attach(bundle, key, path):
    """Add evidence only to a dedicated CLI copy. Use local adapter code, never report code."""
    c.require(key in bundle["projects"], f"Unknown project {key}")
    row = bundle["projects"][key]
    c.require("settlement" not in row["evidence"], f"Duplicate settlement for {key}")
    c.require(row["reported_revision"] == row["revision"] and row["reported_sources"] == row["sources"],
              "Rebuild the base project report before attaching results")
    code = ADAPTERS/f"{key}.py"
    c.require(code.is_file(), f"No local settlement adapter for {key}")
    spec = importlib.util.spec_from_file_location(key, code)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    content = path.read_bytes()
    raw = json.loads(content, object_pairs_hook=c.unique)
    c.require(isinstance(raw, dict), "Expected a settlement report")
    stamp = raw.get("verification_revision")
    digest = "sha256:"+hashlib.sha256(content).hexdigest()
    if stamp in (None, "unknown"):
        item = c.evidence("unverified", digest, "Missing verification revision.")
    elif stamp != bundle["revision"] or not module.bound(row, raw):
        item = c.evidence("stale", digest, f"Different verification or source revision at {stamp}.")
    else:
        data = module.normalize(raw)
        c.require(data["schedules"] and data["axioms"], "No schedules or theorem evidence")
        difference = compare(data)
        state = "failed" if difference else "passed" if data["observed"] else "available"
        message = "Local contract observations." if data["observed"] else "Model only. External evidence unknown."
        item = c.evidence(state, digest, message, data)
    row["project"]["capabilities"].append("settlement")
    row["evidence"]["settlement"] = item


def select(row, schedule=None, controls=False, proofs=False):
    item = row["evidence"].get("settlement")
    if not item:
        return {"status": "unverified", "scope": "No settlement report supplied."}
    result = dict(status=item["status"], evidence=item["origin"], scope=item["message"])
    data = item["data"]
    if data is None:
        return result
    difference = compare(data)
    if difference:
        result["status"] = "failed"
    elif not data["observed"] and result["status"] == "passed":
        result["status"] = "available"
    result.update(summary=data["summary"], opening=data["opening"], ledger=data["ledger"],
                  observations=data["scope"], first_difference=difference, reproduce=data["command"])
    if data["recovery"]:
        result["recovery"] = data["recovery"]
    if data["history"]:
        result["history_calls"] = len(data["history"])
    if schedule is not None:
        c.require(0 <= schedule < len(data["schedules"]), "Schedule index out of range")
        result["timeline"] = dict(index=schedule, **data["schedules"][schedule])
    if controls:
        result["synthetic_controls"] = data["controls"]
    if proofs:
        result["axioms"] = data["axioms"]
    return result


def display(rows):
    for key, result in rows.items():
        print(f"[{key}] {result['status']}  {result['scope']}")
        for name, value in result.items():
            if name in {"status", "scope"}:
                continue
            print("  "+name+"  "+json.dumps(value, ensure_ascii=True,
                  indent=2 if name in {"timeline", "synthetic_controls", "axioms"} else None))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, default=Path(".work/report.json"))
    parser.add_argument("--attach", action="append", default=[], metavar="PROJECT=FILE")
    parser.add_argument("--save", type=Path, help="Save the separate settlement bundle")
    parser.add_argument("--project", action="append")
    parser.add_argument("--schedule", type=int, help="Zero-based timeline, including any recovery attempts")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--proofs", action="store_true")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        bundle = c.bundle(c.read(args.report))
        for arg in args.attach:
            key, path = arg.split("=", 1)
            attach(bundle, key, Path(path))
        c.bundle(bundle)
        selected = args.project or [k for k,v in bundle["projects"].items() if "settlement" in v["evidence"]]
        if not selected:
            selected = list(bundle["projects"])
        rows = {k: select(bundle["projects"][k], args.schedule, args.controls, args.proofs) for k in selected}
        if args.save:
            c.require(args.save.resolve() != args.report.resolve(), "Use a separate settlement output")
            args.save.write_text(json.dumps(bundle, allow_nan=False, ensure_ascii=True)+"\n")
        if args.json:
            print(json.dumps(rows, ensure_ascii=True))
        else:
            display(rows)
        if any(r["status"] == "failed" for r in rows.values()):
            return 1
        if any(r["status"] not in {"passed", "not_applicable"} for r in rows.values()):
            return 2
    except (ValueError, KeyError, OSError, TypeError) as error:
        parser.error(str(error))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
