"""Read-only project status from the registry and validated evidence groups."""
from collections import Counter
from datetime import datetime, timezone
import json
from pathlib import Path
import time

from . import contract as c


def arguments(parser):
    parser.add_argument("project", nargs="?")
    parser.add_argument("--runs", type=Path, help="explicit receipt manifest")
    parser.add_argument("--remote", help="read the manifest directory over SSH on this host")
    parser.add_argument("--watch", action="store_true", help="refresh every ten seconds")
    parser.add_argument("--pending", action="store_true", help="show outstanding obligations only")
    parser.add_argument("--assumptions", action="store_true", help="include the premises for each property")


def snapshot(args, bundle):
    root = args.root.resolve()
    projects, components = c.discover(root/"registry", c.read(root/"sources.json"))
    c.require(args.project is None or args.project in projects, f"Unknown project {args.project}")
    from . import runs
    receipts, host = getattr(args, "runs", None), getattr(args, "remote", None)
    c.require(not host or receipts, "--remote requires --runs")
    tasks = runs.attach(root, receipts, host, args.project, bundle) if receipts else []
    rows = []
    for key, project in sorted(projects.items()):
        if args.project and args.project != key:
            continue
        obligations = []
        for group in bundle["properties"]:
            p = group["property"]
            if p["project"] != key:
                continue
            status = group["status"]
            if status == "unknown":
                status = "unverified"
            claims = group.get("claims", {})
            if status == "passed" and set(claims) != set(p["claims"]):
                status = "unverified"
            item = dict(id=p["id"], label=p["label"], status=status, scope=p.get("scope", "model"),
                        production="unknown", component=p["component"], claims=p["claims"],
                        audit=p["audit"], command=p["command"], locations=p["locations"],
                        model=p["model"], fingerprint=p["fingerprint"])
            if status == "passed":
                item["axioms"] = claims
                if "receipt" in group:
                    item["receipt"] = group["receipt"]
            if args.assumptions:
                item["assumptions"] = p["assumptions"]
            obligations.append(item)
        counts = Counter(p["status"] for p in obligations)
        total = len(obligations)
        remaining = total - counts["passed"]
        if not total:
            state = "unregistered"
        elif not remaining:
            state = "passed"
        else:
            state = next((k for k in ("failed", "stale", "pending", "missing") if counts[k]),
                         "unverified")
        if args.pending:
            if total and not remaining:
                continue
            obligations = [p for p in obligations if p["status"] != "passed"]
        rows.append(dict(id=key, label=project["label"], scope=project["scope"],
                         limits=project["limits"], status=state, registered=total,
                         passed=counts["passed"], outstanding=remaining if total else None,
                         counts=dict(counts), properties=obligations, sources=c.pins(project, components)))
    return dict(schema_version=1, observed_at=datetime.now(timezone.utc).isoformat(),
                origin="local", solver_revision=bundle["revision"], problems=bundle["problems"],
                projects=rows, remote=host, tasks=[r for r in tasks
                    if not args.pending or r["status"] != "passed"])


def display(data, details):
    print("Local evidence", data["observed_at"], "solver revision", data["solver_revision"] or "unknown")
    for t in data["tasks"]:
        progress = f"{t.get('completed', 0)}/{t.get('planned') or '?'} finished"
        print(t["origin"], t["id"], t["revision"], t["status"], progress,
              "exit", t.get("exit_code"), "elapsed", t.get("elapsed_seconds"), "s",
              "updated", t.get("updated", "unknown"))
        if t.get("reason") or t.get("stage"):
            print(" ", t.get("reason") or t["stage"])
    for msg in data["problems"]:
        print("  Solver evidence", msg)
    for project in data["projects"]:
        n = project["registered"]
        progress = f"{project['passed']}/{n} registered checks passed" if n else "no registered properties"
        print(project["id"], project["label"], project["status"], progress)
        if not details:
            continue
        print("  Scope", project["scope"])
        print("  Limits", project["limits"])
        for component, sources in project["sources"].items():
            print(" ", component, *[f"{repo}@{rev}" for repo, rev in sources.items()])
        for prop in project["properties"]:
            print(" ", prop["id"], prop["status"], prop["scope"], prop["label"])
            print("    Claims", *prop["claims"])
            print("    Check", prop["command"])
            for premise in prop.get("assumptions", []):
                print("    Assumes", premise)


def watch(args, inventory):
    try:
        while True:
            data = snapshot(args, inventory(args.root.resolve()))
            if args.json:
                print(json.dumps(data, sort_keys=True), flush=True)
            else:
                display(data, args.project or args.assumptions or args.pending)
                if args.watch:
                    print(flush=True)
            if not args.watch:
                return 0
            time.sleep(10)
    except KeyboardInterrupt:
        return 130
