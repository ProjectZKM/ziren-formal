"""Explore properties, model proofs and injected counterexamples offline."""
import argparse
import json
import subprocess
from pathlib import Path

from . import contract as c, evidence as ev, paths, properties

TYPES = ("certificate", "query", "theorem", "solver", "counterexample")
SELECTORS = (*TYPES, "evidence", "source", "model")
STATES = ("pending", "passed", "failed", "stale", "unverified")


def state(status):
    return status if status in STATES else "unverified"


def index(bundle):
    props, artifacts = {}, {}

    def link(kind, uid, status, query=None, **data):
        key = kind, uid
        row = artifacts.setdefault(key, dict(type=kind, id=uid, status=status,
                                            properties=[], queries=[], **data))
        if pid not in row["properties"]:
            row["properties"].append(pid)
        if query and query not in row["queries"]:
            row["queries"].append(query)

    for group in bundle["properties"]:
        p = group["property"]
        pid, status = p["id"], state(group["status"])
        props[pid] = dict(p, status=status, scope=p.get("scope", "model"), production="unknown")
        claims = group.get("claims", {})
        for name in p["claims"]:
            claim_status = "passed" if name in claims else "unverified" if status == "passed" else status
            link("theorem", name, claim_status, axioms=claims.get(name))
        if not group["evidence"]:
            # Withhold stale or invalid solver payloads. Only expose expected slots.
            for query in ev.inventory(p["profile"]):
                link("query", query, status, query)
                if query.split("/")[1] in ev.NORMAL:
                    link("certificate", query, status, query)
            continue
        for entry in group["evidence"]:
            query, kind = entry["id"], entry["kind"]
            link("query", query, status, query, classification=kind, path=entry["query"],
                 ir=entry["ir"], input_sha256=entry["input_sha256"])
            if entry["certificate"]:
                cert = entry["certificate"]
                link("certificate", cert["proof_sha256"], status, query,
                     path=f"generated-certificates/evidence/{query}/proof.cpc", **cert)
            if kind == "injected":
                link("counterexample", query, status, query, classification=kind,
                     replayed=True, witnesses={s["backend"]: s["witness"] for s in entry["solvers"]})
            for name, axioms in entry["kernel"]["theorems"].items():
                link("theorem", name, status, query, axioms=axioms)
            for solver in entry["solvers"]:
                link("solver", f"{query}/{solver['backend']}", status, query,
                     backend=solver["backend"], version=solver["version"], verdict=solver["status"],
                     elapsed_ms=solver["elapsed_ms"], replayed=solver["replayed"])
    return props, list(artifacts.values())


def source_impact(root, checkout, data):
    """Keep unregistered dependencies visible as candidates, including their rechecks."""
    from . import source_scope, upstream_symbols
    catalog = properties.load(root) if data["pins"] else {}
    original_status = data["status"]
    upstream_symbols.enrich(checkout, catalog, data)
    rows = {p["id"]: p for p in data["properties"]}
    for edge in data["dependencies"]:
        if len(edge["chain"]) == 1:
            continue
        reason = "source dependency: " + " -> ".join(edge["chain"])
        for pid in edge["properties"]:
            if pid not in rows:
                prop = catalog[pid]
                profile = prop["profile"]
                if profile and profile not in ev.PROFILES:
                    data["unknown"].append(f"No query inventory for {profile}")
                    profile = None
                queries = sorted(ev.inventory(profile))
                obligations = dict(
                    public_theorems=sorted(prop["claims"]),
                    solver=[q+"/"+b for q in queries for b in sorted(ev.BACKENDS)],
                    certificates=[q for q in queries if q.split("/")[1] in ev.NORMAL],
                    witness_replay=[q for q in queries if q.split("/")[1] not in ev.NORMAL])
                rows[pid] = dict(id=pid, project=prop["project"], command=prop["command"],
                                 reasons=[], invalidated=sorted(prop["claims"] + queries),
                                 obligations=obligations)
            if reason not in rows[pid]["reasons"]:
                rows[pid]["reasons"].append(reason)
    data["properties"] = [rows[k] for k in sorted(rows)]
    if rows:
        generated = "make check-generated-evidence"
        commands = set(data["commands"]) | {row["command"] for row in rows.values()}
        data["commands"] = sorted(commands - {generated}) + [generated]
    if data["unknown"]:
        data["status"] = "unknown"
        if original_status != "unknown":
            data["warnings"].append("Incomplete source mapping. Review the full validation scope.")
    data["source_scope"] = source_scope.analyze(checkout, catalog, data, root=root)
    return data


def inventory(root):
    """Solver lifecycle markers never certify an independent Lean audit."""
    bundle = ev.lookup(root)
    solver = {g["property"]["id"]: g["property"] for g in bundle["properties"]}
    catalog = properties.catalog(root, solver=solver)
    bundle["properties"].extend(
        dict(property=p, status="unverified", evidence=[])
        for p in catalog.values() if "scope" in p)
    return bundle


def run(args):
    root = args.root.resolve()
    if args.command == "units":
        from . import units
        c.require(root == units.ROOT, "run zf units from the target formal checkout")
        return units.run(root, argparse.Namespace(**(vars(args) | {"command": args.action})))
    if args.command == "audit":
        from . import verify
        return verify.audit(root, args)
    if args.command == "verify":
        from . import verify
        return verify.run(root, args)
    if args.command == "impact":
        from . import impact, plan
        data = impact.analyze(root, args.commit, base=args.base,
                              repository=args.repository, checkout=args.checkout)
        if data["repository"] == paths.LOCAL:
            from . import local_symbols
            data["syntax"] = local_symbols.enrich(args.checkout or root, data)
        else:
            data = source_impact(root, args.checkout, data)
        request, directory = data, args.checkout
        if args.repository and args.repository != paths.LOCAL and args.receipt:
            from . import upstream_run
            try:
                upstream_run.origin(args.checkout, args.repository)
                revision = impact._git(root, "rev-parse", "HEAD").decode().strip()
                request = upstream_run.project_plan(revision, data, properties.load(root))
                directory = None
                data["source_plan"] = request["source"]
            except (ValueError, OSError, KeyError) as exc:
                data["warnings"].append(str(exc))
        data["plan"] = plan.plan(root, request, checkout=directory,
                                 receipt=args.receipt, expected=args.receipt_sha256,
                                 audit=args.audit, audit_expected=args.audit_sha256)
        return data
    if args.command == "projects":
        projects, _ = c.discover(root/"registry", c.read(root/"sources.json"))
        catalog = properties.catalog(root)
        return dict(projects=[dict(p, property_count=sum(x["project"] == k for x in catalog.values()))
                              for k, p in projects.items()])
    bundle = inventory(root)
    props, artifacts = index(bundle)
    result = dict(report_status=state(bundle["status"]), revision=bundle["revision"], problems=bundle["problems"])
    ids = set(props)
    if args.project:
        projects, _ = c.discover(root/"registry", c.read(root/"sources.json"))
        c.require(args.project in projects, f"Unknown project {args.project}")
        ids = {k for k in ids if props[k]["project"] == args.project}
    if args.command in ("property", "properties"):
        if args.command == "property":
            pid = properties.resolve(props, args.identifier)["id"]
            ids = {pid}
            result["evidence"] = [a for a in artifacts if pid in a["properties"]]
        result["properties"] = [p for k, p in props.items() if k in ids
                                and (not args.status or p["status"] == args.status)]
        return result
    if args.command == "trace":
        kind = next(k for k in SELECTORS if getattr(args, k))
        uid = getattr(args, kind)
        if kind in ("source", "model"):
            matches = paths.trace(props, kind, uid)
            c.require(matches, f"No registered {kind} for {uid}. Coverage is unknown.")
            ids = {m["property"] for m in matches}
            result["matches"] = matches
            result["properties"] = [props[k] for k in sorted(ids)]
            result["evidence"] = [a for a in artifacts if ids.intersection(a["properties"])]
            return result
        hits = [a for a in artifacts if (kind == "evidence" or a["type"] == kind)
                and uid in (a["id"], a.get("input_sha256"))]
        c.require(hits, f"Unknown {kind} {uid}")
        ids = {pid for a in hits for pid in a["properties"]}
        qs = {q for a in hits for q in a["queries"]}
        result["properties"] = [props[k] for k in sorted(ids)]
        result["evidence"] = [a for a in artifacts if a in hits or qs.intersection(a["queries"])]
    else:
        result["evidence"] = [a for a in artifacts if ids.intersection(a["properties"])
                              and (not args.type or args.type == a["type"])
                              and (not args.status or args.status == a["status"])]
    return result


def display_plan(plan):
    print("Property checks", plan["recheck"], "run", plan["reuse"], "reuse",
          "(subject to live audit)" if plan["provisional"] else "")
    if plan.get("fallback"):
        print("Fallback", plan["fallback"])
    if "declarations" in plan:
        print("Compiled dependencies", plan["comparison"])
        for change, names in plan["declarations"].items():
            if names:
                print(" ", change, *names)
    for item in plan["tasks"]:
        print(" ", item["action"], item["id"], item["evidence"], item["command"], item["reason"])
        if item.get("changed_claims"):
            print("   changed roots", *item["changed_claims"])
    print("Separate checks", *plan["separate"])


def display_impact(data):
    print(data["repository"], data["status"])
    print("Base", data["base"] or ("root" if data["status"] != "unknown" else "unknown"))
    print("Target", data["commit"])
    if data["pins"]:
        print("Registered versions", *data["pins"])
    for change in data["changes"]:
        old = change["old_path"]
        print(change["status"], (old+" -> " if old else "")+change["path"])
    for output in data.get("generated", []):
        print("Generated", output["path"], "from", *output["inputs"], "properties", *output["properties"])
    detail = data.get("syntax", {})
    for note in detail.get("fallback", []):
        print(note)
    for sym in detail.get("symbols", []):
        print(sym["change"], sym["name"], sym["path"], "->", *sym["properties"])
        if sym["callers"]:
            print("  callers", *sym["callers"])
    if scope := data.get("source_scope"):
        print("Registered source scope", scope["project"], scope["status"])
        print("  affected", *scope["affected"])
        print("  paths", len(scope["inputs"]), "inputs,", len(scope["excluded"]), "excluded,",
              len(scope["unresolved"]), "unresolved")
        for reason in scope["reasons"]:
            print("  scope gap", reason)
    if data.get("symbols"):
        print("Changed declarations")
        for item in data["symbols"]:
            before, after = [f"L{s[0]}-L{s[1]}" if s else "-" for s in (item["before"], item["after"])]
            print(" ", item["status"], item["kind"], item["name"], item["path"],
                  before, "->", after, *item["properties"])
    if data.get("unregistered"):
        print("Unregistered dependencies", *data["unregistered"])
    for edge in data.get("dependencies", []):
        if len(edge["chain"]) > 1:
            print("Import path", edge["revision"], " -> ".join(edge["chain"]), *edge["properties"])
            for ref in edge["references"]:
                print("  lexical reference", f"{ref['path']}#L{ref['line']}", ref["caller"], "->", ref["callee"])
    for prop in data["properties"]:
        print(prop["id"])
        for reason in prop["reasons"]:
            print("  dependency", reason)
        print("  rerun", prop["command"])
        print("  recheck", *prop["invalidated"])
        for key in ("certificates", "witness_replay"):
            if prop["obligations"][key]:
                print(" ", key, *prop["obligations"][key])
    if data["commands"]:
        print("Suggested checks")
        for cmd in data["commands"]:
            print(" ", cmd)
    for reason in data["unknown"]:
        print("Unknown", reason)
    display_plan(data["plan"])
    for warning in data["warnings"]:
        print("Warning", warning)


def display(data, detailed):
    if data.get("revision"):
        print("Revision", data["revision"])
    for problem in data.get("problems", []):
        print(problem)
    for m in data.get("matches", []):
        version = m["revision"] or ("sha256=" + m["sha256"])
        print(m["kind"], m["repository"], version, m["path"], "->", m["property"], m["reason"])
    for p in data.get("projects", []):
        print(p["id"], p["label"], f"({p['property_count']} properties)")
    for p in data.get("properties", []):
        print(p["id"], p["status"], p["label"], *p["aliases"])
        if detailed:
            print(" ", p["scope"], "· Production correspondence unknown.")
            for k in ("sources", "locations", "model", "assumptions", "claims", "command"):
                print(" ", k, json.dumps(p[k], ensure_ascii=True))
    for a in data.get("evidence", []):
        print(a["type"], a["id"], a["status"], *a["properties"], *a["queries"])
        if detailed:
            print(" ", json.dumps({k:v for k,v in a.items()
                                    if k not in ("id", "type", "status", "properties", "queries")}))


def main():
    common = argparse.ArgumentParser(add_help=False, argument_default=argparse.SUPPRESS)
    common.add_argument("--root", type=Path)
    common.add_argument("--json", action="store_true")
    parser = argparse.ArgumentParser(description=__doc__, parents=[common])
    parser.set_defaults(project=None, status=None)
    commands = parser.add_subparsers(required=True, dest="command")
    from . import units
    units.arguments(commands.add_parser("units", parents=[common],
                    help="plan or check theorem audits and generated queries"), "action")
    commands.add_parser("projects", parents=[common])
    from . import status
    status.arguments(commands.add_parser("status", parents=[common],
                                        help="read registered obligations and verification evidence"))
    impact = commands.add_parser("impact", parents=[common],
                                 help="compare two committed snapshots without fetching")
    impact.add_argument("--commit", required=True, help="target commit SHA")
    impact.add_argument("--base", help="comparison SHA (defaults to first parent)")
    impact.add_argument("--repository", help="upstream owner/repository")
    impact.add_argument("--checkout", type=Path, help="local upstream Git checkout")
    impact.add_argument("--audit", type=Path, help="trusted target audit.json from zf audit")
    impact.add_argument("--audit-sha256", help="independent digest of the target audit")
    audit = commands.add_parser("audit", parents=[common], help="compile and audit claims without running project checks")
    audit.add_argument("--commit")
    audit.add_argument("--output", type=Path)
    verify = commands.add_parser("verify", parents=[common], help="run registered checks in this trusted checkout")
    verify.add_argument("--commit")
    verify.add_argument("--base")
    verify.add_argument("--repository", help="compare upstream commits at the registered pin")
    verify.add_argument("--checkout", type=Path, help="read-only upstream Git checkout")
    verify.add_argument("--output", type=Path)
    verify.add_argument("--full", action="store_true")
    for action in (verify, impact):
        action.add_argument("--receipt", type=Path, help="trusted baseline receipt.json")
        action.add_argument("--receipt-sha256", help="independent digest of the baseline receipt")
    commands.add_parser("property", parents=[common]).add_argument("identifier")
    for name in ("properties", "evidence"):
        listing = commands.add_parser(name, parents=[common])
        listing.add_argument("--project")
        listing.add_argument("--status", choices=STATES)
    listing.add_argument("--type", choices=TYPES)
    trace = commands.add_parser("trace", parents=[common]).add_mutually_exclusive_group(required=True)
    for kind in SELECTORS:
        trace.add_argument("--"+kind)
    args = parser.parse_args(namespace=argparse.Namespace(root=ev.ROOT, json=False))
    try:
        if args.command == "status":
            return status.watch(args, inventory)
        data = run(args)
    except (ValueError, OSError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.error(str(error))
    if args.json:
        print(json.dumps(data, sort_keys=True))
    elif args.command == "units":
        if "source" in data:
            source = data["source"]
            print("Upstream", source["repository"], source["base"], source["target"])
            print("Registered scope", source["scope"], "fallback", source["fallback"],
                  "overall impact", source["impact"], "formal revision", data["formal_revision"])
        for key, item in data["units"].items():
            print(item["action"], key, item["reason"], item.get("origin", ""))
        print(data["status"], len(data["units"]), "units")
        if "receipt" in data:
            print(data["receipt"], data["receipt_sha256"])
    elif args.command == "audit":
        print("Audited", len({n for p in data["proofs"].values() for n in p}), "claims",
              data["commit"], data["audit"], data["audit_sha256"])
    elif args.command == "verify":
        if "source" in data:
            source = data["source"]
            print("Upstream", source["repository"], source["base"], source["target"])
            print("Registered source coverage", source["scope"], "overall impact", source["impact"])
            print("Binding", source["binding"]["kind"], "formal revision", data["commit"])
        display_plan(data["plan"])
        print(data["status"], data["seconds"], "seconds", data["receipt"], data["receipt_sha256"])
    elif args.command == "impact":
        display_impact(data)
    else:
        display(data, args.command in ("property", "trace"))
    return 1 if args.command == "impact" and data["status"] == "unknown" else 0
