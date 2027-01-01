"""Inspect an offline property and evidence index without invoking a solver."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

if __package__:
    from . import contract as c, properties
else:
    import contract as c
    import properties

ROOT = Path(__file__).resolve().parents[2]
RULES = "Projects/Hyperliquid/Rules/Model.lean"
# The profile fixes the complete inventory independently of the supplied report.
PROFILES = {
    "Goat": ("Composition/BitVM/Transitions/rules.json", "stutter rollback Ok Tick Arg_entry Obs_gatewaySats"),
    "Metis": ("Composition/Metis/Transitions/rules.json", "stutter rollback Ok Tick Obs_refunded"),
    "Funding": ("Projects/Hyperliquid/Semantics/Model.lean", "floor direction"),
    "Margin": (RULES, "boundary deduction"),
    "Liquidation": (RULES, "boundary backstop"),
}
NORMAL = {"equivalence", "samples", "symbolic"}
THEOREMS = "parsed valid exact_syntax computes correspondence business_true safe meaning evaluated unsat"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BACKENDS = {"z3", "cvc5"}


class Stale(ValueError):
    pass


def inventory(profile):
    if profile is None:
        return []
    positive = ["equivalence"] if profile in ("Goat", "Metis") else ["symbolic", "samples"]
    return [f"{profile}/{case}" for case in positive + PROFILES[profile][1].split()]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def file(root, rel):
    c.string(rel, r"[A-Za-z0-9_.+/\-]+")
    p = root/rel
    c.require(not Path(rel).is_absolute() and ".." not in Path(rel).parts
              and p.resolve().is_relative_to(root), f"Unsafe path {rel}")
    return p


def check_revision(root, report, catalog):
    c.version(report)
    c.require(report["status"] == "passed", "Unsuccessful verification run")
    revision = report["revision"]
    c.string(revision, c.SHA)
    current = os.getenv("SHA")
    if (root/".git").exists():
        current = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if not current:
        raise Stale("Set SHA to the archive's verification commit")
    if current != revision:
        raise Stale("Verification revision changed")
    if report["properties"] != {key: p["fingerprint"] for key, p in catalog.items()}:
        raise Stale("Property catalog changed")
    sources = report["sources"]
    for prop in catalog.values():
        if not prop["hashes"].items() <= sources.items():
            raise Stale(f"Missing or changed inputs for {prop['id']}")
    for path, sha in sources.items():
        if digest(file(root, path)) != sha:
            raise Stale(f"Input changed at {path}")


def check_solver(row, folder, name, expected, sha):
    backend = row["backend"]
    c.require(backend in BACKENDS, "Unknown solver")
    raw = c.read(file(folder, f"{backend}.json"))
    c.require(raw["id"] == name and raw["expected"] == expected, "Wrong solver task")
    for key in "backend version input_sha256 status replayed ok witness elapsed_ms".split():
        c.require(json.dumps(row[key], sort_keys=True) == json.dumps(raw[key], sort_keys=True),
                  f"Solver evidence differs at {name}/{backend}/{key}")
    c.string(row["version"], r"[0-9]+(?:\.[0-9]+)+")
    c.require(row["status"] == expected and row["ok"] is True and row["input_sha256"] == sha
              and type(row["elapsed_ms"]) is int and row["elapsed_ms"] >= 0, "Unconfirmed result")
    if expected == "sat":
        w = row["witness"]
        c.require(row["replayed"] is True and isinstance(w, dict) and w
                  and all(type(v) is int for v in w.values()), "Unconfirmed mutation replay")
    else:
        c.require(row["witness"] is None and row["replayed"] is None, "Unexpected witness")


def check_certificate(entry, work, certs, query):
    key, cert = entry["id"], entry["certificate"]
    proof = file(work, "generated-certificates/evidence/"+key)
    record = certs["results"][key]
    c.require(record["input"] == entry["query"] and file(proof, "query.smt2").read_bytes() == query.read_bytes(),
              "Mismatched CPC input")
    c.require(all(record[k] == cert[k] for k in ("query_sha256", "proof_sha256", "steps", "conclusion", "verdict"))
              and cert["verdict"] == "correct" and cert["conclusion"] == "false"
              and type(cert["steps"]) is int and cert["steps"] > 0
              and cert["query_sha256"] == entry["input_sha256"]
              and file(proof, "proof.cpc").stat().st_size > 0
              and cert["proof_sha256"] == digest(proof/"proof.cpc"), "Unconfirmed CPC refutation")


def check_entry(work, key, prop, entry, certs, sources):
    profile, case = key.split("/")
    bridge = profile in ("Goat", "Metis")
    normal = case in NORMAL
    folder = f"transition-semantics/{profile}" if bridge else f"{profile.lower()}-semantics/solver"
    rel = f"{folder}/{case}/query.smt2"
    c.require(entry["project"] == prop["project"] and profile == entry["profile"] == prop["profile"]
              and entry["kind"] == ("normal" if normal else "injected")
              and entry["ir"] == PROFILES[profile][0] and entry["ir"] in sources
              and entry["query"] == rel, f"Wrong binding for {key}")
    query = file(work, rel)
    c.require(query.stat().st_size > 0 and digest(query) == entry["input_sha256"], "Query bytes changed")
    solvers = entry["solvers"]
    c.require(len(solvers) == 2 and {s["backend"] for s in solvers} == BACKENDS, "Need both solvers")
    for solver in solvers:
        check_solver(solver, query.parent, key.replace("/", "-") if bridge else case,
                     "unsat" if normal else "sat", entry["input_sha256"])
    if normal:
        check_certificate(entry, work, certs, query)
        ns = profile + ("Samples" if case == "samples" else "")
        expected = {f"Meaning.{ns}.{suffix}" for suffix in THEOREMS.split()}
    else:
        c.require(entry["certificate"] is None, "Unexpected certificate on mutation")
        expected = {f"Witness.{profile}_{case}_{b}" for b in BACKENDS}
    kernel = entry["kernel"]
    theorems = kernel["theorems"]
    c.require(kernel["status"] == "passed" and expected == theorems.keys()
              and all(isinstance(a, list) and set(a) <= AXIOMS for a in theorems.values())
              and (normal or not any(theorems.values())),
              f"Incomplete proof audit for {key}")
    return dict(entry, status="passed", classification=entry["kind"])


ERRORS = (ValueError, OSError, KeyError, TypeError, AttributeError, subprocess.SubprocessError)


def severity(error):
    if isinstance(error, FileNotFoundError):
        return "missing"
    return "stale" if isinstance(error, Stale) else "failed"


def lookup(root, *, property_id=None, evidence_id=None):
    root = Path(root).resolve()
    work = (root/".work").resolve()
    catalog = properties.load(root)
    owners = {}
    for prop in catalog.values():
        profile = prop["profile"]
        if profile is not None:
            owner = (f"{profile.lower()}-settlement" if profile in ("Goat", "Metis")
                     else f"hyperliquid-{profile.lower()}")
            c.require(profile in PROFILES and prop["id"] == owner
                      and PROFILES[profile][0] in prop["model"], f"Invalid profile binding {profile}")
        for key in inventory(profile):
            c.require(key not in owners, f"Ambiguous evidence {key}")
            owners[key] = prop["id"]
    if evidence_id is not None:
        c.require(property_id is None and evidence_id in owners, "Unknown or conflicting evidence selector")
        property_id = owners[evidence_id]
    if property_id is not None:
        property_id = properties.resolve(catalog, property_id)["id"]
    selected = [catalog[property_id]] if property_id else list(catalog.values())
    groups = [dict(property=p, status="unknown", evidence=[]) for p in selected]
    result = dict(status="unknown", revision=None, properties=groups, problems=[])
    try:
        report = c.read(file(work, "verification/report.json"))
        # The producer replaces the whole report with a small lifecycle marker.
        # Never take a revision, claim or artifact from an unfinished run.
        if report.get("status") in ("pending", "failed", "unverified", "stale"):
            result["status"] = report["status"]
            result["problems"] = [f"Verification report is {report['status']}."]
            for group in groups:
                group["status"] = report["status"]
            return result
        result["revision"] = report.get("revision")
        check_revision(root, report, catalog)
        claims = report.get("claims")
        if "claims" in report:
            c.require(isinstance(claims, dict) and claims.keys() == catalog.keys(), "Incomplete claim audit")
            shared = {}
            for pid, audit in claims.items():
                c.require(isinstance(audit, dict) and audit.keys() == set(catalog[pid]["claims"]),
                          f"Wrong claims for {pid}")
                for theorem, deps in audit.items():
                    c.require(isinstance(deps, list) and set(deps) <= AXIOMS
                              and shared.setdefault(theorem, deps) == deps, f"Invalid claim audit {theorem}")
        entries = {e["id"]: e for e in report["entries"]}
        c.require(len(entries) == len(report["entries"]) and entries.keys() <= owners.keys(),
                  "Duplicate or unregistered evidence")
    except ERRORS as error:
        message = "No verification report found." if isinstance(error, FileNotFoundError) and \
            not (work/"verification/report.json").is_file() else str(error)
        result.update(status=severity(error), problems=[message])
        for group in groups:
            group["status"] = result["status"]
        return result
    for group in groups:
        prop = group["property"]
        if claims is None:
            result["problems"].append(f"{prop['id']} missing public theorem audit")
            continue
        group.update(claims=claims[prop["id"]], status="passed")
        if prop["profile"] is None:
            continue
        try:
            certs = c.read(file(work, "generated-certificates/report.json"))
            c.require(certs["status"] == "correct" and certs["require_all"] is True and certs["absent"] == []
                      and set(certs["results"]) == {k for k in owners if k.split("/")[1] in NORMAL},
                      "Incomplete external certificate audit")
            for key in inventory(prop["profile"]):
                if key not in entries:
                    raise FileNotFoundError(f"Missing evidence {key}")
                item = check_entry(work, key, prop, entries[key], certs, report["sources"])
                if evidence_id is None or key == evidence_id:
                    group["evidence"].append(item)
            group["status"] = "passed"
        except ERRORS as error:
            result["problems"].append(f"{prop['id']} {error}")
            group.update(status=severity(error), evidence=[])
    states = {g["status"] for g in groups}
    result["status"] = next(s for s in ("failed", "stale", "missing", "unknown", "passed") if s in states)
    return result


def display(result):
    print(result["status"], result["revision"] or "revision unavailable")
    for problem in result["problems"]:
        print(problem)
    for group in result["properties"]:
        prop = group["property"]
        print(f"\n{prop['project']} / {prop['id']}  {group['status']}  {prop['label']}")
        print("  related claim checks ", prop["command"])
        for k in ("sources", "locations", "model", "claims", "assumptions"):
            print(f"  {k}  {json.dumps(prop[k], sort_keys=True)}")
        if "claims" in group:
            print("  claim audits ", json.dumps(group["claims"], sort_keys=True))
        for e in group["evidence"]:
            print(f"  {e['id']}  {e['classification']}  {e['status']}")
            print(f"    {e['ir']} -> .work/{e['query']}  {e['input_sha256']}")
            for row in e["solvers"]:
                print(f"    {row['backend']} {row['version']}  {row['status']}  {row['elapsed_ms']} ms")
                if row["replayed"]:
                    print("      replayed injected witness", json.dumps(row["witness"], sort_keys=True))
            if e["certificate"]:
                print("    CPC", e["certificate"]["verdict"], e["certificate"]["steps"], "steps",
                      e["certificate"]["proof_sha256"])
            print("    Lean", json.dumps(e["kernel"]["theorems"], sort_keys=True))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=ROOT, help="checkout or verification archive")
    select = p.add_mutually_exclusive_group()
    select.add_argument("--property", metavar="PROPERTY_ID")
    select.add_argument("--evidence", metavar="EVIDENCE_ID")
    p.add_argument("--json", action="store_true")
    args = p.parse_args()
    try:
        result = lookup(args.root, property_id=args.property, evidence_id=args.evidence)
    except (ValueError, KeyError, OSError, TypeError) as error:
        p.error(str(error))
    if args.json:
        print(json.dumps(result, ensure_ascii=True, sort_keys=True))
    else:
        display(result)
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
