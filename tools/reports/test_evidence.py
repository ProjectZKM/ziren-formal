"""Offline joins against the real project registry and synthetic evidence envelopes."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import evidence, properties
from tools.reports.test_properties import stage

REV = "a"*40
PROFILES = {
    "Goat": ("goat-settlement", "Composition/BitVM/Transitions/rules.json",
             "equivalence Arg_entry Obs_gatewaySats Ok Tick rollback stutter"),
    "Metis": ("metis-settlement", "Composition/Metis/Transitions/rules.json",
              "equivalence Obs_refunded Ok Tick rollback stutter"),
    "Margin": ("hyperliquid-margin", "Projects/Hyperliquid/Rules/Model.lean",
               "symbolic samples boundary deduction"),
    "Funding": ("hyperliquid-funding", "Projects/Hyperliquid/Semantics/Model.lean",
                "symbolic samples direction floor"),
    "Liquidation": ("hyperliquid-liquidation", "Projects/Hyperliquid/Rules/Model.lean",
                    "symbolic samples boundary backstop"),
}


def write(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = obj if isinstance(obj, bytes) else json.dumps(obj).encode()
    path.write_bytes(data)
    return sha256(data).hexdigest()


def fixture(root):
    """Exercise the artifact bindings only. No solver, proof or chain access."""
    stage(root)
    catalog = properties.load(root)
    fingerprints = {k: p["fingerprint"] for k, p in catalog.items()}
    hashes = {f: v for p in catalog.values() for f, v in p["hashes"].items()}
    work = root/".work"
    proofs, rows = {}, []
    for name, (pid, ir, names) in PROFILES.items():
        project = catalog[pid]["project"]
        bridge = name in ("Goat", "Metis")
        base = f"transition-semantics/{name}" if bridge else f"{name.lower()}-semantics/solver"
        for case in names.split():
            key = f"{name}/{case}"
            normal = case in ("samples", "symbolic", "equivalence")
            query = f"{base}/{case}/query.smt2"
            data = f"; synthetic {key}\n(assert {'false' if normal else 'true'})\n".encode()
            digest = write(work/query, data)
            cert, solvers, theorems = None, [], {}
            if normal:
                folder = work/"generated-certificates/evidence"/key
                write(folder/"query.smt2", data)
                cert = dict(query_sha256=digest, proof_sha256=write(folder/"proof.cpc", key.encode()),
                            steps=17, conclusion="false", verdict="correct")
                proofs[key] = dict(cert, input=query)
                ns = name + ("Samples" if case == "samples" else "")
                for suffix in ("parsed", "valid", "exact_syntax", "computes", "correspondence",
                               "business_true", "safe", "meaning", "evaluated", "unsat"):
                    theorems[f"Meaning.{ns}.{suffix}"] = ["propext"]
            for backend, version in [("z3", "4.15.4.0"), ("cvc5", "1.3.2")]:
                solver = dict(backend=backend, version=version, elapsed_ms=1, input_sha256=digest,
                              status="unsat" if normal else "sat", replayed=None if normal else True,
                              ok=True, witness=None if normal else {"x": 1})
                solvers.append(solver)
                write((work/query).with_name(backend+".json"),
                      dict(solver, expected=solver["status"], id=f"{name}-{case}" if bridge else case))
                if not normal:
                    theorems[f"Witness.{name}_{case}_{backend}"] = []
            rows.append(dict(id=key, project=project, profile=name, ir=ir, query=query, input_sha256=digest,
                             kind="normal" if normal else "injected", certificate=cert, solvers=solvers,
                             kernel=dict(status="passed", theorems=theorems)))
    write(work/"generated-certificates/report.json",
          dict(status="correct", require_all=True, absent=[], results=proofs))
    return dict(schema_version=1, status="passed", revision=REV, sources=hashes,
                properties=fingerprints, entries=rows,
                claims={pid: {n: [] for n in prop["claims"]} for pid, prop in catalog.items()})


class Traceability(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.work = self.root/".work"
        self.path = self.work/"verification/report.json"
        self.report = fixture(self.root)
        self.rows = {r["id"]: r for r in self.report["entries"]}
        env = patch.dict("os.environ", {"SHA": REV})
        env.start()
        self.addCleanup(env.stop)

    def query(self, key="Goat/equivalence", **kwargs):
        write(self.path, self.report)
        return evidence.lookup(self.root, **(kwargs or {"evidence_id": key}))

    def test_roundtrip(self):
        self.assertEqual(len(self.rows), 25)
        self.assertEqual(sum(e["kind"] == "injected" for e in self.rows.values()), 17)
        for profile, (pid, _, names) in PROFILES.items():
            with self.subTest(profile=profile):
                item = self.query(property_id=pid)
                self.assertEqual(item["status"], "passed", item["problems"])
                row, = item["properties"]
                self.assertEqual({e["id"] for e in row["evidence"]},
                                 {f"{profile}/{case}" for case in names.split()})
                for e in row["evidence"]:
                    self.assertEqual(e["classification"], e["kind"])
                    found = self.query(e["id"])
                    self.assertEqual(found["status"], "passed", found["problems"])
                    reverse, = found["properties"]
                    self.assertEqual(reverse["property"]["id"], pid)
                    self.assertEqual(reverse["evidence"], [e])

    def test_unreported_claims(self):
        del self.report["claims"]
        for pid in self.report["properties"]:
            result = self.query(property_id=pid)
            row, = result["properties"]
            self.assertEqual(row["status"], "unknown")
            self.assertFalse(row["evidence"])

    def test_principal_requires_exact_claims(self):
        catalog = properties.load(self.root)
        claims = {pid: {n: ["propext"] for n in prop["claims"]} for pid, prop in catalog.items()}
        self.report["claims"] = claims
        select = {"property_id": "goat.principal_conservation"}
        passed = self.query(**select)
        self.assertEqual(passed["status"], "passed", passed["problems"])
        self.assertEqual(passed["properties"][0]["claims"], claims["goat-principal"])
        for invalid in [{}, claims["metis-principal"]]:
            with patch.dict(claims, {"goat-principal": invalid}):
                self.assertEqual(self.query(**select)["status"], "failed")
        first = next(iter(claims["goat-principal"]))
        claims["goat-principal"][first] = ["sorryAx"]
        self.assertEqual(self.query(**select)["status"], "failed")

    def test_report_absent_and_incomplete(self):
        self.assertEqual(evidence.lookup(self.root, property_id="metis-settlement")["status"], "missing")
        self.report["entries"].remove(self.rows["Metis/Ok"])
        self.assertEqual(self.query("Metis/equivalence")["status"], "missing")

    def test_unregistered_or_duplicate_evidence(self):
        for key in ["Goat/equivalence", "Other/Ok"]:
            self.report["entries"].append(dict(self.rows["Goat/equivalence"], id=key))
            self.assertEqual(self.query()["status"], "failed")
            self.report["entries"].pop()
        with self.assertRaises(ValueError):
            self.query("Goat/floor")

    def test_status_gates(self):
        for value in ["pending", "failed", "stale", "unverified"]:
            self.report["status"] = value
            result = self.query()
            self.assertEqual(result["status"], value)
            self.assertIsNone(result["revision"])
            self.assertFalse(result["properties"][0]["evidence"])
            self.assertNotIn("claims", result["properties"][0])

    def test_cross_project(self):
        self.rows["Goat/equivalence"]["project"] = "metis"
        self.assertNotEqual(self.query()["status"], "passed")

    def test_substituted_input_or_ir(self):
        target, other = self.rows["Goat/equivalence"], self.rows["Metis/equivalence"]
        for key in ["query", "ir", "profile", "input_sha256", "certificate", "solvers", "kernel"]:
            with self.subTest(key=key), patch.dict(target, {key: other[key]}):
                self.assertNotEqual(self.query()["status"], "passed")

    def test_attached_program_and_source(self):
        self.report["revision"] = "b"*40
        self.assertEqual(self.query()["status"], "stale")
        self.report["revision"] = REV
        with patch.dict(self.report["properties"], {"goat-settlement": "b"*64}):
            self.assertEqual(self.query()["status"], "stale")
        for path in ["registry/goat.json", "registry/properties/goat.json",
                     self.rows["Goat/equivalence"]["ir"]]:
            with self.subTest(path=path), patch.dict(self.report["sources"], {path: "c"*64}):
                self.assertNotEqual(self.query()["status"], "passed")

    def test_changed_upstream(self):
        path = self.root/"registry/hyperliquid.json"
        manifest = json.loads(path.read_bytes())
        manifest["components"][0]["sources"]["hyperliquid-dex/hyperliquid-python-sdk"] = "c"*40
        # An updated file hash alone cannot certify a different source revision.
        self.report["sources"]["registry/hyperliquid.json"] = write(path, manifest)
        self.assertEqual(self.query("Funding/symbolic")["status"], "stale")

    def test_changed_model(self):
        source = self.root/"Projects/Hyperliquid/Semantics/Model.lean"
        source.write_bytes(source.read_bytes()+b"\n")
        self.assertEqual(self.query("Funding/symbolic")["status"], "stale")

    def test_solver_disagreement(self):
        entry = self.rows["Liquidation/symbolic"]
        solver = entry["solvers"][0]
        raw = (self.work/entry["query"]).with_name(solver["backend"]+".json")
        task = json.loads(raw.read_text())
        with patch.dict(solver, {"elapsed_ms": solver["elapsed_ms"]+1}):
            self.assertEqual(self.query(entry["id"])["status"], "failed")
        for verdict in ["sat", "timeout", "unknown"]:
            solver["status"] = verdict
            write(raw, dict(task, status=verdict))
            self.assertEqual(self.query(entry["id"])["status"], "failed")

    def test_kernel_audit(self):
        kernel = self.rows["Funding/symbolic"]["kernel"]
        for change in [{"status": "failed"}, {"theorems": {}},
                       {"theorems": dict(kernel["theorems"], **{"Meaning.Funding.unsat": ["sorryAx"]})}]:
            with self.subTest(change=change), patch.dict(kernel, change):
                self.assertNotEqual(self.query("Funding/symbolic")["status"], "passed")

    def test_injected_never_real(self):
        key = "Margin/boundary"
        control = self.rows[key]
        with patch.dict(control, {"kind": "observed"}):
            self.assertNotEqual(self.query(key)["status"], "passed")
        control["solvers"][0]["replayed"] = False
        raw = (self.work/control["query"]).with_name("z3.json")
        write(raw, dict(json.loads(raw.read_text()), replayed=False))
        self.assertNotEqual(self.query(key)["status"], "passed")

    def test_query_and_proof_artifacts(self):
        key = "Metis/equivalence"
        for rel in [self.rows[key]["query"], f"generated-certificates/evidence/{key}/proof.cpc"]:
            path = self.work/rel
            data = path.read_bytes()
            with self.subTest(path=rel):
                path.write_bytes(data+b"!")
                self.assertNotEqual(self.query(key)["status"], "passed")
                path.unlink()
                self.assertNotEqual(self.query(key)["status"], "passed")
                path.write_bytes(data)

    def test_escaped_sibling(self):
        for rel in ["funding-semantics/solver/samples/z3.json",
                    "generated-certificates/evidence/Funding/samples/proof.cpc"]:
            with self.subTest(path=rel):
                path = self.work/rel
                outside = self.root/path.name
                path.rename(outside)
                path.symlink_to(outside)
                self.assertNotEqual(self.query("Funding/samples")["status"], "passed")
                path.unlink()
                outside.rename(path)

    def test_certificate_audit(self):
        path = self.work/"generated-certificates/report.json"
        audit = json.loads(path.read_bytes())
        key = "Funding/samples"
        for change in [{"status": "failed"}, {"require_all": False}, {"absent": [key]}]:
            with self.subTest(change=change):
                write(path, dict(audit, **change))
                self.assertEqual(self.query(key)["status"], "failed")
        # A CPC verdict must refute the registered formula, even when both
        # summaries agree about a different proof conclusion.
        audit["results"][key]["conclusion"] = "true"
        self.rows[key]["certificate"]["conclusion"] = "true"
        write(path, audit)
        self.assertEqual(self.query(key)["status"], "failed")

    def test_cli_offline(self):
        write(self.path, self.report)
        for option, key in [("--property", "hyperliquid-funding"), ("--evidence", "Funding/floor")]:
            process = subprocess.run([sys.executable, evidence.__file__, "--root", self.root,
                                      "--json", option, key], text=True, capture_output=True,
                                     env={"PATH": "", "SHA": REV})
            self.assertEqual(process.returncode, 0, process.stderr + process.stdout[:300])
            result = json.loads(process.stdout)
            self.assertEqual(result["properties"][0]["property"]["id"], "hyperliquid-funding")
            self.assertEqual(result["revision"], REV)


if __name__ == "__main__":
    unittest.main()
