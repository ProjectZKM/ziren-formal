"""Audit the exported Lean claims, then check or write the status report."""
import argparse
import re
import subprocess
import tomllib

from sources import PINS, ROOT, require


def audit():
    config = tomllib.loads((ROOT / "claims.toml").read_text())
    claims = config["claims"]
    allowed = set(config["allowed_axioms"])
    # The ArkLib claims import CompPoly's `KoalaBear.Ext5`, which cannot share an environment
    # with Plonky3-lean's KoalaBear extension, so they are audited in a separate file.
    entries = []
    for audit_file in ("tests/Audit.lean", "tests/AuditArk.lean"):
        result = subprocess.run(["lake", "env", "lean", audit_file],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="")
        result.check_returncode()
        entries += re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",
                              result.stdout, re.MULTILINE)
        entries += [(name, "") for name in re.findall(
            r"^'([^']+)' does not depend on any axioms$", result.stdout, re.MULTILINE)]
    require(len(entries) == len(claims) and set(dict(entries)) == set(claims),
            "Check that tests/Audit.lean and tests/AuditArk.lean cover exactly the claims in claims.toml")
    rows = []
    for name, axioms in entries:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
        require(not extra, f"Unexpected axioms in {name} {sorted(extra)}")
        rows.append(f"|`{name}`|{claims[name]}|{axioms}|")
    lines = [
        "# Lean proof status", "",
        "Generated with `make status` from the Lean axiom audit and the pinned input manifest.",
        "Run `make check` for source extraction and native tests. See [trust boundaries](TRUST.md).",
        "", "## Inputs", "", "|Project|Revision|Plonky3 revision|", "|---|---|---|",
    ]
    for repo, spec in PINS.items():
        if repo == "p3":
            continue
        relation = "—"
        if "p3" in spec:
            p3, rev, _ = PINS["p3"][spec["p3"]]
            relation = f"[{p3}@{rev[:12]}](https://github.com/{p3}/tree/{rev})"
        project = spec["rev"]
        lines.append(f"|{repo}|[{project[:12]}](https://github.com/{repo}/tree/{project})|"
                     f"{relation}|")
    lines += ["", "## Checked theorems", "", "|Name|Claim in the Lean model|Axioms|",
              "|---|---|---|", *rows]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = audit()
    path = ROOT / "STATUS.md"
    if args.write:
        path.write_text(report)
    else:
        require(path.read_text() == report, "Stale STATUS.md. Run make status and review.")
    print("PASS Lean claims and axiom audit")
