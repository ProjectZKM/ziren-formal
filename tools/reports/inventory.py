"""Join selected Lean declarations to the published claim registry and audit input."""
from hashlib import sha256
from pathlib import Path
import re
import tomllib

from tools.reports.contract import evidence, require, string

ROOT = Path(__file__).resolve().parents[2]


def collect(selection):
    claims = tomllib.loads((ROOT / "claims.toml").read_text())["claims"]
    status = (ROOT / "STATUS.md").read_text().splitlines()
    audit = (ROOT / "tests/Audit.lean").read_text().splitlines()
    properties = []
    files = ["claims.toml", "STATUS.md", "tests/Audit.lean", "sources.json"]
    seen = set()
    for group, selected in selection.items():
        string(group, r"\w+")
        path = f"Claims/{group}.lean"
        files.append(path)
        found = set()
        for line, text in enumerate((ROOT / path).read_text().splitlines(), 1):
            match = re.match(r"^(?:public )?(?:theorem|alias) (\w+)\b", text)
            if not match or (selected and match[1] not in selected):
                continue
            name = match[1]
            full = f"Formal.{name}"
            require(full not in seen, f"Duplicate assignment for {full}")
            seen.add(full)
            found.add(name)
            check = f"#print axioms {full}"
            require(audit.count(check) == 1, f"Missing or duplicate audit for {full}")
            prefix = f"|`{full}`|{claims[full]}|"
            row, = [s for s in status if s.startswith(prefix)]
            properties.append(dict(group=group, name=name, description=claims[full], path=path,
                                   line=line, audit=f"tests/Audit.lean#L{audit.index(check)+1}",
                                   registry=f"STATUS.md#L{status.index(row)+1}", axioms=row[len(prefix):].rstrip("|")))
        require(found and (not selected or sorted(found) == sorted(selected)), f"Invalid selection in {path}")
    hashes = {path: sha256((ROOT / path).read_bytes()).hexdigest() for path in files}
    return {"properties": evidence("available", "STATUS.md", "Selected inventory. No fresh proof run.",
                                   dict(items=properties, hashes=hashes))}
