"""Bind property definitions to pinned components, model files and public Lean claims."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import contract as c


def strings(values, pattern=r".+"):
    c.require(isinstance(values, list) and values, "Expected nonempty list")
    for value in values:
        c.string(value, pattern)
    c.require(len(values) == len(set(values)), "Duplicate value")


def local(root, name):
    c.string(name, r"[\w.-]+(/[\w.-]+)*")
    path = root / name
    c.require(not {".", ".."}.intersection(name.split("/"))
              and path.resolve().is_relative_to(root.resolve()) and path.is_file(),
              f"Invalid or missing property input {name}")
    return path


def declarations(root, item, catalog):
    """The global audit and standalone project audits have distinct registration scopes."""
    path, audit = item["declaration"], item["audit"]
    staged = "scope" in item and audit != "tests/Audit.lean"
    c.string(path, r"tests/Execution/\w+\.lean" if staged else r"Claims/\w+\.lean")
    text = local(root, path).read_text().splitlines()
    c.require(staged or "namespace Formal" in text, f"Missing Formal namespace in {path}")
    script = local(root, audit).read_text()
    details = []
    strings(item["claims"], r"ZirenDet(?:\.\w+)+" if staged else r"Formal\.\w+")
    for full in item["claims"]:
        name = full.rsplit(".", 1)[1]
        kind = "(?:theorem|alias)" if "scope" in item else "theorem"
        lines = [i for i, s in enumerate(text, 1) if re.match(rf"^(?:public )?{kind} {name}\b", s)]
        c.require(len(lines) == 1, f"Expected one declaration for {full} in {path}")
        if staged:
            c.require(text.count(f"#print axioms {full}") == 1 and audit.endswith("/replay.py")
                      and Path(path).stem in script and name in script,
                      f"Missing staged audit of {full}")
        elif audit == "tests/Audit.lean":
            c.require(full in catalog and script.splitlines().count(f"#print axioms {full}") == 1,
                      f"Missing global claim or audit for {full}")
        else:
            c.require(audit.endswith(".py") and path in script and "#print axioms" in script,
                      f"Missing project audit for {path}")
        details.append(dict(name=full, path=path, line=lines[0], audit=audit,
                            registered=full in catalog, description=catalog.get(full)))
    return details


def load(root: Path = ROOT, *, lean=False) -> dict[str, dict]:
    """Resolve the live catalog. A property is metadata and carries no success verdict."""
    registry = root / "registry"
    projects, components = c.discover(registry, c.read(root / "sources.json"))
    catalog = tomllib.loads((root / "claims.toml").read_text())["claims"]
    result, profiles = {}, set()
    directory = registry / "properties"
    if lean:
        directory /= "lean"
    for path in sorted(directory.glob("*.json")):
        doc = c.read(path)
        c.fields(doc, "schema_version project properties")
        c.version(doc)
        key = doc["project"]
        c.require(key == path.stem and key in projects, f"Invalid property project {key}")
        pins = c.pins(projects[key], components)
        c.require(isinstance(doc["properties"], list) and doc["properties"], "No properties")
        for item in doc["properties"]:
            item.setdefault("aliases", [])
            common = "id label component locations model assumptions declaration claims audit command aliases"
            c.fields(item, common + (" scope" if lean else " profile"))
            if lean:
                c.require(item["scope"] in ("conditional", "instance"), "Invalid theorem scope")
                item["profile"] = None
            c.require(isinstance(item["aliases"], list), "Invalid alias list")
            if item["aliases"]:
                strings(item["aliases"], re.escape(key) + r"\.[a-z][a-z0-9_]*")
            uid, component, profile = item["id"], item["component"], item["profile"]
            c.string(uid, c.ID)
            c.string(item["label"])
            if lean:
                expected = ("make proof" if item["audit"] == "tests/Audit.lean"
                            else f"lake env python3 -u {item['audit']}")
                c.require(item["command"] == expected, "Mismatched Lean audit")
            else:
                c.string(item["command"], r"make check-[a-z0-9-]+")
            c.string(component, c.ID)
            c.require(uid.startswith(key+"-") and uid not in result, f"Invalid property ID {uid}")
            c.require(component in pins, f"Component outside {key}")
            if profile is not None:
                c.string(profile, r"[A-Z][a-zA-Z0-9]*")
                c.require(profile not in profiles, f"Duplicate query profile {profile}")
                profiles.add(profile)
            locs = item["locations"]
            c.require(isinstance(locs, dict) and set(locs) == set(pins[component]), "Source mismatch")
            for locations in locs.values():
                strings(locations, r"[\w.-]+(/[\w.-]+)*(#L[1-9]\d*(-L[1-9]\d*)?)?")
                for name in locations:
                    c.require(not {".", ".."}.intersection(name.split("#")[0].split("/")), name)
            strings(item["assumptions"])
            strings(item["model"])
            detail = declarations(root, item, catalog)
            files = [str(path.relative_to(root)), f"registry/{key}.json", "sources.json", "claims.toml",
                     item["declaration"], item["audit"], *item["model"]]
            hashes = {name: sha256(local(root, name).read_bytes()).hexdigest() for name in files}
            row = dict(item, project=key, sources=pins[component], hashes=hashes, claim_details=detail)
            digest = sha256(json.dumps(row, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
            result[uid] = dict(row, fingerprint=digest)
    aliases = [name for record in result.values() for name in record["aliases"]]
    c.require(len(aliases) == len(set(aliases)), "Duplicate property alias")
    c.require(lean or result, "Missing property registry")
    return result


def catalog(root: Path = ROOT, *, solver=None):
    """Join independent Lean audits with the solver catalog without assigning queries."""
    if solver is None:
        solver = load(root)
    standalone = load(root, lean=True)
    c.require(not solver.keys() & standalone.keys(), "Duplicate property ID across audit types")
    combined = solver | standalone
    names = [a for p in combined.values() for a in p["aliases"]]
    c.require(len(names) == len(set(names)), "Duplicate alias across audit types")
    return combined


def resolve(catalog, name):
    """Look up a canonical property ID or a project-qualified alias."""
    for entry in catalog.values():
        if name == entry["id"] or name in entry["aliases"]:
            return entry
    raise ValueError(f"Unknown property {name}")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("property", nargs="?")
    args = parser.parse_args()
    entries = catalog()
    print(json.dumps(resolve(entries, args.property) if args.property else entries, indent=2))
