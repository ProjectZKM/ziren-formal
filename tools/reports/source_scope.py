"""Bound the impact of an upstream diff on registered source inputs only.

An exclusion needs two complete inventories and a reviewed consumer. The
symbol parser may add candidates or uncertainty, never authorize exclusions.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tomllib

from . import contract as c, impact

ROOT = Path(__file__).resolve().parents[2]
# Match the explicit input selectors of the reviewed staging functions. A new
# staging implementation requires a fresh review even when its API is stable.
DRIVERS = {
    "goat": ("Projects/BitVML2Contracts/sources.py",
             "58b568d7fd75f698ad0f0ea013f773575e8049abc2969043d923b1da72138829"),
    "metis": ("Projects/Metis/ERC20/stage.py",
              "38572c90c4aef6179a3c50f84a6b6f76eb80b5f18e1b9a639d8be20f4eee16a9"),
}
REPOSITORIES = {
    "GOATNetwork/bitvm-L2-contracts": "goat",
    "metisl2/metis": "metis",
    "felicityin/metis": "metis",
    "hyperliquid-dex/hyperliquid-python-sdk": "hyperliquid",
}
CONTROLS = {
    "goat": {"foundry.toml", "foundry.lock"},
    "metis": {"contracts/foundry.toml", "contracts/soldeer.lock"},
    "hyperliquid": {"poetry.lock", "pyproject.toml"},
}
# Reviewed API vocabulary closure, including both package initializers. The
# layout check rejects new packages which could shadow an existing module.
SDK_INPUTS = {"hyperliquid/"+path+".py" for path in (
    "__init__", "info", "api", "websocket_manager", "utils/__init__",
    "utils/constants", "utils/error", "utils/types")}
SDK_OUTSIDE = {"hyperliquid/exchange.py", "hyperliquid/utils/signing.py"}
SDK_DIGESTS = {
    "6881465380466ffc9f11c2cb4937e52f645ecf3092320fba5df345f2999e0188",
    "5bb9557978438790b328cd88e88d968f38ed39638e56b7bb6576782a03f1a1db",
}


def _inventory(checkout, revision):
    c.string(revision, c.SHA)
    tree = {}
    for row in impact._git(checkout, "ls-tree", "-rz", revision).split(b"\0")[:-1]:
        header, raw = row.split(b"\t", 1)
        path = raw.decode()
        c.require(path not in tree, "Duplicate tree entry")
        tree[path] = header.decode()
    return tree


def _sdk(checkout, tree):
    layout = {p for p in tree if p.startswith("hyperliquid/")}
    c.require(layout == SDK_INPUTS | SDK_OUTSIDE, "Unreviewed SDK package layout")

    def read(name):
        return impact._git(checkout, "cat-file", "blob", tree[name].split()[-1])

    inputs = {p: sha256(read(p)).hexdigest() for p in SDK_INPUTS}
    digest = sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()
    c.require(digest in SDK_DIGESTS, f"Unreviewed SDK API closure {digest}")
    metadata = tomllib.loads(read("pyproject.toml").decode())
    version = metadata["tool"]["poetry"].pop("version")
    c.string(version, r"\d+\.\d+\.\d+")
    normalized = sha256(json.dumps(metadata, sort_keys=True, allow_nan=False).encode()).hexdigest()
    return digest, version, normalized


def _selector(project, name):
    if project == "goat":
        return name.startswith("src/")
    if project == "metis":
        return name == "spec/protocol/bridge.json" or name.startswith(("contracts/", "spec/testvectors/bridge/"))
    return name in SDK_INPUTS


def _endpoint(checkout, revision, project):
    tree = _inventory(checkout, revision)
    for path, header in tree.items():
        gitlink = project == "goat" and path.startswith("lib/") and header.startswith("160000 commit ")
        c.require(gitlink or header.startswith(("100644 blob ", "100755 blob ")),
                  f"Unreviewed tree entry {path}")
        c.require(path.split("/")[-1] != ".gitattributes", "Unreviewed archive attributes")
    missing = CONTROLS[project] - tree.keys()
    c.require(not missing, f"Missing input controls {sorted(missing)}")
    used = {p: h for p, h in tree.items() if _selector(project, p)}
    controls = {p:tree[p] for p in CONTROLS[project]}
    entry = dict(revision=revision, files=len(tree), selected=len(used), controls=controls,
                 digest=sha256(json.dumps(used, sort_keys=True).encode()).hexdigest())
    if project == "hyperliquid":
        entry["api_digest"], entry["version"], metadata = _sdk(checkout, tree)
        # Only the distribution version may vary. Pin the file mode as well.
        controls["pyproject.toml"] = [tree["pyproject.toml"].split()[0], metadata]
    return tree, entry


def analyze(checkout, catalog, data, *, root=ROOT):
    """Classify both names of a rename. Unknown always forbids within-project narrowing."""
    repo = data["repository"]
    candidates = {k: p for k, p in catalog.items() if repo in p["sources"]}
    projects = {p["project"] for p in candidates.values()}
    project = next(iter(projects)) if len(projects) == 1 else None
    known = {p["id"] for p in data["properties"]}
    known.update(pid for edge in data.get("dependencies", ()) for pid in edge["properties"])
    changes = set(impact._files(data))
    result = dict(project=project, status="unknown", affected=sorted(known), reasons=[],
                  roots=[], endpoints=[], inputs=[], excluded=[], unresolved=sorted(changes),
                  unregistered=sorted(data.get("unregistered", [])))
    reasons = result["reasons"]
    try:
        c.require(project and REPOSITORIES.get(repo) == project, "No reviewed source consumer for this repository")
        c.require(known <= candidates.keys(), "Property outside the reviewed project")
        revisions = (data["base"], data["commit"])
        c.require(all(revisions), "Two upstream revisions are required for source exclusions")
        pins = {p["sources"][repo] for p in candidates.values()}
        c.require(pins == set(data["pins"]) and pins <= set(revisions), "Registered pin does not match an endpoint")
        roots = {loc.split("#")[0] for p in candidates.values() for loc in p["locations"][repo]}
        c.require(roots and all(_selector(project, p) for p in roots), "Unreviewed registered source root")
        result["roots"] = sorted(roots)
        result["repository"] = repo
        result["pins"] = sorted(pins)
        if project in DRIVERS:
            driver, digest = DRIVERS[project]
            path = Path(root)/driver
            c.require(path.is_file() and not path.is_symlink() and sha256(path.read_bytes()).hexdigest() == digest,
                      f"Missing or changed source consumer {driver}")
            result.update(driver=driver, driver_sha256=digest)
        trees = []
        for revision in revisions:
            tree, details = _endpoint(checkout, revision, project)
            trees.append(tree)
            result["endpoints"].append(details)
        left, right = trees
        actual = {p for p in left.keys() | right.keys() if left.get(p) != right.get(p)}
        c.require(actual == changes, "Diff does not match the two Git trees")
        c.require(result["endpoints"][0]["controls"] == result["endpoints"][1]["controls"],
                  "Source controls differ between endpoints")
        if project == "goat":
            c.require(not any(p.startswith("lib/") or p == ".gitmodules" for p in changes),
                      "Upstream library inputs changed")

        included = {p for p in changes if _selector(project, p)}
        outside = changes - included
        unresolved = set()
        if project == "hyperliquid":
            # Do not infer independence for a new root module, dependency
            # configuration, import hook or package solely from its name.
            unresolved.update(p for p in outside if p not in SDK_OUTSIDE | {"pyproject.toml"}
                              and not p.startswith(("examples/", "tests/")) and not impact._doc(p))
        for endpoint, tree in zip(revisions, trees):
            for missing in sorted(roots - tree.keys()):
                reasons.append(f"Missing registered input {missing} at {endpoint}")
                unresolved.add(missing)
        for edge in data.get("dependencies", ()):
            if any(not _selector(project, p) for p in edge["chain"]):
                unresolved.add(edge["path"])
                reasons.append(f"Dependency crosses the reviewed boundary at {edge['path']}")
        # Retain every uncertainty except the specific unmapped-file messages
        # now backed by a positive inclusion or exclusion from the two selectors.
        mapped = {f"Unmapped upstream file: {p}" for p in changes - unresolved}
        reasons.extend(reason for reason in data["unknown"] if reason not in mapped)
        if unresolved:
            reasons.append("Some source paths lack two-sided coverage")
        if included:
            known.update(candidates)
        result.update(affected=sorted(known), inputs=sorted(included - unresolved),
                      excluded=sorted(outside - unresolved), unresolved=sorted(unresolved))
        if not reasons:
            result["status"] = "complete"
    except (OSError, ValueError, TypeError, KeyError, AttributeError, RecursionError, subprocess.TimeoutExpired) as exc:
        reasons.append(str(exc))
    return result
