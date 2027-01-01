"""Offline impact of a commit on registered properties, without checking out old code."""
from collections import defaultdict
from io import BytesIO
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from . import contract as c, evidence, paths, properties

SHARED = {
    "lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json", "Makefile",
    "tools/reports/claim_evidence.py", "tools/reports/properties.py",
    "tools/reports/evidence.py", "tools/reports/contract.py",
}
PIPELINE = ("tools/solvers/", "tools/transitions/", "tools/certificates/")


def _git(directory, *args, data=b""):
    # No inherited --git-dir/worktree, replacements, user filters or lazy fetches.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_CONFIG_NOSYSTEM="1", GIT_OPTIONAL_LOCKS="0")
    result = subprocess.run(["git", "--no-replace-objects", *args], cwd=directory,
                            env=env, input=data, capture_output=True, timeout=30)
    if result.returncode:
        raise ValueError(f"Git {args[0]} failed. Check the local checkout and history.")
    return result.stdout


def _resolve(directory, value):
    c.string(value, r"[0-9a-fA-F]{4,40}")
    sha = _git(directory, "rev-parse", "--verify", "--end-of-options", value+"^{commit}")
    sha = sha.decode().strip()
    c.string(sha, c.SHA)
    return sha


def _parent(directory, commit):
    # Inspect the original header. A shallow boundary must never look like a root.
    header = _git(directory, "cat-file", "commit", commit).split(b"\n\n", 1)[0]
    for line in header.splitlines():
        if line.startswith(b"parent "):
            parent = line[7:].decode()
            c.string(parent, c.SHA)
            return parent
    return None


def _changes(directory, base, commit):
    refs = (base, commit) if base else ("--root", commit)
    raw = _git(directory, "diff-tree", "-r", "--no-commit-id", "--name-status", "-z",
               "--no-ext-diff", "--no-textconv", "--ignore-submodules=none", "-M", *refs, "--")
    parts = iter(raw.decode().split("\0")[:-1])
    rows = []
    for kind in parts:
        old = next(parts) if kind[0] in "RC" else None
        rows.append(dict(status=kind[0], path=next(parts), old_path=old))
    return rows


def _read_blobs(root, blobs):
    c.require(sum(size for _, size in blobs.values()) <= 64 * 1024**2, "Catalog snapshot too large")
    batch = b"".join(oid+b"\n" for oid, _ in blobs.values())
    stream = BytesIO(_git(root, "cat-file", "--batch", data=batch))
    for name, (oid, size) in blobs.items():
        info = stream.readline().split()
        body = stream.read(size)
        c.require(info == [oid, b"blob", str(size).encode()] and stream.read(1) == b"\n",
                  f"Incomplete Git object at {name}")
        yield name, body


def _snapshot(root, revision):
    """Read plain blobs with today's parser. Never check out code or follow tree symlinks."""
    tree = _git(root, "ls-tree", "-rlz", revision)
    blobs = {}
    inputs = {"claims.toml", "sources.json"}
    for line in tree.split(b"\0")[:-1]:
        header, raw = line.split(b"\t", 1)
        mode, _, oid, size = header.split()
        path = raw.decode()
        if mode in (b"100644", b"100755"):
            blobs[path] = oid, int(size)
        if path.startswith("registry/") and path.endswith(".json"):
            inputs.add(path)

    def stage_files(names):
        for name in sorted(names):
            c.string(name, r"[\w.-]+(/[\w.-]+)*")
            c.require(not {".", "..", ".git"}.intersection(name.split("/")) and name in blobs,
                      f"Missing or unsupported file {name}")
        for name, body in _read_blobs(root, {n: blobs[n] for n in sorted(names)}):
            path = stage/name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(body)

    # Only write catalog inputs. Other Lean files are read in memory for the import graph.
    with TemporaryDirectory() as tmp:
        stage = Path(tmp)
        stage_files(inputs)
        files = set()
        for path in (stage/"registry/properties").glob("*.json"):
            for item in c.read(path)["properties"]:
                files.update([*item["model"], item["declaration"], item["audit"]])
        stage_files(files - inputs)
        catalog = properties.load(stage)
        sources = c.read(stage/"sources.json")
    imports = {}
    lean = {n: b for n, b in blobs.items() if n.endswith(".lean")}
    for name, body in _read_blobs(root, lean):
        imports[name] = {module.replace(".", "/")+".lean" for module in re.findall(
            r"^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)", body.decode(), re.M)}
    return catalog, sources, imports


def _bindings(catalog, imports):
    """Follow ordinary Lean imports from each model and claim. Audit scripts are direct inputs."""
    index = defaultdict(dict)
    for key, prop in catalog.items():
        for name in prop["hashes"].keys() - {"sources.json", "claims.toml"}:
            index[name][key] = "registered input"
        pending = [*prop["model"], prop["declaration"]]
        if prop["profile"]:
            for name in ("Lib/SmtEval.lean", "Lib/SmtCodec.lean"):
                index[name][key] = "query kernel"
                pending.append(name)
        profile = prop["profile"]
        if profile in ("Margin", "Liquidation", "Funding"):
            folder = "Semantics" if profile == "Funding" else "Rules"
            directory = "Projects/Hyperliquid/"+folder+"/"
            for name in ("Model.lean", "Emit.lean", "Meaning.lean", "Meaning.lean.in",
                         profile+".lean.in", profile+"Samples.lean.in"):
                index[directory+name][key] = "generated query proof"
        if profile in ("Goat", "Metis"):
            index["Lib/TransitionSMT.lean"][key] = "transition generator"
            pending.append("Lib/TransitionSMT.lean")
        routes = [(name,) for name in pending]
        seen = set()
        while routes:
            chain = routes.pop()
            name = chain[-1]
            if name not in seen:
                seen.add(name)
                index[name].setdefault(key, "Lean import via "+" -> ".join(chain[:-1]))
                routes.extend(chain+(dep,) for dep in sorted(imports.get(name, ())))
    return index


def _metadata(prop, sources, name):
    if name == "sources.json":
        return {repo: sources.get(repo) for repo in prop["sources"]}
    return [(item["name"], item["registered"], item["description"]) for item in prop["claim_details"]]


# The query generator compiles these fragments in separate Lean modules.
# Other files remain shared unless their consumers have been established.
FRAGMENTS = {
    "tools/transitions/kernel/Meaning.lean.in": {"Goat", "Metis"},
    "Projects/Hyperliquid/Semantics/Meaning.lean.in": {"Funding"},
    "Projects/Hyperliquid/Rules/Meaning.lean": {"Margin", "Liquidation"},
    **{f"Projects/Hyperliquid/Rules/{profile}{suffix}.lean.in": {profile}
       for profile in ("Margin", "Liquidation") for suffix in ("", "Samples")},
}


def _local(root, result, record):
    from . import generated_inputs as generated
    inventories = []
    snapshots = []
    for revision in (result["base"], result["commit"]):
        if revision:
            try:
                catalog, sources, imports = _snapshot(root, revision)
                snapshots.append((catalog, sources, _bindings(catalog, imports)))
                doc = generated.snapshot(root, revision)
                if doc is None:
                    inventories.append(None)
                else:
                    tree = _git(root, "ls-tree", "-rz", revision)
                    inventories.append((doc, *generated.ownership(doc, catalog, imports, tree)))
            except (OSError, ValueError, KeyError, TypeError, AttributeError, RecursionError) as exc:
                result["unknown"].append(f"Cannot read registry at {revision}: {exc}")
    if not result["base"]:
        for catalog, _, _ in snapshots:
            for prop in catalog.values():
                record(prop, f"Initial property registry: registry/properties/{prop['project']}.json")
        return
    derived = generated.classify(result, *inventories) if len(inventories) == 2 else {}
    for name in _files(result):
        mapped = name in derived
        for catalog, sources, index in snapshots:
            matches = dict(index.get(name, {}))
            for key in derived.get(name, ()):
                if key in catalog:
                    matches.setdefault(key, "generated model dependency")
            if name in ("claims.toml", "sources.json"):
                # Global metadata files also hold unrelated projects and claims.
                mapped = True
                for key, prop in catalog.items():
                    if any(key not in other or _metadata(prop, sources, name) != _metadata(other[key], src, name)
                           for other, src, _ in snapshots):
                        matches[key] = "claim or source metadata"
            if name in SHARED:
                matches.update(dict.fromkeys(catalog, "shared verification dependency"))
            if name in FRAGMENTS:
                matches.update({k: "query proof fragment" for k,p in catalog.items()
                                if p["profile"] in FRAGMENTS[name]})
            elif name.startswith(PIPELINE) and not _doc(name):
                matches.update({k: "query pipeline" for k, p in catalog.items() if p["profile"]})
            for key, reason in matches.items():
                record(catalog[key], f"{reason}: {name}")
                mapped = True
        if not mapped and not _doc(name):
            result["unknown"].append(f"Unmapped local file: {name}")


def _files(result):
    return sorted({name for row in result["changes"] for name in (row["path"], row["old_path"]) if name})


def _doc(name):
    return name.endswith((".md", ".rst"))


def _upstream(root, checkout, result, record):
    repo = result["repository"]
    urls = _git(checkout, "remote", "-v").decode().splitlines()
    confirmed = False
    for line in urls:
        if line.startswith("origin\t") and line.endswith(" (fetch)"):
            match = re.search(r"github\.com[:/]([^/\s]+/[^/\s]+) \(fetch\)$", line)
            if match and match[1].removesuffix(".git").lower() != repo.lower():
                raise ValueError("Checkout origin does not match requested repository")
            confirmed = bool(match)
    if not confirmed:
        result["unknown"].append("No GitHub origin identified. Check the supplied repository name.")
    catalog = properties.load(root)
    pins = sorted({p["sources"][repo] for p in catalog.values() if repo in p["sources"]})
    result["pins"] = pins
    if not pins:
        raise ValueError(f"No properties registered for {repo}")
    for pin in pins:
        if pin not in (result["commit"], result["base"]):
            result["unknown"].append(f"Neither endpoint matches registered pin {pin}")
        elif pin != result["commit"]:
            result["warnings"].append(f"Target differs from registered base {pin}. Review the new version.")
    for name in _files(result):
        try:
            hits = [hit for hit in paths.trace(catalog, "source", f"{repo}:{name}")
                    if hit["file"] == name]
        except ValueError:
            hits = []
        for hit in hits:
            record(catalog[hit["property"]], f"source: {repo}@{hit['revision']}:{hit['path']}")
        if not hits and not _doc(name):
            result["unknown"].append(f"Unmapped upstream file: {name}")


def analyze(root, commit, *, repository=None, checkout=None, base=None):
    """Compare first-parent or explicit endpoints and return potential invalidations only."""
    if repository is None:
        c.require(checkout is None, "A checkout requires a repository")
        repository = paths.LOCAL
    c.string(repository, c.REPO)
    root = Path(root).resolve()
    local = repository == paths.LOCAL
    c.require(local or checkout is not None, "Specify a local upstream checkout")
    directory = Path(checkout).resolve() if checkout is not None else root
    result = dict(commit=commit, base=base, repository=repository, changes=[], properties=[],
                  pins=[], warnings=[], unknown=[])
    affected = {}

    def record(prop, reason):
        key, profile = prop["id"], prop["profile"]
        row = affected.setdefault(key, dict(id=key, project=prop["project"], reasons=set(), invalidated=set()))
        row["command"] = prop["command"]
        row["reasons"].add(reason)
        row["invalidated"].update(prop["claims"])
        if profile is not None and profile not in evidence.PROFILES:
            result["unknown"].append(f"No query inventory for {profile}")
        else:
            row["invalidated"].update(evidence.inventory(profile))

    try:
        top = _git(directory, "rev-parse", "--show-toplevel").decode().rstrip("\n")
        c.require(Path(top).resolve() == directory, "Expected a Git checkout root")
        result["commit"] = commit = _resolve(directory, commit)
        result["base"] = base = _resolve(directory, base) if base is not None else _parent(directory, commit)
        result["changes"] = _changes(directory, base, commit)
        if local:
            if _git(directory, "rev-parse", "HEAD").decode().strip() != commit:
                result["warnings"].append("Historical target differs from HEAD. Review versions before rerunning.")
            _local(directory, result, record)
        else:
            _upstream(root, directory, result, record)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RecursionError, subprocess.TimeoutExpired) as exc:
        result["unknown"].append(str(exc))
    for _, row in sorted(affected.items()):
        result["properties"].append(dict(row, reasons=sorted(row["reasons"]),
                                         invalidated=sorted(row["invalidated"])))
    for prop in result["properties"]:
        # These are logical evidence slots, never proof digests copied from
        # an unrelated HEAD. Include controlled failures as replay obligations.
        queries = [x for x in prop["invalidated"] if "/" in x]
        prop["obligations"] = dict(
            public_theorems=[x for x in prop["invalidated"] if "/" not in x],
            solver=[q+"/"+b for q in queries for b in sorted(evidence.BACKENDS)],
            certificates=[q for q in queries if q.split("/")[1] in evidence.NORMAL],
            witness_replay=[q for q in queries if q.split("/")[1] not in evidence.NORMAL])
    result["unknown"] = sorted(set(result["unknown"]))
    result["status"] = "unknown" if result["unknown"] else "affected" if affected else "unaffected"
    # Select checks by registered identity, without trusting a report from HEAD
    # as evidence for the comparison base or executing historical commands.
    result["commands"] = sorted({p["command"] for p in result["properties"]})
    if result.get("generated"):
        result["commands"].append("make check-generated-rebuild")
    if affected:
        result["commands"].append("make check-generated-evidence")
    if result["status"] == "unknown":
        result["warnings"].append("Incomplete mapping. Do not limit validation to the suggested checks.")
    return result
