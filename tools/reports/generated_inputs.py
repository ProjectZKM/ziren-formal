"""Propagate validated producer edges into registered checks. Never run old Git code."""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

from tools.generated import manifest
from . import contract as c, impact, model_inputs

CHECKER = "tools/generated/manifest.py"
# These inputs have a reviewed single purpose outside the drivers of the seven
# registered recipes. Other scripts, pins and toolchains retain the global key.
DEDICATED = {
    "Projects/BitVMNode/BitvmGc/Timelocks/src/main.rs",
    "Projects/Ziren/ZkmCoreMachine/Hash/extractor/sample.rs",
    "Projects/Ziren/ZkmCoreMachine/Hash/extractor/chips.rs",
}


def current(root):
    if not (root/CHECKER).exists():
        return None
    try:
        return manifest.build(root)
    except (OSError, SyntaxError, KeyError, TypeError, AttributeError, ValueError) as exc:
        raise ValueError(f"invalid generated inventory: {exc}") from exc


@lru_cache(maxsize=4)
def snapshot(root, revision):
    """Use the controller's inventory code on regular, size-limited Git blobs."""
    c.string(revision, c.SHA)
    if not impact._git(root, "ls-tree", revision, "--", CHECKER):
        return None
    blobs = {}
    for entry in impact._git(root, "ls-tree", "-rlz", revision).split(b"\0")[:-1]:
        header, raw = entry.split(b"\t", 1)
        mode, _, oid, size = header.split()
        name = raw.decode()
        c.require(mode in (b"100644", b"100755") and not name.startswith("/")
                  and not {"", ".", "..", ".git"}.intersection(name.split("/")), "unsupported inventory tree")
        blobs[name] = oid, int(size)
    with TemporaryDirectory() as temp:
        stage = Path(temp)
        for name, body in impact._read_blobs(root, blobs):
            path = stage/name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(body)
        return current(stage)


def edges(doc):
    """Return input to transitive output edges, including intermediate snapshots."""
    index = defaultdict(set)
    if doc:
        for row in doc["files"]:
            out = row["path"]
            for name in (out, *row["inputs"]):
                index[name].add(out)
        for name, outputs in index.items():
            pending = list(outputs)
            while pending:
                new = index[pending.pop()] - outputs
                pending.extend(new)
                outputs.update(new)
    return index


def ownership(doc, catalog, imports, tree):
    """Only reviewed entry points with complete imports may narrow their keys."""
    if doc is None:
        return {}, {}
    bindings = impact._bindings(catalog, imports)
    approved = model_inputs.exclusions(tree, catalog, imports)
    _, closures = model_inputs.inspect_tree(tree, catalog, imports)
    owners = {}
    for row in doc["files"]:
        output = row["path"]
        owners[output] = {pid for pid in catalog if pid not in approved
                          or output in closures[pid] or pid in bindings.get(output, {})}
    mapping = edges(doc)
    relevant = {path:set().union(*(owners[r] for r in outputs)) for path, outputs in mapping.items()}
    return relevant, mapping


def fingerprint(doc, relevant, prop):
    """Keep reviewed model metadata and shared toolchain pins in every key."""
    return {**doc, "files":[r for r in doc["files"] if prop in relevant[r["path"]]]}


def classify(info, old, new):
    if not old and not new:
        return {}
    if not old or not new:
        info["unknown"].append("generated inventory boundary changed")
        return {}
    changed = set(impact._files(info))
    trace = {}
    for doc, owners, outputs in (old, new):
        for name in sorted(changed.intersection(outputs)):
            for out in outputs[name]:
                row = trace.setdefault(out, dict(inputs=set(), properties=set()))
                row["inputs"].add(name)
                row["properties"].update(owners[out])
    a, b = old[0], new[0]
    if any(a[k] != b[k] for k in a.keys()-{"files"}):
        info["unknown"].append("shared generated metadata changed")
    info["generated"] = [dict(path=out, inputs=sorted(r["inputs"]), properties=sorted(r["properties"]))
                         for out,r in sorted(trace.items())]
    mapped = defaultdict(set)
    for row in info["generated"]:
        for name in row["inputs"]:
            mapped[name].update(row["properties"])
    return mapped
