"""Inventory tracked generated artifacts and independently pinned hand models offline."""
import argparse
import ast
from collections import Counter, defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[2]
VM = "Projects/Ziren/ZkmCoreMachine"
CORE = "Projects/Ziren/ZkmRecursionCore"
CIRCUIT = "Projects/Ziren/ZkmRecursionCircuit"
TAPE = "Projects/BitcoinStarkVerifier/WhirGc"
BITVM = "Projects/BitVMNode"
SAMPLE = VM+"/HashSample/Generated.lean"
TRACK_SAMPLE = False
# The only digest that is stored here. All others follow from tracked files.
SAMPLE_PIN = "6fe277f1c3f8ea123f27b923fbba41f9e22b848f1504d8841ac89d2618230659"
P3 = "Plonky3/Plonky3-lean"
# Values in toolchain.toml at the checked Plonky3-lean revision. Do not require
# .lake/packages for an offline inventory of a clean source archive.
EXTRACTOR = dict(revision="9ca9e91f2ec518fe9f6b02a6e829d028196a1065",
                 sha256="acdac7dfc36ed0ce05ae032383fc6a55355c640be5c781f5a12ca1e9ca189dd0",
                 hax_commit="721d1a2710b1d7020a0b32de7291fe791885d215",
                 charon="nightly-2026.10.17", aeneas="build-41977a5", rust_toolchain="nightly-2026-09-17")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    obj = {}
    for k, v in pairs:
        require(k not in obj, f"duplicate key {k}")
        obj[k] = v
    return obj


def read(root, name):
    path = root/name
    require(path.is_file() and path.resolve() == path and path.is_relative_to(root)
            and ".." not in path.parts, f"missing or unsafe file {name}")
    return path.read_bytes()


def digest(root, name):
    return sha256(read(root, name)).hexdigest()


def constants(root, path, keys):
    """Read literal project-specific pins without importing producer code."""
    tree = ast.parse(read(root, path))
    values = {node.targets[0].id: ast.literal_eval(node.value) for node in tree.body
              if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
              and node.targets[0].id in keys}
    require(values.keys() == set(keys), f"incomplete pins in {path}")
    return values


def registries(root):
    catalogs, reviewed = {}, {}
    for reg in sorted((root/"Projects").rglob("modules.toml")):
        base = str(reg.parent.relative_to(root))
        doc = tomllib.loads(read(root, base+"/modules.toml").decode())
        catalogs[base] = doc.get("generated", {})
        models = [(base+f"/Model/{name}.lean", row["sha256"]) for name,row in doc.get("reviewed", {}).items()]
        models.extend((row["lean"], row["sha256"]) for row in doc.get("models", {}).values())
        for path, pin in models:
            require(path not in reviewed and digest(root, path) == pin, f"reviewed model changed: {path}")
            reviewed[path] = dict(path=path, registry=base+"/modules.toml", sha256=pin)
    return catalogs, reviewed


def recipes(root, catalogs):
    """Declare producers by their actual output sets. Never infer ownership from a banner."""
    jobs = {}

    def add(name, directory, outputs, inputs, *, generator, kind="generated", pins=None):
        for suffix in outputs.split():
            path = directory+"/"+suffix
            require(path not in jobs, f"duplicate output {path}")
            if pins is not None:
                require(pins[path] == digest(root, path), f"component pin disagrees for {path}")
            jobs[path] = dict(producer=name, kind=kind, generator=generator, inputs={*inputs, generator})

    def scripts(base):
        return {str(f.relative_to(root)) for f in (root/base).rglob("*")
                if f.is_file() and not f.name.startswith("test_") and "target" not in f.relative_to(root).parts
                and (f.suffix in (".py", ".rs", ".in") or f.name in ("Cargo.lock", "Cargo.toml"))}

    def rust(name, base, path, source):
        add(name, base, "Generated.lean", [source, base+"/check.py", base+"/Cargo.toml", base+"/Cargo.lock",
                                          *scripts(base+"/src")], generator=base+"/"+path)

    bit_source = BITVM+"/BitvmGc/source.py"
    rust("timelocks", BITVM+"/BitvmGc/Timelocks", "src/main.rs", bit_source)
    for family in ("Quota", "Policy"):
        rust("fleet-"+family.lower(), "Projects/ZkmFleet/"+family, "src/main.rs", "Projects/ZkmFleet/source.py")
    add("fleet-gpu", "Projects/ZkmFleet/GPU", "Generated.lean", ["Projects/ZkmFleet/source.py",
        "Projects/ZkmFleet/GPU/check.py"], generator="Projects/ZkmFleet/GPU/extract.py")
    add("metis-erc20", "Projects/Metis/ERC20", "Generated.lean", ["Composition/Metis/ERC20/verify.py",
        "Projects/Metis/ERC20/stage.py"], generator="Projects/Metis/ERC20/extract.py")

    hax = "Generated.lean Generated/Funs.lean Generated/Types.lean"
    external = " Generated/Assumptions/FunsExternal.lean Generated/FunsExternal.lean"
    for name, directory in (("prover", "Ziren/ZkmProver"), ("metis-aggregation", "ZirenMetis/MetisAggregation"),
                            ("metis-da", "ZirenMetis/MetisDa"), ("whir-gc", "BitcoinStarkVerifier/WhirGc")):
        files = hax + (external if name in ("prover", "metis-aggregation") else "")
        add("hax-"+name, "Projects/"+directory, files, [TAPE+"/modules.toml"] if name == "whir-gc" else [],
            generator="tools/extract.py")
    for name, base in (("decode", VM+"/Decode"), ("circuits", BITVM+"/Circuits")):
        files, inputs = hax+external, [base+"/pinned.py"]
        if name == "decode":
            pins = {base+"/"+k:v for k,v in constants(root, base+"/pinned.py", ["GENERATED"])["GENERATED"].items()}
        else:
            pins = catalogs[base]
            inputs += [base+"/modules.toml", bit_source]
            files += " Generated/Assumptions/TypesExternal.lean Generated/TypesExternal.lean"
        require(set(pins) == {base+"/"+f for f in files.split()}, f"unexpected {name} Hax inventory")
        add("hax-"+name, base, files, inputs, generator=base+"/upstream.py", pins=pins)
    # The decoder producer appends the hand-written overflowing_shl model.
    jobs[VM+"/Decode/Generated/Assumptions/FunsExternal.lean"]["kind"] = "mixed"

    shared = ["tools/reviewed.py", "tools/extract.py"]
    for module, recorder in catalogs[TAPE].items():
        if recorder == "hax":
            continue
        folder = TAPE+"/extractor/"
        add("whir-gc-"+module.lower(), TAPE, f"Generated/{module}.lean",
            [*shared, TAPE+"/modules.toml", folder+"tape_models.py", folder+recorder+".rs"],
            generator=folder+recorder+".py")
    require({p.split("/")[-1][:-5] for p in jobs if p.startswith(TAPE+"/Generated/")} == catalogs[TAPE].keys(),
            "tape recorder inventory mismatch")
    probe = CIRCUIT+"/extractor/probe.py"
    circuit = scripts(CIRCUIT+"/extractor")
    templates = {CIRCUIT+f"/extractor/rust/{module}.lean.in": sites
                 for module,sites in catalogs[CIRCUIT].items() if sites}
    require({f for f in circuit if f.endswith(".lean.in")} == templates.keys(), "template inventory mismatch")
    for file, sites in templates.items():
        body = read(root, file).decode()
        require(all(body.count(s) == 1 for s in sites), f"unexpected interpolation sites in {file}")
    for module, markers in catalogs[CIRCUIT].items():
        add("recursion-circuit", CIRCUIT, f"Generated/{module}.lean",
            [*shared, CIRCUIT+"/modules.toml", *circuit], generator=CIRCUIT+"/extractor/complete.py",
            kind="template" if markers else "generated")

    symbolic = CORE+"/extractor/symbolic.rs"
    base = VM+"/Hash"
    chips = "KeccakSponge KeccakSpongeControl ShaCompress ShaCompressControl ShaExtend ShaExtendControl"
    add("hash", base, " ".join(f"Generated/{k}.lean" for k in chips.split()),
        [probe, symbolic, "tools/pinned_models.py", base+"/extractor/chips.rs"], generator=base+"/check.py")
    sample = [probe, "tools/pinned_models.py", base+"/extractor/sample.rs"]
    if (root/base/"sample_cache.py").is_file():
        sample.append(base+"/sample_cache.py")
    add("hash-sample", VM+"/HashSample", "Generated.lean", sample, generator=base+"/check.py", kind="sample")
    add("poseidon2", VM+"/Poseidon2", "Generated.lean", [probe, symbolic, VM+"/Poseidon2/extractor/permute.rs"],
        generator=VM+"/Poseidon2/check.py")
    base = "Projects/Ziren/ZkmRecursionGnark"
    add("gnark", base, "Generated/Emitted.lean", [probe, base+"/extractor/constraints.rs",
        base+"/Spec/Semantics.lean", base+"/Model/Constraints.lean"], generator=base+"/check.py", kind="snapshot")
    common = [probe, CORE+"/check.py", *scripts(CORE+"/extractor")]
    for name, script, files in [
        ("core", "check", "Chips Compiled Encoding Folded Hash Lookups Lowering Wrap"),
        ("programs", "programs", "Tails Ends Members"),
        ("folders", "folders", "Folders"),
    ]:
        extras = [CORE+"/Generated/Compiled.lean"] if name == "programs" else []
        for output in files.split():
            add("recursion-"+name, CORE, f"Generated/{output}.lean", common+extras,
                generator=f"{CORE}/{script}.py", kind="snapshot" if output == "Compiled" or extras else "generated")
        if name != "core":
            add("recursion-"+name, CORE, f"Generated/{name.title()}.json", common+extras,
                generator=f"{CORE}/{script}.py", kind="snapshot")
    add("recursion-equations", CORE, "Generated/Equations.json",
        [*common, CORE+"/Generated/Programs.json", CORE+"/Generated/Folders.json", "tools/Equations.lean"],
        generator=f"{CORE}/equations.py", kind="snapshot")
    # The WHIR schedules and the shrink shape that the ArkLib claims are evaluated at.
    ark = "Composition/Ziren/Ark"
    pinned = [probe, "tools/ark/pinned.py"]
    add("ark-schedules", ark, "Generated/Schedules.lean", [*pinned, "tools/ark/dump_schedules.rs"],
        generator="tools/ark_schedules.py")
    add("ark-stripes", ark, "Generated/ShrinkShape.lean", [*pinned, "tools/ark/dump_shrink_widths.rs"],
        generator="tools/ark_stripes.py")
    return jobs


def inventory(root):
    """Collect outputs separately from the producers, including unregistered files."""
    outputs, consumers = set(), defaultdict(set)
    for base, dirs, names in os.walk(root):
        directory = Path(base).relative_to(root)
        dirs[:] = [d for d in dirs if d not in {".git", ".lake", ".work", "target", "__pycache__", ".venv"}]
        for d in dirs:
            if d == "Generated" or "Generated" in directory.parts:
                require(not (root/directory/d).is_symlink(), f"unsafe output directory {directory/d}")
        for name in names:
            path = str(directory/name)
            if "Generated" in directory.parts or name.startswith("Generated."):
                outputs.add(path)
            if name.endswith(".lean"):
                text = read(root, path).decode()
                for mod in re.findall(r"^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)", text, re.M):
                    consumers[mod.replace(".", "/")+".lean"].add(path)
    return outputs, consumers


def claims(path, consumers):
    seen, pending = set(), [path]
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(consumers[name])
    return sorted(k for k in seen if k.startswith("Claims/"))


def build(root=ROOT):
    """Derive every record from the tree. Nothing is compared with a stored inventory."""
    root = root.resolve()
    pins = json.loads(read(root, "sources.json"), object_pairs_hook=unique)
    lake = tomllib.loads(read(root, "lakefile.toml").decode())
    catalog, reviewed = registries(root)
    jobs = recipes(root, catalog)
    outputs, consumers = inventory(root)
    missing, extra = jobs.keys()-outputs, outputs-jobs.keys()
    if not TRACK_SAMPLE:
        missing.discard(SAMPLE)
    require(not missing and not extra, f"generated inventory mismatch: missing {sorted(missing)}, extra {sorted(extra)}")
    require(not jobs.keys() & reviewed.keys(), "reviewed model is also a generated output")
    metis = constants(root, "Projects/Metis/ERC20/stage.py", ["MAIN", "LOCKED", "SOLC"])
    packages = json.loads(read(root, "lake-manifest.json"), object_pairs_hook=unique)["packages"]
    require([p["rev"] for p in packages if p["name"] == "Plonky3Lean"] == [EXTRACTOR["revision"]] and
            pins[P3]["rev"] == EXTRACTOR["revision"] and
            any(dep.get("rev") == EXTRACTOR["revision"] and dep["name"] == "Plonky3Lean" for dep in lake["require"]),
            "review the Plonky3-lean toolchain pin")
    tools = dict(lean=read(root,"lean-toolchain").decode().strip(), extractor=EXTRACTOR, solc=metis["SOLC"])
    sources = {"Ziren": "ProjectZKM/Ziren", "ZirenMetis": "ProjectZKM/ziren-metis",
               "BitVMNode": "GOATNetwork/bitvm-node", "BitcoinStarkVerifier": "GOATNetwork/bitcoin-stark-verifier",
               "ZkmFleet": "ProjectZKM/zkm-fleet"}
    common = {"lean-toolchain", "lake-manifest.json", "lakefile.toml", "sources.json"}
    digests = {}
    files = []
    for path, job in sorted(jobs.items()):
        project = path.split("/")[1]
        producer, kind = job["producer"], job["kind"]
        if project == "Metis":
            revisions = {metis[k][0]:metis[k][1] for k in ("MAIN","LOCKED")}
        else:
            repo = sources[project]
            revisions = {repo:pins[repo]["rev"]}
            if project in ("Ziren", "ZirenMetis", "BitcoinStarkVerifier") or producer.startswith("hax-"):
                revisions[P3] = EXTRACTOR["revision"]
            job["inputs"].add("tools/sources.py")
        require(all(re.fullmatch("[0-9a-f]{40}", rev) for rev in revisions.values()), f"invalid revision for {path}")
        inputs = {}
        for name in sorted(job["inputs"] | common):
            if name not in digests:
                digests[name] = digest(root, name)
            inputs[name] = digests[name]
        library = None
        if path.endswith(".lean"):
            module = path[:-5].replace("/", ".")
            libs = [lib["name"] for lib in lake["lean_lib"] if
                    any(glob.endswith(".+") and module.startswith(glob[:-1]) for glob in lib.get("globs", []))]
            require(len(libs) == 1, f"expected one Lake glob for {path}, found {libs}")
            library = libs[0]
            if path == SAMPLE:
                require(library not in lake["defaultTargets"] and not claims(path, consumers),
                        "large trace entered a default library or claim")
        else:
            consumers[path].add(job["generator"])
        sha = digest(root, path) if path in outputs else SAMPLE_PIN
        require(path != SAMPLE or sha == SAMPLE_PIN, f"pinned sample changed: {path}")
        files.append(dict(path=path, kind=kind, automatic=kind not in ("mixed", "template"),
                          tracked=TRACK_SAMPLE or path != SAMPLE, sha256=sha, producer=producer,
                          generator=job["generator"], inputs=inputs, sources=revisions,
                          consumers=sorted(consumers[path]), claims=claims(path, consumers), lake=library,
                          restore=f"python3 tools/generated/rebuild.py --producer {producer} --out .work/restore-{producer}"))
    return dict(version=1, toolchain=tools, files=files, reviewed=list(reviewed.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="print every record")
    args = parser.parse_args()
    try:
        doc = build()
    except (ValueError, KeyError, OSError, TypeError) as exc:
        parser.error(str(exc))
    if args.json:
        print(json.dumps(doc, indent=2))
        return
    files = doc["files"]
    print(f"{len(files)} outputs, {len(doc['reviewed'])} reviewed models")
    for kind, count in sorted(Counter(r["kind"] for r in files).items()):
        print(f"  {kind}: {count}")


if __name__ == "__main__":
    main()
