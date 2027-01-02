"""Regenerate declared outputs in a clean tree. Never update a source checkout."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
ZIREN = "Projects/Ziren/"
CORE = ZIREN+"ZkmRecursionCore/"
# A manifest may select a producer. It cannot supply an executable or arguments.
COMMANDS = {
    "metis-erc20": ("Composition/Metis/ERC20/verify.py", "--write"),
    "hax-circuits": ("Projects/BitVMNode/Circuits/upstream.py", "--write"),
    "hax-decode": (ZIREN+"ZkmCoreMachine/Decode/upstream.py", "--write"),
    "projects": ("tools/extract.py", "--write-projects"),
    "hash": (ZIREN+"ZkmCoreMachine/Hash/check.py", "--write"),
    "poseidon2": (ZIREN+"ZkmCoreMachine/Poseidon2/check.py", "--write"),
    "recursion-core": (CORE+"check.py", "--write"),
    "recursion-folders": (CORE+"folders.py", "--write"),
    "recursion-programs": (CORE+"programs.py", "--write"),
    "recursion-equations": (CORE+"equations.py", "--all", "--write", "--workers", "6"),
    "gnark": (ZIREN+"ZkmRecursionGnark/check.py", "--write"),
    "ark-schedules": ("tools/ark_schedules.py", "--write"),
    "ark-stripes": ("tools/ark_stripes.py", "--write"),
}
ADAPTERS = {
    "timelocks": "Projects/BitVMNode/BitvmGc/Timelocks",
    "fleet-gpu": "Projects/ZkmFleet/GPU",
    "fleet-policy": "Projects/ZkmFleet/Policy",
    "fleet-quota": "Projects/ZkmFleet/Quota",
}
PROJECTS = {
    "hax-whir-gc", "hax-prover", "hax-metis-aggregation", "hax-metis-da", "recursion-circuit",
    "whir-gc-builder", "whir-gc-cases", "whir-gc-gates", "whir-gc-mixer", "whir-gc-tape", "whir-gc-tower",
}
GROUP = {**{k:k for k in (*ADAPTERS, *COMMANDS)}, **{k:"projects" for k in PROJECTS},
         "hash-sample": "hash"}
# The Lean module each producer needs built in the staged tree, as the `build` dependency of its
# Make target provides.
BUILD = {"recursion-programs": "Projects.Ziren.ZkmRecursionCore.Proofs.Fast",
         "recursion-folders": "Projects.Ziren.ZkmRecursionCore.Proofs.Folder",
         "recursion-equations": "Projects.Ziren.ZkmRecursionCore.Model.Equations.Shard "
                                "Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Shard"}
# Producers that the Makefile runs in the Lake environment, because they compile Lean files.
LAKE_ENV = {"recursion-folders"}


def emit(group):
    """Use the same extraction calls as the comparison-only project drivers."""
    module = ROOT / ADAPTERS[group]
    sys.path.insert(0, str(module))
    import check
    with TemporaryDirectory(dir=ROOT/".work") as temp:
        unpack = check.unpack_bitvm if group == "timelocks" else check.unpack_fleet
        repo = unpack(Path(temp))
        if group == "fleet-gpu":
            body = check.translate(check.source(repo)).encode()
        else:
            source = repo/"crates/fleet-scheduler/src/preemption.rs" if group == "fleet-policy" else repo
            result = subprocess.run(["cargo", "run", "--locked", "--", source], cwd=module,
                                    stdout=subprocess.PIPE)
            if result.returncode:
                sys.stderr.buffer.write(result.stdout)
                result.check_returncode()
            body = result.stdout
        with (module/"Generated.lean").open("xb") as out:
            out.write(body)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def outputs(root):
    return {p.relative_to(root).as_posix() for top in ("Projects", "Composition") for p in (root/top).rglob("*")
            if p.is_file() and (p.name == "Generated.lean" or "Generated" in p.relative_to(root).parts)}


def files(root):
    """Snapshot files outside caches and build trees. Do not follow links."""
    for directory, dirs, names in os.walk(root):
        dirs[:] = sorted(set(dirs) - {".git", ".work", ".lake", "target", "__pycache__"})
        for name in dirs + names:
            path = Path(directory)/name
            if path.is_symlink():
                raise ValueError(f"Unexpected symlink {path.relative_to(root)}")
        for name in names:
            yield (Path(directory)/name).relative_to(root)


def packages(root, stage, *, build):
    """Recreate Lake checkouts locally, including shallow or symlinked source caches."""
    rev = json.loads((stage/"sources.json").read_text())["Plonky3/Plonky3-lean"]["rev"]
    pins = json.loads((stage/"lake-manifest.json").read_text())["packages"]
    if not any(pkg["name"] == "Plonky3Lean" and pkg["rev"] == rev for pkg in pins):
        raise ValueError("Plonky3Lean pin differs in Lake and sources.json")
    env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", GIT_OPTIONAL_LOCKS="0")
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"):
        env.pop(key, None)

    def git(cwd, *args):
        proc = subprocess.run(["git", *args], cwd=cwd, env=env, capture_output=True,
                              text=True, errors="replace")
        if proc.returncode:
            raise ValueError(f"Git failed in {cwd}: {args} ({proc.returncode})\n"
                             f"{proc.stdout[-3000:]}{proc.stderr[-3000:]}")
        return proc.stdout.strip()

    for pkg in pins:
        name = pkg["name"]
        if name != "Plonky3Lean" and not build:
            continue
        if Path(name).name != name or name in ("", ".", ".."):
            raise ValueError(f"Invalid Lake package name {name!r}")
        rel = Path(".lake/packages")/name
        source, dest = (root/rel).resolve(), stage/rel
        if not (source/".git").exists():
            raise ValueError(f"Missing local Lake package {source}")
        commit = git(source, "rev-parse", "HEAD")
        if commit != pkg["rev"]:
            raise ValueError(f"Wrong revision in {source}: {commit}, expected {pkg['rev']}")
        # A package with a recorded Lean v4.37.0 patch (tools/deps.py) may differ from its pin by
        # exactly that patch, which the clean copy then gets too. Any other change is refused.
        patch = root/"tools/lean437"/f"{name}.patch"
        changes = ["diff", "--no-color", "--no-ext-diff", "--full-index", "HEAD"]
        if patch.is_file():
            status = git(source, "status", "--porcelain", "--untracked-files=all").splitlines()
            if any(not line.startswith("M ") and not line.startswith(" M") for line in status):
                raise ValueError(f"{source} has staged, deleted or untracked files")
            if git(source, *changes) not in ("", patch.read_text().strip()):
                raise ValueError(f"{source} differs from its pin plus {patch.relative_to(root)}")
        else:
            git(source, "diff", "--quiet", "HEAD", "--")
        git(stage, "clone", "--local", "--no-hardlinks", "--no-checkout", source, dest)
        git(dest, "remote", "set-url", "origin", pkg["url"])
        git(dest, "checkout", "--detach", commit)
        if patch.is_file():
            git(dest, "apply", str(patch))
            if git(dest, *changes) != patch.read_text().strip():
                raise ValueError(f"{patch.relative_to(root)} did not apply exactly to {dest}")
        # Reuse only external package builds. No formal-project .olean is staged.
        artifacts = Path(".lake/build")
        if build and (source/artifacts).is_dir():
            shutil.copytree(source/artifacts, dest/artifacts)


def prepare(root, stage, cache, groups, targets):
    # Stage the handwritten code, including checked-in registries and templates.
    # No existing generated file or project .olean can seed the rebuild.
    for rel in files(root):
        if rel.as_posix() in targets or rel.suffix in (".olean", ".ilean"):
            continue
        (stage/rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root/rel, stage/rel)
    for target in targets:
        (stage/target).parent.mkdir(parents=True, exist_ok=True)
    (stage/".work").mkdir(exist_ok=True)
    if cache.is_dir():
        shutil.copytree(cache, stage/".work/sources")
    if groups - ADAPTERS.keys() - {"metis-erc20"}:
        packages(root, stage, build=bool(groups & BUILD.keys()))


def execute(stage, group, log):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", CARGO_TARGET_DIR=str(stage/".work/targets"))
    for k in ("PYTHONPATH", "PYTHONHOME", "LEAN_PATH", "LEAN_SRC_PATH", "GIT_DIR", "GIT_WORK_TREE"):
        env.pop(k, None)

    def run(cmd):
        subprocess.run(cmd, cwd=stage, check=True, env=env, stdout=log, stderr=subprocess.STDOUT)

    if group in BUILD:
        run(["lake", "build", *("+"+m for m in BUILD[group].split())])
    if group in ADAPTERS:
        run([sys.executable, "-B", "-c",
             "import sys; from tools.generated.rebuild import emit; emit(sys.argv[1])", group])
    else:
        run([*(["lake", "env"] if group in LAKE_ENV else []), sys.executable, "-B", *COMMANDS[group]])


def rebuild(root, manifest, producers=(), *, cache=None, out=None):
    """A scoped invocation also checks the full output set of each selected command."""
    root = root.resolve()
    if out and out.resolve().is_relative_to(root) and not out.resolve().is_relative_to(root/".work"):
        raise ValueError("Export only to a new directory outside the source tree or under .work")
    entries = {row["path"]:row for row in manifest["files"]}
    if manifest.get("version") != 1 or not entries or len(entries) != len(manifest["files"]):
        raise ValueError("Invalid or duplicate generated inventory")
    for name in entries:
        p = Path(name)
        if (not name.startswith(("Projects/", "Composition/")) or ".." in p.parts or p.as_posix() != name or (root/p).resolve() != root/p
                or (p.name != "Generated.lean" and "Generated" not in p.parts)):
            raise ValueError(f"Unsafe generated output {name}")
    manual = {name for name, row in entries.items() if row["producer"] == "manual"}
    targets = entries.keys() - manual
    reviewed = {row["path"]:row["sha256"] for row in manifest.get("reviewed", [])}
    if targets & reviewed.keys():
        raise ValueError(f"Generator overlaps a reviewed model: {sorted(targets & reviewed.keys())}")
    names = {entries[path]["producer"] for path in targets}
    wanted = set(producers) or names
    if wanted - names:
        raise ValueError(f"Unknown producer {sorted(wanted - names)}")
    groups = {GROUP[k] for k in wanted if k in GROUP}
    if groups & BUILD.keys():
        groups.add("recursion-core")
    if "recursion-programs" in groups:
        groups.add("projects")
    selected = {k for k, e in entries.items() if GROUP.get(e["producer"]) in groups}
    present = outputs(root)
    tracked = {name for name, row in entries.items() if row.get("tracked", True)}
    automatic = sum(entries[k]["automatic"] for k in selected)
    report = dict(status="failed", selected=len(selected), automatic=automatic, reviewed=len(selected)-automatic,
                  matched=[], missing=sorted(tracked-present),
                  extra=sorted(present-entries.keys()), modified=[], stale=[], missing_outputs=[],
                  extra_outputs=[], changed_inputs=[], unsupported=sorted(wanted-GROUP.keys()),
                  protected=[], errors=[])
    for path, pin in reviewed.items():
        if Path(path).is_absolute() or ".." in Path(path).parts or (root/path).resolve() != root/path:
            raise ValueError(f"Unsafe reviewed model {path}")
        if not (root/path).is_file() or digest(root/path) != pin:
            report["protected"].append(path)
    for name, entry in entries.items():
        if name in present and digest(root/name) != entry["sha256"]:
            report["modified"].append(name)
        for path, pin in entry["inputs"].items():
            if Path(path).is_absolute() or ".." in Path(path).parts or (root/path).resolve() != root/path:
                raise ValueError(f"Unsafe input {path}")
            if not (root/path).is_file() or digest(root/path) != pin:
                report["changed_inputs"].append(path)
    report["changed_inputs"] = sorted(set(report["changed_inputs"]))
    if any(report[k] for k in ("changed_inputs", "unsupported", "extra", "protected")):
        return report

    with TemporaryDirectory(prefix="formal-rebuild-") as tmp:
        stage = Path(tmp)/"tree"
        try:
            prepare(root, stage, cache or root/".work/sources", groups, targets)
        except (ValueError, OSError) as exc:
            report["errors"].append(f"Preparation failed: {exc}")
            return report
        original = {p:digest(stage/p) for p in files(stage)}
        for group in (*ADAPTERS, *COMMANDS):
            if group not in groups:
                continue
            expected = {name for name in selected if GROUP[entries[name]["producer"]] == group}
            if not expected:
                raise ValueError(f"No outputs for group {group}")
            before = outputs(stage)
            if before & expected:
                raise ValueError(f"Producer collision at {sorted(before & expected)}")
            print(f"Regenerating {group} ({len(expected)} files)", file=sys.stderr, flush=True)
            with (Path(tmp)/"generator.log").open("w+b") as log:
                try:
                    execute(stage, group, log)
                except (OSError, subprocess.CalledProcessError) as exc:
                    log.seek(max(0, log.tell()-6000))
                    report["errors"].append(f"{group}: {exc}\n{log.read().decode(errors='replace')}")
                    break
            produced = outputs(stage)-before
            report["missing_outputs"].extend(sorted(expected-produced))
            report["extra_outputs"].extend(sorted(produced-expected))
            if produced != expected:
                break
        current = {p:digest(stage/p) for p in files(stage)}
        report["protected"] = sorted(str(p) for p in original if original[p] != current.get(p))
        report["extra_outputs"].extend(sorted(str(p) for p in current.keys()-original.keys()
                                              if str(p) not in selected and str(p) not in report["extra_outputs"]))
        report["missing_outputs"] = sorted(selected-outputs(stage))
        if not report["errors"]:
            for name in sorted(selected):
                if (stage/name).is_file():
                    key = "matched" if current[Path(name)] == entries[name]["sha256"] else "stale"
                    report[key].append(name)
            if out and not (report["missing_outputs"] or report["extra_outputs"] or report["protected"]):
                out.mkdir(parents=True, exist_ok=False)
                for name in selected:
                    (out/name).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(stage/name, out/name)
    failures = set(report) - {"status", "selected", "matched", "automatic", "reviewed"}
    if selected and len(report["matched"]) == len(selected) and not any(report[k] for k in failures):
        report["status"] = "passed"
    return report


def main():
    from manifest import build
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--producer", action="append", default=[])
    parser.add_argument("--cache", type=Path, help="pinned .work/sources cache")
    parser.add_argument("--out", type=Path, help="export fresh files to a new directory")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        catalog = build(ROOT)
        report = rebuild(ROOT, catalog, args.producer, cache=args.cache, out=args.out)
        if report["status"] == "passed" and build(ROOT) != catalog:
            report["status"] = "failed"
            report["errors"].append("The checkout changed during the rebuild")
    except (ValueError, OSError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        report = dict(status="failed", errors=[str(exc)])
    if args.json:
        print(json.dumps(report, sort_keys=True))
    else:
        print(report["status"], len(report.get("matched", ())), "files matched")
        for k, items in report.items():
            if k not in ("status", "selected", "matched", "automatic", "reviewed") and items:
                print(k, *items, sep="\n  ")
    return int(report["status"] != "passed")


if __name__ == "__main__":
    raise SystemExit(main())
