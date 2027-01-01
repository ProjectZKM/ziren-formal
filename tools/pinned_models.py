"""Reviewed Lean models pinned to source lines: digests, mutations and the axiom audit.

A component lists in its `modules.toml` the digests of the files it reads, and for each
reviewed model the digest of the Lean file and of the source lines it follows. The
component's `check.py` supplies the unpacked source and the mutations."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import tomllib

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def lines(repo, file, first, last):
    data = (repo / file).read_text().splitlines()
    return "\n".join(data[first - 1:last]) + "\n"


def check_sources(repo, registry):
    """Every file a model reads has its registered digest."""
    for path, digest in registry["sources"].items():
        require(sha256((repo / path).read_bytes()).hexdigest() == digest,
                f"Unexpected source at {path}")
    return len(registry["sources"])


def check_models(repo, registry, root=ROOT):
    """Each reviewed model keeps its registered digest and its source lines are unchanged."""
    for name, spec in registry["models"].items():
        model = root / spec["lean"]
        require(sha256(model.read_bytes()).hexdigest() == spec["sha256"],
                f"Review the model {spec['lean']} and register its new digest")
        for item in spec["source"]:
            require(item["file"] in registry["sources"], f"Unregistered file {item['file']}")
            text = lines(repo, item["file"], item["first"], item["last"])
            require(sha256(text.encode()).hexdigest() == item["sha256"],
                    f"Source of {name} changed at {item['file']}:{item['first']}")
            require(text.lstrip().startswith(item["starts"]),
                    f"Unexpected first line for {name} at {item['file']}:{item['first']}")
    return len(registry["models"])


def source_mutations(repo, registry, mutations):
    """A change of the source text must be caught twice: by the file digest and by the
    digest of the lines a model follows."""
    for file, before, after in mutations:
        path = repo / file
        text = path.read_text()
        require(text.count(before) == 1, f"Ambiguous source mutation in {file}: {before}")
        path.write_text(text.replace(before, after))
        for check, message in ((check_sources, "Source mutation not detected in"),
                               (check_models, "Source mutation outside the registered lines of")):
            try:
                check(repo, registry)
            except SystemExit:
                pass
            else:
                raise SystemExit(f"{message} {file}: {before}")
        path.write_text(text)
    check_sources(repo, registry)
    check_models(repo, registry)
    return len(mutations)


def no_holes(directory):
    for path in sorted(directory.glob("*.lean")):
        body = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        body = re.sub(r"--[^\n]*", "", body)
        require(not re.search(r"\b(sorry|admit|native_decide|axiom|opaque|unsafe)\b", body),
                f"Forbidden construct in {path.name}")


def audit(directory, namespace, expected):
    """`Audit.lean` prints the axioms of exactly `expected` theorems of the namespace."""
    module = directory.relative_to(ROOT)
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    result = subprocess.run(["lean", module / "Audit.lean"], cwd=ROOT, stdout=subprocess.PIPE,
                            text=True)
    result.check_returncode()
    entries = re.findall(
        r"^'" + re.escape(namespace) + r"\.([^']+)' "
        r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        result.stdout, re.MULTILINE)
    require(len(entries) == expected and len(dict(entries)) == expected,
            f"Audit of {namespace} covers {len(entries)} theorems, expected {expected}")
    for name, axioms in entries:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
        require(not extra, f"Unexpected axioms in {name} {sorted(extra)}")
    print(f"PASS {expected} theorems of {namespace} use only the allowed axioms")


def reject(directory, before, after, proof, theorem, model="Model"):
    """Compile the mutated model in a shadow root. The proof file must then fail, first
    inside the named theorem."""
    module = directory.relative_to(ROOT)
    source = (directory / f"{model}.lean").read_text()
    require(source.count(before) == 1, f"Ambiguous model mutation {before}")
    library = ROOT / ".lake/build/lib/lean"
    with TemporaryDirectory(dir=WORK) as stage:
        stage = Path(stage)
        # Lean resolves a module in the first root that has its top directory, so the
        # shadow root links everything beside the mutated model.
        here = Path()
        for part in module.parts:
            (stage / here / part).mkdir()
            for other in (library / here).iterdir():
                if other.name != part:
                    (stage / here / other.name).symlink_to(other)
            here /= part
        for built in (library / module).iterdir():
            if built.stem.split(".")[0] != model:
                (stage / module / built.name).symlink_to(built)
        (stage / module / f"{model}.lean").write_text(source.replace(before, after))
        shutil.copyfile(directory / f"{proof}.lean", stage / module / f"{proof}.lean")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), os.environ["LEAN_PATH"]]))
        done = subprocess.run(["lean", "-R", ".", "-o", module / f"{model}.olean",
                               module / f"{model}.lean"], cwd=stage, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(done.returncode == 0, f"Mutation broke {model} before {theorem}\n{done.stdout}")
        body = (directory / f"{proof}.lean").read_text()
        start = body.index(f"theorem {theorem} ")
        end = body.find("\ntheorem ", start)
        lo, hi = body[:start].count("\n") + 1, body[:end].count("\n") + 1
        result = subprocess.run(["lean", "-R", ".", module / f"{proof}.lean"], cwd=stage, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        failed = [int(x) for x in re.findall(re.escape(proof) + r"\.lean:(\d+):\d+: error",
                                             result.stdout)]
        require(result.returncode != 0 and failed and lo <= min(failed) <= hi,
                f"Expected the first failure in {theorem}\n{result.stdout[:2000]}")
    print(f"PASS model mutation rejected by {theorem}", flush=True)
