"""Recover the hash sample from Rust rows. Only the pinned digest authorizes Lean bytes."""
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from tools.generated.manifest import EXTRACTOR, SAMPLE_PIN

MACHINE = "Projects/Ziren/ZkmCoreMachine"
OUTPUT = MACHINE + "/HashSample/Generated.lean"
PINS = "tools/generated/manifest.py"
REQUIRED = {
    "sources.json", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    "tools/sources.py", "tools/pinned_models.py",
    "Projects/Ziren/ZkmRecursionCircuit/extractor/probe.py",
    MACHINE + "/Hash/check.py", MACHINE + "/Hash/sample_cache.py",
    MACHINE + "/Hash/extractor/sample.rs",
}


def digest(data):
    return sha256(data).hexdigest()


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def identity(root, p3):
    inputs = {}
    for name in sorted(REQUIRED):
        path = root/name
        if path.is_symlink() or not path.resolve().is_relative_to(root.resolve()) or not path.is_file():
            raise ValueError(f"Missing or unsafe hash sample input: {name}")
        inputs[name] = digest(path.read_bytes())

    sources = json.loads((root/"sources.json").read_bytes())
    ziren = sources["ProjectZKM/Ziren"]
    package = sources["Plonky3/Plonky3-lean"]["rev"]
    deps = json.loads((root/"lake-manifest.json").read_bytes())["packages"]
    if [p["rev"] for p in deps if p["name"] == "Plonky3Lean"] != [package]:
        raise ValueError("Plonky3 source and Lake pin disagree")
    config = (p3/"toolchain.toml").read_bytes()
    rust = tomllib.loads(config.decode())["extractor"]["rust_toolchain"]
    lean = (root/"lean-toolchain").read_text().strip()
    if (EXTRACTOR["revision"] != package
            or EXTRACTOR["sha256"] != digest(config) or EXTRACTOR["rust_toolchain"] != rust
            or os.environ.get("RUSTUP_TOOLCHAIN") != rust):
        raise ValueError("Expected the pinned extractor and Rust toolchains")
    versions = {tool: subprocess.check_output([tool, "--version", "--verbose"], cwd=root,
                                              text=True, timeout=30).strip() for tool in ("cargo", "rustc")}
    return dict(version=1, inputs=inputs, output=OUTPUT, sha256=SAMPLE_PIN,
                source=dict(revision=ziren["rev"], archive=ziren["archive_sha256"],
                            lock=ziren["sha256"]["Cargo.lock"]),
                toolchain=dict(lean=lean, plonky3=package,
                               extractor=digest(config), rust=rust, python=sys.version, **versions))


def publish(path, data):
    """Publish only complete regular files, without touching a valid file's timestamp."""
    if not path.is_symlink() and path.is_file() and path.read_bytes() == data:
        return
    with TemporaryDirectory(dir=path.parent) as temporary:
        pending = Path(temporary)/"new"
        pending.write_bytes(data)
        pending.replace(path)


def receipt(key, metadata, rows):
    return encode(dict(key=key, metadata=metadata, rows_sha256=digest(rows)))


def rendered(render, raw, metadata):
    data = render(raw.decode()).encode()
    if digest(data) != metadata["sha256"]:
        raise ValueError(f"Hash sample differs from the pin in {PINS}. Generated SHA-256 {digest(data)}")
    return data


def cached(folder, key, metadata, render):
    payload, record = folder/"rows.txt", folder/"receipt.json"
    try:
        # Reject oversized malformed data before decoding. The fixed 144 rows take under 0.5 MiB.
        if any(p.is_symlink() or not p.is_file() or p.stat().st_size > 1024**2 for p in (payload, record)):
            return None
        raw = payload.read_bytes()
        if record.read_bytes() != receipt(key, metadata, raw):
            return None
        return rendered(render, raw, metadata)
    except (OSError, ValueError, LookupError, SystemExit):
        # The original renderer rejects malformed tables with sources.require (SystemExit).
        return None


def ensure(root, work, p3, generate, render, *, refresh=False):
    """Serialize the direct extraction and the cache path, including the shared Cargo log."""
    cache = work/"hash-sample"
    cache.mkdir(parents=True, exist_ok=True)
    if cache.is_symlink():
        raise ValueError("Unexpected hash sample cache symlink")
    with os.fdopen(os.open(cache/"lock", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600), "r+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        metadata = identity(root, p3)
        key = digest(encode(metadata))
        folder = cache/key
        folder.mkdir(exist_ok=True)
        if folder.is_symlink():
            raise ValueError("Unexpected hash sample entry symlink")
        data = None if refresh else cached(folder, key, metadata, render)
        hit = data is not None
        if not hit:
            raw = generate().encode()
            data = rendered(render, raw, metadata)
            # Recheck inputs after any slow source download and Cargo build.
            if metadata != identity(root, p3):
                raise ValueError("Hash sample inputs changed during generation")
            publish(folder/"rows.txt", raw)
            publish(folder/"receipt.json", receipt(key, metadata, raw))
        output = root/OUTPUT
        if output.is_symlink() or output.parent.resolve() != output.parent:
            raise ValueError("Unexpected hash sample destination")
        output.parent.mkdir(parents=True, exist_ok=True)
        if refresh and output.exists() and output.read_bytes() != data:
            raise ValueError(f"Stale extraction {OUTPUT}. Review or use --restore-sample.")
        publish(output, data)
        print(f"PASS {OUTPUT} {'cache hit' if hit else 'reproduced from Rust'} {key}", flush=True)
        return hit
