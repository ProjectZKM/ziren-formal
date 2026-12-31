"""Build the four-function Rust slice from immutable, hash-checked project inputs."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
PINS = json.loads((ROOT / "sources.json").read_text())
P3 = ROOT / ".lake/packages/Plonky3Lean"
SOURCES = WORK / "sources"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def download(url, path, expected):
    path.parent.mkdir(exist_ok=True, parents=True)
    if not path.exists():
        with tempfile.NamedTemporaryFile(dir=path.parent) as temp:
            subprocess.run(["curl", "-fsSL", "--retry", "3", "--max-time", "240",
                            "-o", temp.name, url], check=True)
            data = Path(temp.name).read_bytes()
            require(sha256(data).hexdigest() == expected, f"Digest mismatch for {url}")
            path.write_bytes(data)
    require(sha256(path.read_bytes()).hexdigest() == expected, f"Digest mismatch for {path}")


def fetch(repo):
    spec = PINS[repo]
    dest = SOURCES / repo.split("/")[1]
    for path, digest in spec["sha256"].items():
        download(f"https://raw.githubusercontent.com/{repo}/{spec['rev']}/{path}",
                 dest / path, digest)
    source, rev, _ = PINS["p3"][spec["p3"]]
    packages = tomllib.loads((dest / "Cargo.lock").read_text())["package"]
    for name in ["p3-koala-bear", "p3-monty-31", "p3-field"]:
        deps = [p["source"] for p in packages if p["name"] == name]
        require(len(deps) == 1 and deps[0].split("?")[0].split("#")[0] ==
                "git+https://github.com/" + source and deps[0].endswith("#" + rev),
                f"{repo} does not use the expected {name}")


def unpack(tag, dest):
    repo, rev, digest = PINS["p3"][tag]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/{repo}/tar.gz/{rev}", archive, digest)
    with tarfile.open(archive) as tar:
        tar.extractall(dest, filter="data")
    return dest / f"Plonky3-{rev}"


def project():
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(fetch, [r for r, v in PINS.items() if "sha256" in v]))
    def lines(path, first, last):
        return "\n".join((SOURCES / path).read_text().splitlines()[first-1:last])

    # Keep the code under test unchanged. Project the four fields read from the
    # sol! type and use the byte array representation of alloy's FixedBytes<32>.
    da = lines("ziren-metis/crates/da/src/lib.rs", 89, 107)
    fields = ["startHeight", "endHeight", "startExecutionTime", "endExecutionTime"]
    require(all(f"uint64 {name};" in da for name in fields), "DA layout changed")
    header = ("#![no_std]\n#![allow(non_snake_case)]\n\npub struct DaPublicValues {\n"
              + "".join(f"    pub {name}: u64,\n" for name in fields)
              + "}\n\npub type B256 = [u8; 32];")
    agg = "ziren-metis/crates/aggregation/src/lib.rs"
    native_header = ("#![no_std]\nuse alloy_primitives::B256;\nuse alloy_sol_types::sol;\n"
                     + lines("ziren-metis/crates/da/src/lib.rs", 85, 119))
    functions = "\n\n".join([
        lines("Ziren/crates/prover/src/utils.rs", 170, 177),
        lines(agg, 300, 307), lines(agg, 317, 323),
        lines("bitcoin-stark-verifier/whir-gc/src/binary_tape.rs", 84, 103),
    ]) + "\n"
    raw = header + "\n\n" + functions
    original = native_header + "\n\n" + functions
    # Aeneas build-41977a5 leaves the mutable chunk iterator as an external.
    # Unroll just that fixed loop. The original stays in the native test.
    old = """    for (chunk, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(vkey) {
        *chunk = word.to_be_bytes();
    }
"""
    require(raw.count(old) == 1, "Unexpected vkey_commitment implementation")
    unrolled = "".join(
        f"    bytes[{4*i}..{4*i+4}].copy_from_slice(&vkey[{i}].to_be_bytes());\n"
        for i in range(8))
    for name, code in [("original", original), ("kernels", raw.replace(old, unrolled))]:
        crate = WORK / name
        (crate / "src").mkdir(parents=True, exist_ok=True)
        manifest = f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2021"\n'
        if name == "original":
            manifest += '[dependencies]\n'
            for dep in ("alloy-primitives", "alloy-sol-types"):
                manifest += f'{dep} = {{version = "=1.7.3", default-features = false}}\n'
        (crate / "Cargo.toml").write_text(manifest)
        (crate / "src/lib.rs").write_text(code)
    print("Verified project source hashes and Cargo.lock pins. Built both Rust slices.")


if __name__ == "__main__":
    project()
