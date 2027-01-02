"""Construct isolated, hash-checked Rust slices with the upstream crate boundaries."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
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
        # Parallel checks can miss the same archive. Only publish complete,
        # verified bytes and keep the rename on the destination filesystem.
        with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
            candidate = Path(tmp) / path.name
            subprocess.run(["curl", "-fsSL", "--retry", "3", "--max-time", "240",
                            "-o", candidate, url], check=True)
            require(sha256(candidate.read_bytes()).hexdigest() == expected,
                    f"Digest mismatch for {url}")
            candidate.replace(path)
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


@dataclass(frozen=True)
class Crate:
    repo: str
    project: str
    directory: str
    package: str

    @property
    def module(self):
        return "".join(word.capitalize() for word in self.package.split("-"))

    @property
    def source(self):
        return SOURCES / self.repo.split("/")[1] / self.directory

    def path(self, original=False):
        return WORK / ("native" if original else "projects") / self.project / self.package

    def lines(self, file, first, last):
        data = (self.source / "src" / file).read_text().splitlines()
        return "\n".join(data[first - 1:last]) + "\n"

    def write(self, files, dependencies="", original=False):
        package = tomllib.loads((self.source / "Cargo.toml").read_text())["package"]
        require(package["name"] == self.package, f"Wrong package in {self.directory}")
        edition = package["edition"]
        if edition == {"workspace": True}:
            root = SOURCES / self.repo.split("/")[1] / "Cargo.toml"
            edition = tomllib.loads(root.read_text())["workspace"]["package"]["edition"]
        # Two local versions let Cargo link both Metis variants in the same test binary.
        version = "0.1.0-original" if original else "0.1.0"
        manifest = (f'[package]\nname = "{self.package}"\nversion = "{version}"\n'
                    f'edition = "{edition}"\n')
        if dependencies:
            manifest += "\n[dependencies]\n" + dependencies
        root = self.path(original)
        (root / "src").mkdir(parents=True, exist_ok=True)
        (root / "Cargo.toml").write_text(manifest)
        for name, content in files.items():
            (root / "src" / name).write_text(content)


PROVER = Crate("ProjectZKM/Ziren", "Ziren", "crates/prover", "zkm-prover")
DA = Crate("ProjectZKM/ziren-metis", "ZirenMetis", "crates/da", "metis-da")
AGG = Crate("ProjectZKM/ziren-metis", "ZirenMetis", "crates/aggregation", "metis-aggregation")
WHIR = Crate("GOATNetwork/bitcoin-stark-verifier", "BitcoinStarkVerifier", "whir-gc", "whir-gc")
HAX_CRATES = (PROVER, DA, AGG, WHIR)
CIRCUIT = Crate("ProjectZKM/Ziren", "Ziren", "crates/recursion/circuit", "zkm-recursion-circuit")
RECURSION = Path("Projects", CIRCUIT.project, CIRCUIT.module)
COMPLETE_MODULE = RECURSION / "Generated/AssertComplete.lean"
CALLER_MODULE = RECURSION / "Generated/Callers.lean"
SHRINK_MODULE = RECURSION / "Generated/Shrink.lean"
FOLD_MODULE = RECURSION / "Generated/Compose.lean"
KEY_MODULE = RECURSION / "Generated/KeyPaths.lean"
PROGRAM_MODULE = RECURSION / "Generated/Programs.lean"
BOUNDS_MODULE = RECURSION / "Model/Bounds.lean"
SUMCHECK_MODULE = RECURSION / "Model/Sumcheck.lean"
MIXING_MODULE = RECURSION / "Generated/Mixing.lean"
TRANSCRIPT_MODULE = RECURSION / "Generated/Transcript.lean"
LAYOUT_MODULE = RECURSION / "Generated/Layout.lean"
TAPE_ORDER_MODULE = RECURSION / "Generated/Tape.lean"
NATIVE_ORDER_MODULE = RECURSION / "Generated/NativeTape.lean"
NATIVE_VALUES_MODULE = RECURSION / "Generated/NativeValues.lean"
NATIVE_SOURCE = "crates/pcs/src"
STREAM_MODULE = RECURSION / "Generated/Stream.lean"
QUERY_MODULE = RECURSION / "Model/Query.lean"
WHIR_MODULE = RECURSION / "Model/Whir.lean"
OPENING_MODULE = RECURSION / "Model/Opening.lean"
STACK_MODULE = RECURSION / "Model/Stack.lean"
INNER_MODULE = RECURSION / "Generated/Inner.lean"
BRANCH_MODULE = RECURSION / "Generated/Branch.lean"
PREFIX_MODULE = RECURSION / "Model/Prefix.lean"
BINDING_MODULE = RECURSION / "Model/Binding.lean"
AREA_MODULE = RECURSION / "Model/Area.lean"
REDUCTION_MODULE = RECURSION / "Model/Reduction.lean"
HEIGHTS_MODULE = RECURSION / "Model/Heights.lean"
SHARD_MODULE = RECURSION / "Model/Shard.lean"
ZERO_MODULE = RECURSION / "Model/Zerocheck.lean"
SKIP_MODULE = RECURSION / "Model/Skip.lean"
LEAVES_MODULE = RECURSION / "Model/Leaves.lean"
TABLE_MODULE = RECURSION / "Model/Table.lean"
LOGUP_MODULE = RECURSION / "Model/Logup.lean"
DUPLEX_MODULE = RECURSION / "Model/Duplex.lean"
CHALLENGER_MODULE = RECURSION / "Model/Challenger.lean"


def metis():
    # Only the original DA crate depends on the Solidity macro.
    alloy = 'alloy-primitives = {version = "=1.7.3", default-features = false}\n'
    sol = 'alloy-sol-types = {version = "=1.7.3", default-features = false}\n'
    da = DA.lines("lib.rs", 85, 119)
    DA.write({"lib.rs": "#![no_std]\nuse alloy_sol_types::sol;\n" + da}, sol, original=True)
    fields = ["startHeight", "endHeight", "startExecutionTime", "endExecutionTime"]
    require(all(f"uint64 {name};" in da for name in fields), "DA layout changed")
    projection = ("#![no_std]\n#![allow(non_snake_case)]\n\npub struct DaPublicValues {\n"
                  + "".join(f"    pub {name}: u64,\n" for name in fields) + "}\n")
    DA.write({"lib.rs": projection})

    header = "#![no_std]\nuse metis_da::DaPublicValues;\n"
    dependency = 'metis-da = {path = "../metis-da"}\n'
    functions = AGG.lines("lib.rs", 300, 307) + "\n" + AGG.lines("lib.rs", 317, 323)
    AGG.write({"lib.rs": header + "use alloy_primitives::B256;\n\n" + functions},
              dependency + alloy, original=True)
    # Aeneas build-41977a5 leaves the mutable chunk iterator as an external.
    old = """    for (chunk, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(vkey) {
        *chunk = word.to_be_bytes();
    }
"""
    require(functions.count(old) == 1, "Unexpected vkey_commitment implementation")
    unrolled = "".join(
        f"    bytes[{4*i}..{4*i+4}].copy_from_slice(&vkey[{i}].to_be_bytes());\n"
        for i in range(8))
    AGG.write({"lib.rs": header + "pub type B256 = [u8; 32];\n\n"
               + functions.replace(old, unrolled)}, dependency)


def project():
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(fetch, sorted({crate.repo for crate in HAX_CRATES})))
    PROVER.write({"lib.rs": "#![no_std]\npub mod utils;\n",
                  "utils.rs": PROVER.lines("utils.rs", 170, 177)})
    WHIR.write({"lib.rs": "#![no_std]\npub mod binary_tape;\n",
                "binary_tape.rs": WHIR.lines("binary_tape.rs", 84, 103)})
    metis()
    print("Verified the project sources and built four Rust crate slices.", flush=True)


if __name__ == "__main__":
    project()
