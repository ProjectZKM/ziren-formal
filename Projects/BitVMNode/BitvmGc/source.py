"""Verified source input shared by the BitVM graph and timelock checks."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory
import tomllib

ROOT = Path(__file__).resolve().parents[3]
WORK = ROOT / ".work"
PINS = json.loads((ROOT / "sources.json").read_text())
REPO = "GOATNetwork/bitvm-node"
PIN = PINS[REPO]
REV = PIN["rev"]
URL = f"https://codeload.github.com/{REPO}/tar.gz/{REV}"


def download(url, target, digest):
    def verify(path):
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Digest mismatch at {path}")

    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists():
        with TemporaryDirectory(dir=target.parent) as cache:
            tmp = Path(cache) / target.name
            subprocess.run(["curl", "-fsSL", "--retry", "3", "--max-time", "240",
                            "-o", tmp, url], check=True)
            verify(tmp)
            tmp.replace(target)
    verify(target)


def unpack_bitvm(directory):
    archive = WORK / "sources" / f"{REV}.tgz"
    download(URL, archive, PIN["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(directory, filter="data")
    repo = directory / f"bitvm-node-{REV}"
    for path, digest in PIN["sha256"].items():
        if sha256((repo / path).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Unexpected BitVM source at {path}")
    packages = tomllib.loads((repo / "Cargo.lock").read_text())["package"]
    source, rev, _ = PINS["p3"][PIN["p3"]]
    for name in ("p3-koala-bear", "p3-monty-31", "p3-field"):
        if [p["source"] for p in packages if p["name"] == name] != [f"git+https://github.com/{source}#{rev}"]:
            raise SystemExit(f"Unexpected {name} revision in BitVM lockfile")
    return repo
