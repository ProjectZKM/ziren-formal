"""Materialize a fresh copy of the pinned Fleet workspace for each check."""
from hashlib import sha256
from pathlib import Path
import sys
import tarfile
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from sources import PINS, ROOT, WORK, download, require

REPO = "ProjectZKM/zkm-fleet"
PIN = PINS[REPO]
REV = PIN["rev"]
URL = f"https://codeload.github.com/{REPO}/tar.gz/{REV}"


def unpack_fleet(directory):
    archive = WORK / "sources" / f"{REV}.tgz"
    download(URL, archive, PIN["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(directory, filter="data")
    repo = directory / f"zkm-fleet-{REV}"
    for path, digest in PIN["sha256"].items():
        require(sha256((repo / path).read_bytes()).hexdigest() == digest, f"Unexpected input: {path}")
    packages = tomllib.loads((repo / "Cargo.lock").read_text())["package"]
    source, rev, _ = PINS["p3"][PIN["p3"]]
    for name in ("p3-koala-bear", "p3-monty-31", "p3-field"):
        require([pkg["source"] for pkg in packages if pkg["name"] == name] ==
                [f"git+https://github.com/{source}#{rev}"], f"Unexpected {name} revision")
    return repo
