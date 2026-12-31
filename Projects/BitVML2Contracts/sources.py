"""Stage pinned Solidity sources and dependencies in an isolated build tree."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
WORK = REPO / ".work/solidity"
CACHE = WORK / "downloads"
CONTRACT = "GOATNetwork/bitvm-L2-contracts"
PIN = json.loads((REPO / "sources.json").read_text())[CONTRACT]
REV = PIN["rev"]
SOLC = "solc-linux-amd64-v0.8.28+commit.7893614a"
FORGE = "1c57854462289b2e71ee7654cd6666217ed86ffd"
# The first two dependencies are in foundry.lock. The nested dependency is
# the lib/openzeppelin-contracts gitlink in the upgradeable repository.
OZ = "lib/openzeppelin-contracts-upgradeable"
DEPS = {
    "lib/forge-std": ("foundry-rs/forge-std", "3b20d60d14b343ee4f908cb8079495c07f5e8981",
                      "eb94c3bd026342ae6955ce08f76aad648c586c003acebf5ee5d9b419a417076c"),
    OZ: ("OpenZeppelin/openzeppelin-contracts-upgradeable",
         "3d5fa5c24c411112bab47bec25cfa9ad0af0e6e8",
         "aa900568e7a902f59857e0658cc503634da51800ce3760c414d151237a4cc321"),
    f"{OZ}/lib/openzeppelin-contracts": (
        "OpenZeppelin/openzeppelin-contracts", "acd4ff74de833399287ed6b31b4debf6b2b35527",
        "7ca6287b8a0d0db67b5923c047365025e612dbaf58a49cbe74d05aa5213e36f9"),
}


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def fetch(url, name, digest):
    path = CACHE / name
    CACHE.mkdir(parents=True, exist_ok=True)

    def verify(file):
        check(hashlib.sha256(file.read_bytes()).hexdigest() == digest, f"Digest mismatch for {name}")

    if not path.exists():
        with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
            download = Path(tmp) / name
            subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location",
                            "--retry", "3", "--max-time", "240", url, "-o", download], check=True)
            verify(download)
            download.replace(path)
    verify(path)
    return path


def archive(directory, repo, rev, digest):
    path = fetch(f"https://codeload.github.com/{repo}/tar.gz/{rev}", f"{rev}.tgz", digest)
    with tarfile.open(path) as tar:
        tar.extractall(directory, filter="data")
    return directory / f"{repo.split('/')[-1]}-{rev}"


def stage(directory, *, full=False):
    """Select the stake dependency closure or the entire production src tree."""
    solc = fetch(f"https://raw.githubusercontent.com/ethereum/solc-bin/gh-pages/linux-amd64/{SOLC}",
                 SOLC, "9a0fb7e0db2c0641dbae1c5cc645dc686820c83af516226abb1c0a2f76636f25")
    solc.chmod(0o755)
    repo = archive(directory, CONTRACT, REV, PIN["archive_sha256"])
    lock = json.loads((repo / "foundry.lock").read_text())
    check({k: v["rev"] for k, v in lock.items()} == {k: DEPS[k][1] for k in ("lib/forge-std", OZ)},
          "Unexpected foundry.lock")
    project = directory / "build"
    for name, dep in DEPS.items():
        shutil.copytree(archive(directory, *dep), project / name, dirs_exist_ok=True)
    if full:
        shutil.copytree(repo / "src", project / "src")
    else:
        for name in ("StakeManagement", "PegBTC", "UpgradeableProxy", "interfaces/IStakeManagement",
                     "libraries/BtcUtils"):
            path = Path(f"src/{name}.sol")
            (project / path.parent).mkdir(parents=True, exist_ok=True)
            shutil.copyfile(repo / path, project / path)
    (project / "test").mkdir()

    profile = tomllib.loads((repo / "foundry.toml").read_text())["profile"]["default"]
    check(profile["solc_version"] == "0.8.28" and profile["optimizer"]
          and profile["optimizer-runs"] == 100 and profile["via_ir"], "Unexpected compiler settings")
    remaps = profile["remappings"] + ["forge-std/=lib/forge-std/src/"]
    (project / "foundry.toml").write_text(f"""[profile.default]
solc = {json.dumps(str(solc))}
optimizer = true
optimizer_runs = 100
via_ir = true
evm_version = "prague"
offline = true
ffi = false
auto_detect_remappings = false
remappings = {json.dumps(remaps)}
ast = true
build_info = true
extra_output = ["storageLayout", "irOptimized"]
""")
    return project
