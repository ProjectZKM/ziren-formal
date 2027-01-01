"""Fetch immutable inputs into .work/sources and stage a private Foundry project."""
from hashlib import sha256
from pathlib import Path
import subprocess
import tarfile
import tempfile
import tomllib

PROJECT = Path(__file__).resolve().parent
ROOT = PROJECT.parents[2]
CACHE = ROOT / ".work/sources"
MAIN = ("metisl2/metis", "78c17d3428dbe4d914fc4533866397822b3a49d2",
        "5ff84cf2a57a89e7f3cbbce408954378c3919fcca2dac5649142f80458943fe0")
LOCKED = ("felicityin/metis", "3a67f1470f8d76902b03a809a5cacabb3b6d36b9",
          "9438b5f8a16426d0200ca859e003d4e45bf627ff0db819a47128424ac5d59045")
HASHES = {
    "cab19933c33c2ad1d4c7a84864a3601dddfd16f3": "55d04b52de7ee78e036ec8fcf23f82fd65b05fc18c9f4a2bec825c224a85a178",
    "14f52c54d3a1eefbda3d4071efba24d3c1e07e8a": "3ce9e7283d01df8476a0801d47c66aff7a01ba3ccd9350290afe5925bae20055",
    "f3dae6e6ee381f25eb6a246f7da9b85c91a68219": "e1eab5f0891018e368a0417bfe266d93f8b9af9484e5a15b15f87f1f4b7c50aa",
}
SOLC = "solc-linux-amd64-v0.8.39+commit.ce47f2c8"
FOUNDRY = "foundry_v1.11.0_linux_amd64.tar.gz"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def fetch(url, name, digest):
    CACHE.mkdir(parents=True, exist_ok=True)
    target = CACHE / name
    with tempfile.TemporaryDirectory(dir=CACHE) as tmp:
        path = target if target.exists() else Path(tmp) / name
        if not path.exists():
            subprocess.run(["curl", "-fsSL", "--retry", "3", "--max-time", "600", url, "-o", path], check=True)
        check(sha256(path.read_bytes()).hexdigest() == digest, f"SHA-256 mismatch for {name}")
        if path != target:
            path.replace(target)
    return target


def archive(repo, rev, digest):
    return fetch(f"https://codeload.github.com/{repo}/tar.gz/{rev}", f"{rev}.tgz", digest)


def sources(directory):
    """Require byte agreement on Solidity, tests, profiles, fixtures and the bridge spec."""
    def contents(pin, unpack):
        result = {}
        with tarfile.open(archive(*pin)) as tar:
            for item in tar:
                name = item.name.partition("/")[2]
                if item.isfile() and (name.startswith(("contracts/", "spec/testvectors/bridge/"))
                                      or name == "spec/protocol/bridge.json"):
                    result[name] = sha256(tar.extractfile(item).read()).digest()
                    if unpack:
                        tar.extract(item, directory, filter="data")
        return result

    main = contents(MAIN, True)
    check(main and main == contents(LOCKED, False), "Bridge inputs differ across the two pins")
    repo = directory / ("metis-" + MAIN[1]) / "contracts"
    lock = tomllib.loads((repo / "soldeer.lock").read_text())["dependencies"]
    check({d["rev"] for d in lock} == set(HASHES), "Unexpected Solidity dependencies")
    for d in lock:
        project = d["git"].removeprefix("https://github.com/").removesuffix(".git")
        with tarfile.open(archive(project, d["rev"], HASHES[d["rev"]])) as tar:
            dest = repo / "dependencies" / (d["name"] + "-" + d["version"])
            tar.extractall(directory, filter="data")
            dest.parent.mkdir(exist_ok=True)
            (directory / (project.split("/")[-1] + "-" + d["rev"])).rename(dest)
    solc = fetch("https://binaries.soliditylang.org/linux-amd64/" + SOLC, SOLC,
                 "b8b0642d46838575d3177628b685564b52f51f2aee546cb4dce781951d23c666")
    solc.chmod(0o755)
    print(f"PASS {len(main)} shared Metis inputs and three locked dependencies")
    return repo, solc


def forge(directory):
    pkg = fetch("https://github.com/foundry-rs/foundry/releases/download/v1.11.0/" + FOUNDRY, FOUNDRY,
                "efd0d8fedb6d8d07c33a66ce3743fe146b63d5f7f673f3e5b77538a0e9088b99")
    with tarfile.open(pkg) as tar:
        tar.extract("forge", directory, filter="data")
    return directory / "forge"
