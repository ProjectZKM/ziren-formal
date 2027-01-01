"""Local pins for the Metis bridge. Reuse the public, SHA256-checked source cache."""
from hashlib import sha256
import json
import tarfile
import tomllib

from tools.sources import PINS, SOURCES, download, require

ZM = "ProjectZKM/ziren-metis"
M = "metisl2/metis"
Z = "ProjectZKM/Ziren"
ARCHIVES = {
    "aggregation": (ZM, "c81d3a277b15b63262e8b3759a43791074123791",
                    "d427c13832de7fc3720a373d5881c222dae5792c1cb29afca8d5516ce4398152"),
    "aggregation_main": (ZM, "f7505ad2109c46f8306a048e8575d0a0bb6b0260",
                         "668c000ca3396024c11d1044118b22966dabd9fb2c35ceb646c5829cecfaea56"),
    "settlement": (M, "3a67f1470f8d76902b03a809a5cacabb3b6d36b9",
                   "9438b5f8a16426d0200ca859e003d4e45bf627ff0db819a47128424ac5d59045"),
    "settlement_main": (M, "78c17d3428dbe4d914fc4533866397822b3a49d2",
                        "5ff84cf2a57a89e7f3cbbce408954378c3919fcca2dac5649142f80458943fe0"),
    "prover": (Z, "e19220def7bf0619e6053d8f69a4fc3f4763284c",
               "3ee758b2471a30cb3cb2b36d205693b5068ff84361dc34b32f1866432a4b7a25"),
}
AGG = "crates/aggregation/src/lib.rs"
VERIFIER = "contracts/metis-verifier/src/MetisZirenVerifier.sol"
SCHEMA = "contracts/contracts/l1/SettlementRange.sol"
L1 = "contracts/contracts/l1/L1Settlement.sol"
PROTOCOL = "crates/da-blob/src/settlement.rs"
GUEST = "guest/aggregation/"
GUEST_VECTOR = "crates/aggregation/tests/data/accepted-range.json"
PROTOCOL_VECTOR = "spec/testvectors/da/accepted-range.json"
UTILS = "crates/prover/src/utils.rs"


def read(key, paths):
    repo, rev, digest = ARCHIVES[key]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/{repo}/tar.gz/{rev}", archive, digest)
    top = f"{repo.split('/')[1]}-{rev}/"
    with tarfile.open(archive) as tar:
        return {p: tar.extractfile(top + p).read().decode() for p in paths}


def check_cargo(lock, guest):
    packages = tomllib.loads(lock)["package"]
    for name in ["metis-protocol", "metis-da-blob"]:
        sources = [p["source"] for p in packages if p["name"] == name]
        require(sources == ["git+https://github.com/felicityin/metis.git?branch="
                            "feat%2Fmulti-batch-settlement-v2#" + ARCHIVES["settlement"][1]],
                f"Different resolved Metis source for {name}")
    for name in (["zkm-zkvm", "zkm-lib", "zkm-primitives"] if guest else ["zkm-prover"]):
        sources = [p["source"].replace("//Ziren", "/Ziren").replace(".git?", "?")
                   for p in packages if p["name"] == name]
        require(sources == [f"git+https://github.com/{Z}?tag=v2.2.2#{ARCHIVES['prover'][1]}"],
                f"Different resolved Ziren source for {name}")


def pinned():
    require(ARCHIVES["aggregation"][1] == PINS[ZM]["rev"], "Review Hax extraction revision")
    agg = read("aggregation", [*PINS[ZM]["sha256"], VERIFIER, GUEST_VECTOR, GUEST + "src/main.rs",
                               GUEST + "Cargo.toml", GUEST + "Cargo.lock", "Cargo.toml"])
    dependencies = read("prover", [UTILS])
    files = [L1, SCHEMA, PROTOCOL, PROTOCOL_VECTOR, "spec/protocol/bridge.json", "contracts/test/FreshERC20Bridge.t.sol",
             "contracts/contracts/l1/BatchManifest.sol", "contracts/contracts/l1/IProofVerifier.sol",
             "contracts/contracts/l1/L1BridgeDispatcher.sol", "contracts/contracts/l2/bridge/L2BridgeDispatcher.sol",
             "contracts/contracts/shared/proofs/OutboxStorage.sol"]
    settlement = read("settlement", files)
    for name, data in [("aggregation", agg), ("settlement", settlement)]:
        require(data == read(name + "_main", data), f"{name} differs from pinned main snapshot")
    for path, digest in PINS[ZM]["sha256"].items():
        require(sha256(agg[path].encode()).hexdigest() == digest, f"Different Hax input for {path}")
    require(sha256(dependencies[UTILS].encode()).hexdigest() == PINS[Z]["sha256"][UTILS],
            f"Different Hax input for {UTILS}")
    check_cargo(agg["Cargo.lock"], False)
    check_cargo(agg[GUEST + "Cargo.lock"], True)
    spec = json.loads(settlement["spec/protocol/bridge.json"])
    require(spec["direction"] == ["EthereumToMetis", "MetisToEthereum"]
            and spec["proof"]["acceptedExact"] == "uint64,bytes32"
            and spec["proof"]["acceptedHistorical"] == "uint64,bytes32,bytes[],bytes[],bytes[]"
            and spec["proof"]["applied"] == "bytes32,bytes[],bytes[],bytes[]"
            and spec["proof"]["settlement"]["recordWords"] == 12, "Bridge proof schema changed")
    return agg | settlement
