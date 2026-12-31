"""Pinned bitvm-node circuit sources: digests, the Hax slice and the reviewed-model registry."""
from hashlib import sha256
from pathlib import Path
import sys
import tomllib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "BitvmGc"))
from source import ROOT, WORK, unpack_bitvm  # noqa: E402
sys.path.pop(0)

CRATE = "circuits/crates/header-chain/src"
REGISTRY = tomllib.loads((HERE / "modules.toml").read_text())


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def lines(repo, file, first, last):
    data = (repo / file).read_text().splitlines()
    return "\n".join(data[first - 1:last]) + "\n"


def check_sources(repo):
    """Every file a model or the slice reads has its registered digest."""
    for path, digest in REGISTRY["sources"].items():
        require(sha256((repo / path).read_bytes()).hexdigest() == digest,
                f"Unexpected circuit source at {path}")
    return len(REGISTRY["sources"])


def check_models(repo, root=ROOT):
    """Each reviewed model keeps its registered digest and its Rust lines are unchanged."""
    for name, spec in REGISTRY["models"].items():
        model = root / spec["lean"]
        require(sha256(model.read_bytes()).hexdigest() == spec["sha256"],
                f"Review the model {spec['lean']} and register its new digest")
        for item in spec["rust"]:
            text = lines(repo, item["file"], item["first"], item["last"])
            require(sha256(text.encode()).hexdigest() == item["sha256"],
                    f"Rust source of {name} changed at {item['file']}:{item['first']}")
            require(text.lstrip().startswith(item["starts"]),
                    f"Unexpected first line for {name} at {item['file']}:{item['first']}")
    return len(REGISTRY["models"])


def slice_files(repo):
    """The Rust slice given to Hax: `check_hash_valid` verbatim, made public."""
    body = lines(repo, CRATE + "/header_chain.rs", 334, 342)
    require(body.startswith("fn check_hash_valid(") and body.rstrip().endswith("}"),
            "header_chain.rs layout changed")
    return {"lib.rs": "#![no_std]\npub " + body}


MANIFEST = """[package]
name = "header-chain"
version = "0.1.0"
edition = "2024"
"""


def write_slice(repo, target):
    (target / "src").mkdir(parents=True, exist_ok=True)
    (target / "Cargo.toml").write_text(MANIFEST)
    for name, body in slice_files(repo).items():
        (target / "src" / name).write_text(body)
    return target


if __name__ == "__main__":
    from tempfile import TemporaryDirectory
    out = Path(sys.argv[1])
    with TemporaryDirectory(dir=WORK) as directory:
        write_slice(unpack_bitvm(Path(directory)), out)
    print(f"Wrote the header-chain slice to {out}")
