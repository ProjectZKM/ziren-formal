"""Recover the historical proof input named by the pinned Ziren snippets guide."""
from pathlib import Path
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sources import WORK, download, require

NAME = "ziren-fv-lean-20261001b"
URL = f"https://zkm-toolchain.s3.amazonaws.com/fv/{NAME}.tar.gz"
SHA = "a2ade9f757ee2b8cf3104bafcee836ef5554648e2f25cdf8e3f0289d533e6393"


def unpack(stage):
    archive = WORK / "legacy/archive.tar.gz"
    download(URL, archive, SHA)
    with tarfile.open(archive) as tar:
        tar.extractall(stage, filter="data")
    snapshot = stage / NAME
    require((snapshot / "BASE_COMMIT.txt").read_text().strip() == "f20eafb2",
            "Unexpected historical Ziren base")
    return snapshot


def rebuild_reference(snapshot):
    """Follow crates/fv/lean4/snippets/README.md at 72bd054, lines 27–38."""
    tools = snapshot / "src/crates/fv/lean4/snippets/tools"
    module = (snapshot / "generated/DivRem.lean").read_text().split("namespace DivRem_is_div\n", 1)[1]
    block = module.split("def constraints_0 (w : W) : Prop :=\n", 1)[1].split("\ndef constraints ", 1)[0]
    lines = [line.strip() for line in block.splitlines() if line.strip() and not line.startswith("def ")]
    (tools / "divrem_reference.txt").write_text("\n".join(f"c{i}: {line}" for i, line in enumerate(lines)))
    return tools
