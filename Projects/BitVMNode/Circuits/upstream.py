"""Rerun Hax on the pinned header-chain slice and compare with the stored Lean modules.

Needs the `cargo hax` build pinned in Plonky3-lean's toolchain.toml. `--from DIR`
compares or writes from an existing Hax output directory made from the same slice."""
import argparse
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pinned import HERE, ROOT, WORK, require, unpack_bitvm, write_slice

PREFIX = HERE.relative_to(ROOT) / "Generated"
NAMESPACE = ".".join(PREFIX.parts)


def hax(crate, out):
    tc = tomllib.loads((ROOT / ".lake/packages/Plonky3Lean/toolchain.toml").read_text())["extractor"]
    env = dict(os.environ, RUSTUP_TOOLCHAIN=tc["rust_toolchain"], RUSTFLAGS=tc["rustflags"],
               CARGO_TARGET_DIR=str(WORK / "hax-target"))
    version = subprocess.check_output(["cargo", "hax", "--version"], cwd=crate, env=env, text=True)
    require(tc["hax_commit"][:10] in version, "Wrong Hax commit")
    args = ["--targets", tc["target"], "--opaque", "{impl core::fmt::Debug for _}"]
    subprocess.run(["cargo", "hax", "into", "--output-dir", str(out), "lean",
                    "--charon-args=" + shlex.join(args)], cwd=crate, env=env, check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)


def modules(output):
    """Hax definitions unchanged. Only imports and module paths are adapted."""
    base = output / "HeaderChain"
    files = {p.relative_to(base) for p in base.rglob("*.lean")
             if "Verification" not in p.parts and not p.name.endswith("_Template.lean")}
    expected = {"Extraction.lean", "Extraction/Types.lean", "Extraction/Funs.lean",
                "Extraction/TypesExternal.lean", "Extraction/FunsExternal.lean",
                "Assumptions/TypesExternal.lean", "Assumptions/FunsExternal.lean"}
    require({str(p) for p in files} == expected, f"Unexpected Hax output {sorted(map(str, files))}")
    result = {}
    for path in sorted(files):
        body = (base / path).read_text().rstrip("\n") + "\n"
        require(not re.search(r"\b(sorry|admit|axiom|opaque)\b", body),
                f"Unproved declaration in {path}")
        body = body.replace("public import HeaderChain.Extraction.", f"public import {NAMESPACE}.")
        body = body.replace("public import HeaderChain.Assumptions.",
                            f"public import {NAMESPACE}.Assumptions.")
        if path == Path("Extraction.lean"):
            target = PREFIX.with_suffix(".lean")
        elif path.parent.name == "Extraction":
            target = PREFIX / path.name
        else:
            target = PREFIX / path
        result[target] = body
    return result


def stored():
    found = {p.relative_to(ROOT) for p in (ROOT / PREFIX).rglob("*.lean")}
    if (ROOT / PREFIX).with_suffix(".lean").is_file():
        found.add(PREFIX.with_suffix(".lean"))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from", dest="source", type=Path)
    parser.add_argument("--write", action="store_true")
    opts = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        stage = Path(directory)
        output = opts.source
        if output is None:
            crate = write_slice(unpack_bitvm(stage / "source"), stage / "slice")
            output = stage / "out"
            hax(crate, output)
        fresh = modules(output)
    if opts.write:
        for rel, body in fresh.items():
            (ROOT / rel).parent.mkdir(parents=True, exist_ok=True)
            (ROOT / rel).write_text(body)
    require(stored() == set(fresh), f"Obsolete or missing generated files {stored() ^ set(fresh)}")
    for rel, body in fresh.items():
        require((ROOT / rel).read_text() == body, f"Stale extraction {rel}. Review the change.")
    print(f"PASS Hax output matches {len(fresh)} generated modules")


if __name__ == "__main__":
    main()
