"""Reproduce the Hax, recursion builder and tape models and compare Plonky3 definitions."""
import argparse
import difflib
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
import tomllib
import sys

import deps

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "Projects/BitcoinStarkVerifier/WhirGc/extractor"))
sys.path.insert(0, str(BASE / "Projects/Ziren/ZkmRecursionCircuit/extractor"))
from complete import extract_complete
from reviewed import check_models
import recursion_models
from sources import (AGG, CIRCUIT, HAX_CRATES, PROVER, P3, PINS, ROOT,
                     WORK, project, require, unpack)
import tape_models

# Every hand-written model in a Generated or Model layer is registered with its component.
REVIEWED = {**recursion_models.REVIEWED, **tape_models.REVIEWED}


def run(cmd, cwd):
    return subprocess.check_output(cmd, cwd=cwd, text=True, stderr=subprocess.STDOUT)


def hax(crate, out, args):
    log = WORK / (out.name + ".log")
    print(f"Extracting {out.name} (log {log.relative_to(ROOT)})", flush=True)
    cmd = ["cargo", "hax", "into", "--output-dir", str(out), "lean",
           "--charon-args=" + shlex.join(args)]
    env = dict(os.environ, RUSTFLAGS=TC["rustflags"], CARGO_TARGET_DIR=str(WORK / "hax-target"))
    with log.open("w") as stream:
        subprocess.run(cmd, cwd=crate, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)


def hax_layout(crate):
    """Modules that Hax writes for a crate, with their places in the repository."""
    prefix = Path("Projects", crate.project, crate.module, "Generated")
    layout = {Path("Extraction.lean"): prefix.with_suffix(".lean"),
              Path("Extraction/Types.lean"): prefix / "Types.lean",
              Path("Extraction/Funs.lean"): prefix / "Funs.lean"}
    if crate in (PROVER, AGG):
        layout[Path("Assumptions/FunsExternal.lean")] = prefix / "Assumptions/FunsExternal.lean"
        layout[Path("Extraction/FunsExternal.lean")] = prefix / "FunsExternal.lean"
    return layout


def generated_modules(crate, output):
    """Keep Hax definitions unchanged, adapting only imports and the module paths."""
    hax(crate.path(), output, TARGET)
    base = output / crate.module
    files = {p.relative_to(base) for p in base.rglob("*.lean")
             if "Verification" not in p.parts and not p.name.endswith("_Template.lean")}
    layout = hax_layout(crate)
    require(files == layout.keys(), f"Unexpected Hax output for {crate.package}: {files}")

    prefix = Path("Projects", crate.project, crate.module, "Generated")
    namespace = ".".join(prefix.parts)
    for path in sorted(files):
        body = (base / path).read_text().rstrip("\n") + "\n"
        require(not re.search(r"\b(sorry|admit|axiom|opaque)\b", body),
                f"Unproved declaration in {crate.package}/{path}")
        body = body.replace(f"public import {crate.module}.Extraction.", f"public import {namespace}.")
        body = body.replace(f"public import {crate.module}.Assumptions.",
                            f"public import {namespace}.Assumptions.")
        # Hax leaves this cross-crate type reference qualified but omits the import.
        if crate == AGG and path == Path("Extraction/Funs.lean"):
            require("metis_da.DaPublicValues" in body, "Unexpected DA reference")
            body = body.replace("public import CoreModels\n",
                                "public import CoreModels\npublic import Projects.ZirenMetis.MetisDa.Generated\n")
        yield layout[path], body


def check_projects(tmp, write):
    outputs = extract_complete(tmp)
    tape_models.check_sources()
    for path, body in tape_models.extract_recordings(tmp).items():
        require(path not in outputs, f"Duplicate output {path}")
        outputs[path] = body
    for crate in HAX_CRATES:
        for path, body in generated_modules(crate, tmp / crate.package):
            require(path not in outputs, f"Duplicate output {path}")
            outputs[path] = body
    tape_models.check_inventory(outputs)
    sync_outputs(outputs, write)
    action = "wrote" if write else "matched"
    print(f"PASS {len(HAX_CRATES)} Hax crates, recursion builder and Bitcoin tape "
          f"{action} {len(outputs)} generated modules. Checked {len(REVIEWED)} reviewed models.",
          flush=True)


def sync_outputs(outputs, write, root=ROOT):
    require(outputs.keys().isdisjoint(REVIEWED), "Generator target overlaps a reviewed model")
    check_models(REVIEWED, root)
    stored = set()
    for crate in (*HAX_CRATES, CIRCUIT):
        component = root / "Projects" / crate.project / crate.module
        for layer in ("Generated", "Model"):
            stored.update(p.relative_to(root) for p in (component / layer).rglob("*.lean"))
            index = component / f"{layer}.lean"
            if index.is_file():
                stored.add(index.relative_to(root))
    obsolete = stored - outputs.keys() - REVIEWED.keys()
    require(not obsolete, f"Obsolete extraction files {obsolete}")
    for rel, fresh in outputs.items():
        path = root / rel
        if write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(fresh)
        else:
            require(path.is_file(), f"Missing module {rel}")
            old = path.read_text()
            if old != fresh:
                diff = difflib.unified_diff(old.splitlines(True), fresh.splitlines(True),
                                            fromfile=str(rel), tofile="fresh/" + str(rel))
                raise SystemExit("Stale extraction. Review these changes.\n" + "".join(diff))


def declarations(path):
    # Exact source including indentation, excluding docstrings with source locations.
    # Restricted to the pinned generator's top-level layout, not general Lean syntax.
    data = path.read_text()
    result = {}
    for item in re.finditer(r"^(def|structure|impl_def)\s+(\S+)[^\n]*(?:\n(?: [^\n]*|\}))*(?=\n|$)",
                            data, re.M):
        require(item[2] not in result, f"Duplicate declaration {item[2]}")
        result[item[2]] = item[0]
    return result


def compare(output, crate, lib, names):
    for part, keys in names.items():
        path = Path(lib, "Extraction", f"{part}.lean")
        fresh = declarations(output / path)
        proven = declarations(P3 / "crates" / crate / "extraction" / path)
        for key in keys:
            require(key in fresh and fresh[key] == proven.get(key), f"{output.name} mismatch {key}")


OPS = ["Add", "Sub", "Mul"]
MONTY = "monty_31.MontyField31"
PARAMS = "koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters"
MONTY_DECLS = {
    "Types": ["data_traits.MontyParameters", MONTY],
    "Funs": ["data_traits.MontyParameters.MONTY_MASK.default", MONTY + ".new_monty",
             MONTY + ".new", "utils.to_monty", "utils.from_monty",
             "utils.add", "utils.sub", "utils.monty_reduce"] + [
        f"{MONTY}.Insts.CoreOpsArith{op}MontyField31MontyField31.{op.lower()}" for op in OPS],
}
KB_DECLS = {"Types": ["koala_bear.KoalaBearParameters"],
            "Funs": [PARAMS + suffix for suffix in ["", ".PRIME", ".MONTY_BITS", ".MONTY_MU"]]}


def check_arithmetic(tag, tmp):
    p3 = unpack(tag, tmp)
    roots = [f"{{impl core::ops::arith::{op} for p3_monty_31::monty_31::MontyField31<_>}}::{op.lower()}"
             for op in OPS]
    roots += ["p3_monty_31::" + x for x in [
        "monty_31::MontyField31::new_monty", "monty_31::MontyField31::new",
        "utils::from_monty", "utils::to_monty", "utils::add", "utils::sub", "utils::monty_reduce"]]
    params = ["{impl p3_monty_31::data_traits::MontyParameters for "
              "p3_koala_bear::koala_bear::KoalaBearParameters}"]
    for crate, lib, entry, decls in [("monty-31", "P3Monty31", roots, MONTY_DECLS),
                                     ("koala-bear", "P3KoalaBear", params, KB_DECLS)]:
        output = tmp / (tag + "-" + crate)
        args = TARGET + TC["charon_args"] + [x for r in entry for x in ("--start-from", r)]
        hax(p3 / crate, output, args)
        compare(output, crate, lib, decls)
    count = sum(len(keys) for names in (MONTY_DECLS, KB_DECLS) for keys in names.values())
    require(count == 18, "Review the P3 comparison scope")
    print(f"PASS {tag} matches all {count} selected P3 declarations", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-projects", action="store_true",
                        help="Write generated modules, verify reviewed models and skip the P3 comparison")
    args = parser.parse_args()
    project()
    pin = PINS["Plonky3/Plonky3-lean"]["rev"]
    require(run(["git", "rev-parse", "HEAD"], P3).strip() == pin, "Wrong Plonky3-lean checkout")
    # The only accepted difference is the recorded Lean v4.37.0 patch, which changes proofs
    # and leaves every extracted file alone.
    require(deps.package("Plonky3Lean", check=True) == "verified", "Modified Plonky3-lean")
    require(not any(line.startswith("+++ ") and "/extraction/" in line
                    for line in (deps.PATCHES / "Plonky3Lean.patch").read_text().splitlines()),
            "The Lean v4.37.0 patch changes extracted Plonky3-lean files")
    submodule = run(["git", "rev-parse", "HEAD:plonky3"], P3).strip()
    require(submodule == PINS["p3"]["upstream"][1], "Plonky3-lean submodule pin mismatch")
    TC = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    TARGET = ["--targets", TC["target"]]
    os.environ["RUSTUP_TOOLCHAIN"] = TC["rust_toolchain"]
    require(TC["hax_commit"] in run(["cargo", "hax", "--version"], PROVER.path()),
            "Wrong Hax commit")
    tools = run(["cargo", "hax", "tools", "show"], PROVER.path())
    require(all(TC[k] in tools for k in ["charon", "aeneas"]), "Wrong backend versions")
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        check_projects(Path(directory), args.write_projects)
        if not args.write_projects:
            for tag in PINS["p3"]:
                check_arithmetic(tag, Path(directory))
