"""Run upstream's pinned Hax frontend, check project output and compare scoped P3 definitions."""
import difflib
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
import tomllib

from sources import P3, PINS, ROOT, WORK, project, require, unpack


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


def check_project(out):
    hax(WORK / "kernels", out, TARGET)
    proc = out / "Kernels"
    expected = {"Extraction.lean", "Assumptions/FunsExternal.lean",
                "Extraction/FunsExternal.lean", "Extraction/Types.lean", "Extraction/Funs.lean"}
    for base in (proc, ROOT / "Kernels"):
        actual = {str(p.relative_to(base)) for p in base.rglob("*.lean")
                  if "Verification" not in p.parts and not p.name.endswith("_Template.lean")}
        require(actual == expected, f"Unexpected module set {actual}")
    for rel in sorted(expected):
        fresh = (proc / rel).read_text().rstrip("\n") + "\n"
        require(not re.search(r"\b(sorry|admit|axiom|opaque)\b", fresh),
                f"Unproved or external definition in {rel}")
        stored = (ROOT / "Kernels" / rel).read_text()
        if fresh != stored:
            diff = difflib.unified_diff(stored.splitlines(True), fresh.splitlines(True),
                                        fromfile="Kernels/" + rel, tofile="fresh/" + rel)
            raise SystemExit("Stale extraction. Review these changes.\n" + "".join(diff))
    print("PASS project extraction matches all five Lean files", flush=True)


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
    project()
    pin = PINS["Plonky3/Plonky3-lean"]["rev"]
    require(run(["git", "rev-parse", "HEAD"], P3).strip() == pin, "Wrong Plonky3-lean checkout")
    require(not run(["git", "diff", "HEAD", "--name-only"], P3), "Modified Plonky3-lean")
    submodule = run(["git", "rev-parse", "HEAD:plonky3"], P3).strip()
    require(submodule == PINS["p3"]["upstream"][1], "Plonky3-lean submodule pin mismatch")
    TC = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    TARGET = ["--targets", TC["target"]]
    os.environ["RUSTUP_TOOLCHAIN"] = TC["rust_toolchain"]
    require(TC["hax_commit"] in run(["cargo", "hax", "--version"], WORK / "kernels"),
            "Wrong Hax commit")
    tools = run(["cargo", "hax", "tools", "show"], WORK / "kernels")
    require(all(TC[k] in tools for k in ["charon", "aeneas"]), "Wrong backend versions")
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        check_project(Path(directory) / "projects")
        for tag in PINS["p3"]:
            check_arithmetic(tag, Path(directory))
