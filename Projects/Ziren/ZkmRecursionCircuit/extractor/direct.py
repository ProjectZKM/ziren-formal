"""Measure direct Hax translation of a pinned, unmodified recursion entry."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import tempfile
import tomllib
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
from probe import unpack_ziren
from sources import CIRCUIT, P3, WORK, require

ENTRIES = {
    "complete": "complete::assert_complete",
    "compose": "compress_jagged::verify_compress_jagged",
    "shrink": "wrap::verify_wrap_jagged",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("entry", choices=ENTRIES)
    parser.add_argument("--target", choices=("thumb", "host"), default="thumb")
    parser.add_argument("--opaque-builder", action="store_true")
    parser.add_argument("--llbc-only", action="store_true",
                        help="defer translation by passing -help to Aeneas")
    options = parser.parse_args()
    tc = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    env = dict(os.environ, RUSTUP_TOOLCHAIN=tc["rust_toolchain"], RUSTFLAGS=tc["rustflags"],
               CARGO_TARGET_DIR=str(WORK / "hax-direct"), CARGO_PROFILE_DEV_DEBUG="0")
    target = tc["target"] if options.target == "thumb" else "x86_64-unknown-linux-gnu"
    entry = "zkm_recursion_circuit::machine::" + ENTRIES[options.entry]
    args = ["--targets", target, *tc["charon_args"], "--start-from", entry]
    if options.opaque_builder:
        for name in ("builder::Builder", "builder"):
            args.extend(["--opaque", "zkm_recursion_compiler::ir::" + name])
    WORK.mkdir(exist_ok=True)
    label = f"{options.target}-{options.entry}-"
    out = Path(tempfile.mkdtemp(prefix=label, dir=WORK))
    with tempfile.TemporaryDirectory(dir=WORK) as temp:
        crate = unpack_ziren(Path(temp)) / CIRCUIT.directory

        def hax(*arguments):
            return subprocess.check_output(["cargo", "hax", *arguments], cwd=crate,
                                           env=env, text=True, stderr=subprocess.STDOUT)

        require(tc["hax_commit"] in hax("--version"), "Wrong Hax commit")
        tools = hax("tools", "show")
        require(all(tc[k] in tools for k in ("charon", "aeneas")), "Wrong backend versions")
        cmd = ["cargo", "hax", "-C", "--locked", "--no-default-features", ";",
               "into", "--output-dir", str(out), "lean"]
        if options.llbc_only:
            cmd.append("--aeneas-args=-help")
        cmd.append("--charon-args=" + shlex.join(args))
        print(shlex.join(cmd), flush=True)
        with (out / "hax.log").open("w") as log:
            proc = subprocess.run(cmd, cwd=crate, env=env, stdout=log, stderr=subprocess.STDOUT)
    llbc = out / "llbc/zkm_recursion_circuit.llbc"
    if llbc.is_file():
        print(f"{llbc} ({llbc.stat().st_size} bytes)")
    require(proc.returncode == 0, f"Hax exited {proc.returncode}. See {out}/hax.log")
    require(llbc.is_file() and llbc.stat().st_size, "Missing LLBC")
    if options.llbc_only:
        print("LLBC only. Aeneas translation deferred.")
    else:
        body = out / "ZkmRecursionCircuit/Extraction/Funs.lean"
        require(body.is_file() and body.stat().st_size, "Missing Lean function file")
        print(f"Inspect {body} for the entry, dependencies and assumptions before use.")


if __name__ == "__main__":
    main()
