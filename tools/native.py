"""Compile the project functions against each pinned P3 tree in a separate Cargo graph."""
import os
import shutil
import subprocess
import tomllib

from sources import AGG, HAX_CRATES, DA, P3, PINS, ROOT, WORK, project, unpack

toolchain = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
os.environ["RUSTUP_TOOLCHAIN"] = toolchain["rust_toolchain"]

project()

for tag in PINS["p3"]:
    p3 = unpack(tag, WORK / "rust")
    test = WORK / f"check-{tag}"
    test.mkdir(exist_ok=True)
    dependencies = [
        f'{c.package} = {{path = "../{c.path().relative_to(WORK)}"}}' for c in HAX_CRATES
    ] + [
        f'original-{c.package} = {{package = "{c.package}", path = "../{c.path(True).relative_to(WORK)}"}}'
        for c in (DA, AGG)
    ]
    (test / "Cargo.toml").write_text(f"""[package]
name = "native"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "check-{tag}"
path = "../../tests/native.rs"
[dependencies]
p3-field = {{path = "../rust/{p3.name}/field"}}
p3-koala-bear = {{path = "../rust/{p3.name}/koala-bear"}}
""" + "\n".join(dependencies) + "\n")
    version = tomllib.loads((p3 / "Cargo.toml").read_text())["workspace"]["package"]["version"]
    shutil.copyfile(ROOT / "tests" / f"native-{version}.lock", test / "Cargo.lock")
    print(f"Native {tag} {PINS['p3'][tag][1]}", flush=True)
    subprocess.run(["cargo", "run", "--locked", "--target-dir", WORK / "native-target"],
                   cwd=test, check=True)
