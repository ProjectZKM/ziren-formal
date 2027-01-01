#!/usr/bin/env python3
"""Check pinned gitlinks and run ZKM and Metis Foundry suites with independent solc builds."""

import argparse
import configparser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from sources import SOURCES, WORK, download, require

LOCK = HERE / "native.lock.json"
PIN = json.loads(LOCK.read_text())
BACKENDS = ("Groth16", "Plonk")
METIS_TESTS = {
    "testL1AuthorityHashVectors()", "testConfigHashVectors()", "testProofConfigHashVectors()",
    "testTellsItsConfiguration()", "testVerifiesOverTheValuesAndItsFourWords()",
    "testRefusesValuesOfAnotherConfiguration()", "testAProofOfOtherProgramsFails()",
    "testRejectsAnIncompleteConfiguration()", "testDeploymentReadsTheProversDocument()",
}


def wrapper_tests(name):
    failures = ("WrongVerifierSelector", "InvalidProof", "InvalidPublicValues", "InvalidProgramVKey")
    return {f"test_VerifyProof_When{name}()"} | {
        f"test_RevertVerifyProof_When{name}_{failure}()" for failure in failures
    }


def unpack(stage, repo, rev, archive_sha256, files=None, submodule=None):
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/{repo}/tar.gz/{rev}", archive, archive_sha256)
    with tarfile.open(archive) as tar:
        tar.extractall(stage, filter="data")
    root = stage / f"{repo.split('/')[1]}-{rev}"
    for file, digest in (files or {}).items():
        require(sha256((root / file).read_bytes()).hexdigest() == digest,
                f"File mismatch at {repo}@{rev}/{file}")
    return root


def gitlink(root, repo, rev, path, target, link, online):
    cfg = configparser.ConfigParser()
    cfg.read(root / ".gitmodules")
    module = cfg[f'submodule "{path}"']
    require(module["path"] == path and module["url"] == "https://github.com/" + target.get("submodule", target["repo"])
            and (root / path).is_dir() and not any((root / path).iterdir()),
            f"Unexpected submodule at {repo}@{rev}/{path}")
    require(link == {"type": "commit", "mode": "160000", "path": path, "sha": target["rev"]},
            f"Inconsistent pinned gitlink at {repo}@{rev}/{path}")
    # Source tarballs only retain the placeholder. Refresh the tree evidence on request.
    if online:
        url = f"https://api.github.com/repos/{repo}/git/trees/{rev}?recursive=1"
        tree = json.loads(subprocess.check_output(["curl", "-fsSL", "--retry", "2", "--max-time", "90", url]))
        require(not tree["truncated"] and link in tree["tree"], f"Unexpected gitlink in {url}")


def sources(stage, online):
    zkm, metis, std = PIN["zkm"], PIN["metis"], PIN["forge_std"]
    require(set(PIN["verifiers"]) == {name.lower() for name in BACKENDS}, "Wrong verifier set")
    for constants in PIN["verifiers"].values():
        for field in ("verifier_hash", "vk_root"):
            require(re.fullmatch(r"0x[0-9a-f]{64}", constants[field]), f"Malformed {field}")
    zroot = unpack(stage, **zkm)
    stdroot = unpack(stage, **std)
    gitlink(zroot, zkm["repo"], zkm["rev"], "contracts/lib/forge-std", std,
            PIN["forge_std_gitlink"], online)
    roots = {}
    require(len(metis["revisions"]) == 2, "Expected both Metis versions")
    for rev, spec in metis["revisions"].items():
        roots[rev] = unpack(stage, metis["repo"], rev, spec["archive_sha256"], metis["files"])
        gitlink(roots[rev], metis["repo"], rev, "contracts/lib/zkm-contracts", zkm,
                spec["gitlink"], online)
    print("ZKM source digests and gitlink pins OK for both Metis revisions" +
          (" (GitHub trees checked)" if online else ""))
    return zroot, roots[metis["active"]], stdroot


def configure(project, target, std):
    spec = PIN["solc"][target]
    binary = SOURCES / spec["name"]
    download(f"https://raw.githubusercontent.com/ethereum/solc-bin/gh-pages/linux-amd64/{binary.name}",
             binary, spec["sha256"])
    binary.chmod(0o755)
    shutil.copytree(std / "src", project / "lib/forge-std/src")
    evm = "shanghai" if target == "zkm" else "prague"
    maps = ["forge-std/=lib/forge-std/src/"]
    reads = ["./test"]
    if target == "metis":
        maps.append("@zkm-contracts/=lib/zkm-contracts/src/")
        reads.append("../../prover/tests/data")
    permissions = ", ".join('{access="read", path="' + p + '"}' for p in reads)
    (project / "foundry.toml").write_text(f"""[profile.default]
solc = {json.dumps(str(binary))}
optimizer = true
optimizer_runs = 200
evm_version = "{evm}"
ffi = false
offline = true
auto_detect_remappings = false
remappings = {json.dumps(maps)}
fs_permissions = [{permissions}]
""")


def run(project, expected):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("FOUNDRY_", "DAPP_"))}
    proc = subprocess.run(["forge", "test", "--offline", "--json"], cwd=project, env=env,
                          stdout=subprocess.PIPE, text=True)
    try:
        report = json.loads(proc.stdout)
    except json.JSONDecodeError:
        raise SystemExit(proc.stdout[:3000] or f"forge exited {proc.returncode}") from None
    require(set(report) == set(expected), f"Unexpected suites: {list(report)}")
    for suite, tests in expected.items():
        results = report[suite]["test_results"]
        require(set(results) == tests, f"Test list changed in {suite}: {set(results) ^ tests}")
        for name, result in results.items():
            require(result["status"] == "Success",
                    f"{suite} {name} {result['status']}: {result.get('reason')}")
        print(f"{suite}  {len(tests)}/{len(tests)} passed")
    require(proc.returncode == 0, f"forge exited {proc.returncode}")


def copy(source, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, dest)


def native(stage, zroot, mroot, std):
    version = subprocess.check_output(["forge", "--version"], text=True).splitlines()
    require("Commit SHA: " + PIN["forge_commit"] in version, "Use the pinned Forge commit")
    # Distinct solc versions. Deploy the exact creation bytecode from the first build in the second.
    zkm = stage / "zkm" / "contracts"
    adapter = stage / "metis/contracts/metis-verifier"
    for file in PIN["zkm"]["files"]:
        copy(zroot / file, zkm.parent / file)
    for file in PIN["metis"]["files"]:
        if not file.endswith(".toml"):
            copy(mroot / file, stage / "metis" / file)
    configure(zkm, "zkm", std)
    v = PIN["version"]
    run(zkm, {f"test/{v}/ZKMVerifier{name}.t.sol:ZKMVerifier{name}Test": wrapper_tests(name)
              for name in BACKENDS})
    configure(adapter, "metis", std)
    copy(zkm / "src/IZKMVerifier.sol", adapter / "lib/zkm-contracts/src/IZKMVerifier.sol")
    for name in BACKENDS:
        artifact = zkm / f"out/ZKMVerifier{name}.sol/ZKMVerifier.json"
        creation = json.loads(artifact.read_text())["bytecode"]["object"]
        require(re.fullmatch(r"0x(?:[0-9a-fA-F]{2})+", creation), f"Invalid creation code for {name}")
        (adapter / f"test/{name.lower()}.hex").write_text(creation)
        fixture = f"{name.lower()}-fixture.json"
        copy(zkm / f"test/{v}/fixtures/{fixture}", adapter / "test" / fixture)
    copy(LOCK, adapter / "test/native.lock.json")
    copy(HERE / "Interop.t.sol", adapter / "test/Interop.t.sol")
    interop = {f"test{name}{case}()" for name in BACKENDS for case in ("RealCalls", "ConditionalSuccess")}
    run(adapter, {"test/MetisZirenVerifier.t.sol:MetisZirenVerifierTest": METIS_TESTS,
                  "test/Interop.t.sol:InteropTest": interop})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="skip solc and Forge")
    parser.add_argument("--verify-gitlinks", action="store_true", help="also query GitHub Git trees")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK, prefix="zkm-contracts-") as tmp:
        paths = sources(Path(tmp), args.verify_gitlinks)
        if not args.sources_only:
            native(Path(tmp), *paths)


if __name__ == "__main__":
    main()
