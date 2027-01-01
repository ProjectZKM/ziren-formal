"""Read independent ERC20 logs and account balances from the pinned upstream fixture."""
import copy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from Projects.Metis.ERC20 import stage

CASES = ["testRoundTrip()", "testDepositRefund()", "testWithdrawalRefund()"]


def words(raw):
    stage.check(re.fullmatch(r"0x(?:[a-fA-F0-9]{64})+", raw), "Malformed ABI row")
    return [int(raw[i:i+64], 16) for i in range(2, len(raw), 64)]


def collect():
    (ROOT / ".work").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".work") as tmp:
        repo, solc = stage.sources(Path(tmp))
        shutil.copyfile(HERE / "Principal.t.sol", repo / "test/Principal.t.sol")
        env = {k: v for k, v in os.environ.items() if not k.startswith(("FOUNDRY_", "DAPP_"))}
        env["RAYON_NUM_THREADS"] = "2"
        raw = subprocess.check_output([stage.forge(Path(tmp)), "test", "--offline", "--use", solc,
                                       "--match-contract", "^PrincipalTest$", "--json", "-vv"],
                                      cwd=repo, text=True, env=env)
    suite, = json.loads(raw).values()
    tests = suite["test_results"]
    stage.check(set(tests) == set(CASES), "Incomplete principal suite")
    rows = []
    for case in CASES:
        stage.check(tests[case]["status"] == "Success", f"Failed fixture {case}")
        rows.append([words(x) for x in tests[case]["decoded_logs"]])
    return rows


def replay(data):
    cmd = ["lean", "-DwarningAsError=true", "--run", HERE / "Fixture.lean"]
    subprocess.run(cmd, input=json.dumps(data), text=True, cwd=ROOT, check=True)

    # Mutate the first real trace. The command plan is independent of these ABI rows.
    cases = [("amount", 2, 6), ("identity", 2, 0), ("token", 4, 3), ("beneficiary", 4, 5),
             ("fee", 2, 2), ("vault", 3, 3), ("escrow", 3, 1), ("supply", 5, 2),
             ("recipient balance", 5, 7), ("missing receipt", None, None)]
    for label, row, column in cases:
        mutant = copy.deepcopy(data)
        if row is None:
            del mutant[0][-2:]
        else:
            mutant[0][row][column] ^= 1
        run = subprocess.run(cmd, input=json.dumps(mutant), text=True, cwd=ROOT, capture_output=True)
        stage.check(run.returncode != 0 and "Principal observation mismatch at case 0" in run.stderr,
                    f"Expected rejection for {label}")
    print(f"PASS {len(cases)} mutations of independent Foundry readings")


if __name__ == "__main__":
    replay(collect())
