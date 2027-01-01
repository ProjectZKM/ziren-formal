"""Extract the finite prepared-route table and replay indexed TLC traces."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from Composition.Metis.Settlement import verify
from Projects.Metis.ERC20 import stage
from Projects.Metis.ERC20.stage import check

NAMES = ("Pending", "Delivered", "Cancelled", "Refunded")
ACTIONS = ("Strict", "NonStrict", "Cancel", "Refund")


def evaluate(actions):
    raw = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", HERE / "Emit.lean"],
                                  cwd=ROOT, text=True, input=json.dumps(actions))
    return json.loads(raw)


def rules(run):
    states = [{"name": name, "values": v} for name, v in zip(NAMES, run["states"], strict=True)]
    check(len({tuple(sorted(v.items())) for v in run["states"]}) == len(states), "Ambiguous projection")
    return dict(id="Metis", initial=0, states=states, rows=run["rows"], mutate=[2, 3],
                actions=[dict(name=a, args={}) for a in ACTIONS])


def native(actions):
    # The calldata contains only the chosen sequence, never the predicted outcomes.
    order = bytes(actions).hex()
    program = (HERE.parent / "Settlement/Settlement.t.sol").read_text() + f"""
contract TraceTest is Settlement {{
    function testDeposit() external {{ play(true, hex"{order}"); }}
    function testWithdrawal() external {{ play(false, hex"{order}"); }}
}}
"""
    (ROOT / ".work").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".work") as tmp:
        repo, solc = stage.sources(Path(tmp))
        (repo / "test/TraceTest.t.sol").write_text(program)
        env = {k: v for k, v in os.environ.items() if not k.startswith(("FOUNDRY_", "DAPP_"))}
        env["RAYON_NUM_THREADS"] = "2"
        out = subprocess.check_output([stage.forge(Path(tmp)), "test", "--offline", "--use", solc,
                                       "--match-contract", "^TraceTest$", "--json", "-vv"], cwd=repo, env=env)
    suite, = json.loads(out).values()
    tests = suite["test_results"]
    check(set(tests) == {"testDeposit()", "testWithdrawal()"}, "Incomplete fixture run")
    decoded = {}
    for side in ("deposit", "withdrawal"):
        result = tests[f"test{side.title()}()"]
        check(result["status"] == "Success", f"Fixture failed for {side}")
        decoded[side] = [verify.decode(x) for x in result["decoded_logs"]]
        check(len(decoded[side]) == 1 + len(actions), "Missing native observations")
    return decoded


def first_lean(trace, run, table):
    current = table["initial"]
    for i, (step, (ok, target, values)) in enumerate(zip(trace, run["frames"], strict=True)):
        if (step["from"] != current or step["to"] != target or step["ok"] != ok or
                values != table["states"][target]["values"]):
            return i
        current = target
    return None


def first_native(trace, observations, table):
    # Project each reported target to debit, result, escrow, supply and account balances.
    # Compare all actual EVM fields, including the successful post-send reading.
    amount = table["states"][table["initial"]]["values"]["amount"]
    frames = [dict(table["states"][s["to"]]["values"], ok=s["ok"]) for s in trace]
    mismatches = []
    for side, readings in observations.items():
        want = verify.expected(dict(direction=side, frames=frames, retries=[]), amount)
        check(readings[0] == want["send"], f"Opening mismatch for {side}")
        current = table["initial"]
        for i, (s, expected, measured) in enumerate(zip(trace, want["frames"], readings[1:], strict=True)):
            if (s["from"] != current or measured != expected or
                    min(measured["locked"], measured["balance"]) - measured["supply"] != frames[i]["outstanding"]):
                mismatches.append(i)
                break
            current = s["to"]
    return min(mismatches, default=None)


def replay(table, trace, foundry):
    check(trace["id"] == "Metis" and trace["kind"] in ("control", "injected") and
          type(trace["initial"]) is int and trace["initial"] == 0, "Malformed trace")
    steps = trace["steps"]
    check(type(steps) is list and all(
        type(s["ok"]) is bool and type(s["action"]) is int and 0 <= s["action"] < len(ACTIONS) and
        all(type(s[k]) is int and 0 <= s[k] < len(NAMES) for k in ("from", "to")) for s in steps),
        "Unknown step or index")
    actions = [s["action"] for s in steps]
    run = evaluate(actions)
    check(json.dumps(rules(run), sort_keys=True) == json.dumps(table, sort_keys=True),
          "Rules differ from the current executor")
    result = {"lean": first_lean(steps, run, table)}
    if foundry:
        result["foundry"] = first_native(steps, native(actions), table)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("export").add_argument("output", type=Path)
    replay_args = sub.add_parser("replay")
    replay_args.add_argument("rules", type=Path)
    replay_args.add_argument("trace", type=Path)
    replay_args.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.command == "export":
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(rules(evaluate([])), indent=2) + "\n")
    else:
        print(json.dumps(replay(json.loads(args.rules.read_text()), json.loads(args.trace.read_text()), args.native)))
