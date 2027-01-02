"""Export audited settlement schedules and optionally replay the deployed fixture contracts."""
import argparse
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from Projects.Metis.ERC20 import stage
from Projects.Metis.ERC20.stage import check

ACTIONS = ("strict", "non_strict", "cancel", "refund")
SIDES = ("deposit", "withdrawal")
CASES = set(itertools.product(SIDES, itertools.permutations((*ACTIONS, "refund"))))
SOURCES = {p[0]: p[1] for p in (stage.MAIN, stage.LOCKED)}
FIELDS = ("ok", "debit", "result", "locked", "balance", "supply", "returned_l1", "recipient_l2", "returned_l2")


def audit():
    source = (HERE / "Proofs.lean").read_text()
    names = {"Metis.ERC20.Settlement." + n for n in re.findall(r"^theorem (\w+) ", source, re.M)}
    check(len(names) == 13, "Review the settlement theorem list")
    program = "import Composition.Metis.Settlement.Proofs\n" + "".join(
        f"#print axioms {n}\n" for n in sorted(names))
    out = subprocess.check_output(["lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT, text=True, input=program)
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", out, re.M)
    check(len(rows) == len(names) and set(dict(rows)) == names, "Incomplete settlement audit")
    for name, axioms in rows:
        # Lean v4.37.0 defines `WellFounded.fix` with `Classical.choice`, so every statement
        # that mentions the model's `Nat` bit operations reports it.
        allowed = {"propext", "Quot.sound", "Classical.choice"}
        check(set(filter(None, axioms.split(", "))) <= allowed, f"Unexpected axioms for {name}")
    return {name: list(filter(None, values.split(", "))) for name, values in rows}


def validate(traces, amount):
    check(type(amount) is int and amount == 30, "Unexpected principal")
    keys = {(r["direction"], tuple(r["actions"])) for r in traces}
    check(keys == CASES and len(keys) == len(traces), "Missing or repeated schedule")
    unchanged = 0
    for row in traces:
        before = (0, 0, False)
        check(len(row["frames"]) == 5 and len(row["retries"]) == 2, "Incorrect prefix count")
        attempts = row["actions"] + ["refund", "refund"]
        for action, frame in zip(attempts, row["frames"] + row["retries"], strict=True):
            check(action == frame["action"], "Action mismatch")
            check(all(type(frame[k]) is bool for k in ("ok", "changed", "cancelled", "refund_verified")),
                  "Non-Boolean observation")
            check(all(type(frame[k]) is int and frame[k] in (0, amount)
                      for k in ("principal", "delivered", "refunded", "outstanding")), "Invalid token amount")
            delivered, refunded, cancelled = current = frame["delivered"], frame["refunded"], frame["cancelled"]
            check(frame["principal"] == amount == delivered + refunded + frame["outstanding"],
                  "Principal mismatch")
            check(not (delivered and cancelled) and (not refunded or cancelled), "Incompatible effects")
            check(frame["refund_verified"] == (action == "refund" and before[2]), "Wrong opening availability")
            check(frame["changed"] == (current != before), "Change flag mismatch")
            check(all(a <= b for a, b in zip(before, current)), "Effect was undone")
            if frame["changed"]:
                check(frame["ok"], "Failed call changed state")
            elif frame["ok"]:
                check(action == "non_strict", "Unexpected successful skip")
                unchanged += 1
            before = current
        check(not row["retries"][-1]["ok"], "Second retry paid again")

    def endpoints(key):
        rows = [r[key][-1] for r in traces]
        return dict(post_states=sum(len(r[key]) for r in traces),
                    delivered=sum(r["delivered"] == amount for r in rows),
                    refunded=sum(r["refunded"] == amount for r in rows),
                    pending=sum(r["cancelled"] and r["outstanding"] == amount for r in rows))

    summary = dict(schedules=len(traces), unchanged_successes=unchanged, **endpoints("frames"))
    after = endpoints("retries")
    check(summary == dict(schedules=120, post_states=600, unchanged_successes=80, delivered=80, refunded=36, pending=4)
          and after == dict(post_states=240, delivered=80, refunded=40, pending=0), "Unexpected settlement counts")
    return summary, after


def decode(raw):
    check(re.fullmatch(r"0x[0-9a-fA-F]{" + str(64 * len(FIELDS)) + "}", raw), "Bad native observation")
    words = [int(raw[i:i+64], 16) for i in range(2, len(raw), 64)]
    return dict(zip(FIELDS, words, strict=True))


def expected(trace, amount):
    """Compute the contract readings independently from the projected principal effects."""
    deposit = trace["direction"] == "deposit"

    def project(frame):
        delivered, refunded = frame["delivered"], frame["refunded"]
        released, minted = (refunded, delivered) if deposit else (delivered, refunded)
        return dict(ok=int(frame["ok"]), debit=2 if refunded else 1,
                    result=2 if frame["cancelled"] else int(bool(delivered)),
                    locked=amount - released, balance=amount - released, supply=minted, returned_l1=released,
                    recipient_l2=minted if deposit else 0, returned_l2=0 if deposit else minted)

    initial = dict(ok=True, delivered=0, refunded=0, cancelled=False)
    return dict(send=project(initial), frames=list(map(project, trace["frames"])),
                retries=list(map(project, trace["retries"])))


def compare(trace, observations, amount):
    """Compare the post-send reading at index zero and every later attempted transaction."""
    want = expected(trace, amount)
    predicted = [want["send"]] + want["frames"] + want["retries"]
    outstanding = [amount] + [f["outstanding"] for f in trace["frames"] + trace["retries"]]
    for i, (target, actual, pending) in enumerate(zip(predicted, observations, outstanding, strict=True)):
        check(target == actual, f"Mismatch in {trace['direction']} {trace['actions']} step {i}: {actual}")
        check(min(actual["balance"], actual["locked"]) == actual["supply"] + pending, "Reserve mismatch")


def replay_native(traces, amount):
    tests = {}
    lines = [(HERE / "Settlement.t.sol").read_text(), "contract Orders is Settlement {"]
    for i, trace in enumerate(traces):
        # Only direction and actions cross into Solidity. Results are read from the deployed contracts.
        order = bytes(ACTIONS.index(a) for a in trace["actions"] + ["refund", "refund"]).hex()
        direction = "true" if trace["direction"] == "deposit" else "false"
        name = f"testSchedule{i}()"
        tests[name] = trace
        lines.append(f'function {name} external {{ play({direction}, hex"{order}"); }}')
    lines.append("}")
    (ROOT / ".work").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".work") as tmp:
        repo, solc = stage.sources(Path(tmp))
        (repo / "test/Orders.t.sol").write_text("\n".join(lines))
        env = {k: v for k, v in os.environ.items() if not k.startswith(("FOUNDRY_", "DAPP_"))}
        env["RAYON_NUM_THREADS"] = "2"
        out = subprocess.check_output([stage.forge(Path(tmp)), "test", "--offline", "--use", solc,
                                       "--match-contract", "^Orders$", "--json", "-vv"], cwd=repo, env=env)
    suite, = json.loads(out).values()
    results = suite["test_results"]
    check(results.keys() == tests.keys(), "Missing or extra Foundry tests")
    for name, trace in tests.items():
        check(results[name]["status"] == "Success", f"Failed Foundry test {name}")
        rows = [decode(raw) for raw in results[name]["decoded_logs"]]
        compare(trace, rows, amount)
        trace["native"] = {"send": rows[0], "frames": rows[1:6], "retries": rows[6:]}


def collect(revision=None, *, native=False):
    if revision is None:
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    check(re.fullmatch("[a-f0-9]{40}", revision), "Expected full verification revision")
    axioms = audit()
    data = json.loads(subprocess.check_output(["lean", "-DwarningAsError=true", "--run", HERE / "Emit.lean"],
                                              cwd=ROOT, text=True))
    summary, after = validate(data["traces"], data["amount"])
    for trace in data["traces"]:
        trace["expected"] = expected(trace, data["amount"])
    evidence = dict(model=dict(status="passed", axioms=axioms),
                    contracts=dict(status="unverified"), balances=dict(status="unverified"))
    if native:
        replay_native(data["traces"], data["amount"])
        evidence["contracts"] = dict(status="passed", scope="Foundry fixture", tests=len(data["traces"]),
                                     forge="1.11.0", solc="0.8.39", evm="amsterdam")
        evidence["balances"] = dict(status="passed", scope="Fixture balances only",
                                    initial_states=len(data["traces"]),
                                    post_states=summary["post_states"] + after["post_states"])
    return dict(schema_version=1, verification_revision=revision, sources=SOURCES,
                summary=summary, after_retries=after, evidence=evidence, **data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default=os.environ.get("VERIFICATION_REVISION"),
                        help="Full verification revision for a source archive")
    parser.add_argument("--native", action="store_true", help="Also measure the on-chain fixture in Foundry")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = collect(args.revision, native=args.native)
    path = args.output or ROOT / ".work" / ("metis-settlement-native.json" if args.native else "metis-settlement.json")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n")
    print("PASS Metis settlement", report["summary"], "after retries", report["after_retries"])
    print("Evidence", {k: v["status"] for k, v in report["evidence"].items()}, path)
