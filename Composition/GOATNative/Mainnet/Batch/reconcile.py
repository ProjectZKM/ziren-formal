"""Check native withdrawal balances, outpoints and transaction-level fee allocations."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from collect import BRIDGE, START, END, HERE, require, string, words

PIN = "1c085530c0f8798d36ce477442715632062727b392ce9499bbbd6a9d4b40c9ed"
SAT = 10**10


def delta(pair):
    before, after = pair
    require(all(type(x) is int and x >= 0 for x in pair), "invalid balance")
    return after - before


def request(r):
    require(r["call"][:10] == "0xa81de869", "withdraw selector")
    abi = words("0x" + r["call"][10:])
    data = words(r["data"])
    # Record 4932 has a noncanonical encoding. Bind its observed text and
    # event price separately, without assuming a canonical ABI round trip.
    if r["id"] == 4932:
        require(len(abi) == 5 and abi[:2] == [32, 42] and abi[-1] == 10, "4932 layout")
        recipient = string(abi[:-1], 0, 1)
    else:
        recipient = string(abi, 0, 2)
    require(recipient == string(data, 3, 4) and data[2] == abi[1], "request terms")
    gross = r["value"]
    minimum, rate, cap = r["params"]
    require(gross >= minimum > 0 and r["gas"] >= 0 and -delta(r["debit"]) ==
            gross + r["gas"], "payer debit")
    require(delta(r["bridge"]) == gross, "custody deposit")
    fee = gross * rate // 10000
    net = (gross - (min(fee, cap) if cap else fee)) // SAT * SAT
    require(net > 0 and [net, gross - net] == data[:2], "tax and rounding")
    return recipient, net, gross - net


def reconcile(data):
    require(data["chain"] == 2345 and data["interval"] == [START, END], "window")
    requests, payments, txs, blocks = {}, {}, set(), {}
    for event in data["events"]:
        n, h = event["id"], event["height"]
        require(type(event["paid"]) is bool and START <= h <= END, "height or role")
        group = payments if event["paid"] else requests
        require(n not in group and event["tx"] not in txs, "duplicate event or transaction")
        txs.add(event["tx"])
        group[n] = event
        require(blocks.setdefault(h, event["block"]) == event["block"], "block mismatch")
    require(set(requests) == set(range(4909, 5031)) and set(payments) ==
            set(requests) - {4990, 4991}, "changed coverage")
    require(len({r["height"] for r in requests.values()}) == len(requests), "shared request block")
    bitcoin = {}
    for b in data["bitcoin"]:
        require(b["txid"] not in bitcoin and b["height"] > 0, "Bitcoin identity")
        require(all(type(v) is int and v >= 0 for v in b["inputs"] + [x[0] for x in b["outputs"]]
                    + [b["fee"]]), "Bitcoin values")
        require(sum(b["inputs"]) == sum(o[0] for o in b["outputs"]) + b["fee"], "Bitcoin accounting")
        bitcoin[b["txid"]] = b
    receipts = []
    outpoints, releases, allocated = set(), Counter(), Counter()
    totals = Counter()
    for n, w in sorted(requests.items()):
        recipient, net, tax = request(w)
        if n not in payments:
            totals["unpairedWei"] += w["value"]
            continue
        p = payments[n]
        require(p["height"] > w["height"] and p["value"] == 0 and
                p["call"][:10] == "0xb670ab5e", "payment timing or selector")
        wid, txid, index, paid = words("0x" + p["call"][10:])
        require(wid == n and words(p["data"]) == [txid, index, paid], "settlement event")
        key = txid.to_bytes(32, "little").hex()
        require(key in bitcoin and (key, index) not in outpoints, "unbound or repeated outpoint")
        outpoints.add((key, index))
        outputs = bitcoin[key]["outputs"]
        require(index < len(outputs), "missing output")
        sats, address = outputs[index]
        require(sats > 0 and sats * SAT == paid <= net and address == recipient, "BTC delivery")
        share = net // SAT - sats
        allocated[key] += share
        require(words(p["taxEvent"]) == [int(BRIDGE, 16), tax] and
                delta(p["treasury"]) == tax, "treasury credit")
        gross = w["value"]
        require(-delta(p["release"]) == gross, "custody release")
        releases[p["height"]] += gross
        _, rate, cap = w["params"]
        receipts.append([gross, rate, cap, net, tax, share, paid, sats,
                         delta(w["bridge"]), -delta(p["release"]), delta(p["treasury"])])
        totals.update(grossWei=gross, receivedSats=sats, taxWei=tax, gasWei=w["gas"])
    require(set(allocated) == set(bitcoin) and
            all(allocated[k] == b["fee"] for k, b in bitcoin.items()), "batch miner fee")
    require(all(-delta(p["bridge"]) == releases[p["height"]] for p in payments.values()),
            "custody per block")
    totals.update(minerSats=sum(allocated.values()), matched=len(receipts), batches=len(bitcoin))
    require(totals["grossWei"] == totals["taxWei"] +
            SAT * (totals["receivedSats"] + totals["minerSats"]), "aggregate conservation")
    return receipts, dict(totals)


def audit(receipts):
    rows = ",\n".join("⟨" + ", ".join(map(str, r)) + "⟩" for r in receipts)
    code = f"""import Composition.GOATNative.Receipt
open Goat.Native
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def sample : List Receipt := [{rows}]
theorem checked : sample.all matchesReceipt = true := by decide +kernel
theorem aggregate :
    (sample.map Receipt.custodyIn).sum = (sample.map Receipt.custodyOut).sum ∧
    (sample.map Receipt.gross).sum =
      (sample.map fun r => (r.outputSats + r.feeSats) * sat + r.treasury).sum :=
  Goat.Native.total sample (List.all_eq_true.mp checked)
#print axioms checked
#print axioms aggregate
"""
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Withdrawals.lean"
        path.write_text(code)
        report = subprocess.check_output(["lean", "-DwarningAsError=true", path], text=True)
    print(report, end="")
    require(report.splitlines() == ["'checked' does not depend on any axioms",
            "'aggregate' depends on axioms: [propext, Quot.sound]"], "axiom audit")


if __name__ == "__main__":
    raw = (HERE / "batch.json").read_bytes()
    require(sha256(raw).hexdigest() == PIN, "review snapshot")
    rows, summary = reconcile(json.loads(raw))
    audit(rows)
    print(json.dumps(summary, sort_keys=True))
