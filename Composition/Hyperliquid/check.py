"""Offline audit of a fixed public BTC account projection with independent observations."""
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
RATES = HERE.parents[1]/"Projects/Hyperliquid/Funding/fixtures/fundingHistory.json"
PIN = "0f113a1fed4b1008c86dc005740b1f6ab3ef3fa8df2a8fc20f8e1103887bd2d7"
HOUR = 3_600_000


def require(test, message):
    if not test:
        raise ValueError(message)


def units(x, places=6):
    require(isinstance(x, str) and re.fullmatch(r"-?\d+(\.\d+)?", x), "non-decimal quantity")
    n = Decimal(x).scaleb(places)
    require(n == int(n), "precision loss")
    return int(n)


def vector(d, rates):
    records = []
    totals = dict.fromkeys(d["orders"], 0)
    seen = set()
    for f in d["fills"]:
        order = d["orders"][f["hash"]]
        require(f["feeToken"] == "USDC" and f["tid"] not in seen and order["time"] == f["time"]
                and f["side"] == ("B" if order["buy"] else "A"), "fill identity")
        seen.add(f["tid"])
        size = units(f["sz"], 5)
        totals[f["hash"]] += size
        lots = size if order["buy"] else -size
        i = f'.fill {int(f["tid"])} ({lots}) {units(f["px"])}'
        o = f'.fill ({units(f["startPosition"], 5)}) ({units(f["closedPnl"], 11)})'
        records.append((order["block"], i, o))
    require(all(n == units(d["orders"][k]["size"], 5) for k, n in totals.items()), "incomplete orders")
    require(len(seen) == 6 and len(totals) == 5 and len(d["hours"]) == 6, "incomplete window")
    rate = {row["time"]: units(row["fundingRate"], 18) for row in rates if row["coin"] == "BTC"}
    for j, h in enumerate(d["hours"]):
        t = h["time"]
        require(t // HOUR == 1798765200000 // HOUR + j and t in rate, "missing hourly rate")
        qs = h["updates"]
        require(qs and all(0 < t-x["time"] <= 1000 and x["block"] < h["block"] for x in qs),
                "missing prior validator evidence")
        obs = h["observed"]
        i = f'.hourly {int(t)} ({rate[t]}) {[units(q["price"]) for q in qs]}'
        o = f'.hourly ({units(obs["szi"], 5)}) ({units(obs["fundingRate"], 18)}) ({units(obs["usdc"])})'
        records.append((h["block"], i, o))
    records.sort(key=lambda row: row[0])
    xs = ",\n  ".join(i for _, i, _ in records)
    ys = ",\n  ".join(o for _, _, o in records)
    comparisons = []
    for j, s in enumerate(d["snapshots"]):
        require(s["mode"] == "isolated" and s["time"] > d["fills"][-1]["time"], "snapshot")
        p = s["observed"]
        comparisons.append(f"""
def actual{j} : Snapshot :=
  ⟨{units(p["szi"],5)}, {units(p["entryPx"])}, {units(p["rawUsd"])}, {units(p["positionValue"])},
    {units(p["unrealizedPnl"])}, {units(p["marginUsed"])}, {units(p["liquidationPx"],9)}⟩
def projected{j} := predict reports.final {int(s["leverage"])} {units(d["fills"][-1]["fee"])} {units(s["mark"])}
#eval differences projected{j} actual{j}
#guard projected{j}.map (fun x => atRisk x {units(s["mark"])}) == some false
""")
    require(len(comparisons) == 5, "missing paired snapshots")
    return f"""
import Claims.HyperliquidReplay
open Hyperliquid.Replay Lib.Conformance
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def inputs : List Input := [{xs}]
def observed : List Output := [{ys}]
def reports := Lib.Simulation.replay model view {{}} inputs
def differences (prediction : Option Snapshot) (y : Snapshot) : String :=
  match prediction with
  | none => "unsupported"
  | some x =>
    if x.lots != y.lots || x.entryE6 != y.entryE6 || x.rawE6 != y.rawE6 || x.triggerE9 != y.triggerE9 then
      "position mismatch"
    else
      "delta " ++ toString (x.valueE6 - y.valueE6) ++ " " ++ toString (x.pnlE6 - y.pnlE6) ++
        " " ++ toString (x.usedE6 - y.usedE6)
{"".join(comparisons)}
#guard check inputs (inputs.zip observed) == .matched
#guard check inputs (inputs.zip observed.dropLast) == .missing 11
#guard check inputs (inputs.zip (observed.set 4 (.hourly (-45) 12500000000000 278))) == .differs 4
#guard check inputs (inputs.zip (observed.set 10 (.fill (-45) 0))) == .differs 10
#guard check inputs.reverse (inputs.zip observed) == .missing 0
#guard check [.hourly 1 1 []] [(.hourly 1 1 [], .unsupported)] == .missing 0
#guard check [.fill 1 2 10, .fill 2 (-1) 11] [(.fill 1 2 10, .fill 0 0), (.fill 2 (-1) 11, .unsupported)] == .missing 1
#guard projected2 != some {{actual2 with usedE6 := actual2.usedE6 + 1}}
#print axioms Formal.hyperliquid_replay
#print axioms Hyperliquid.Replay.supported
#print axioms Hyperliquid.Replay.lot_change
"""


def main():
    blob = (HERE/"mainnet.json").read_bytes()
    require(sha256(blob).hexdigest() == PIN, "changed mainnet projection")
    src = vector(json.loads(blob), json.loads(RATES.read_bytes()))
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"Replay.lean"
        path.write_text(src)
        r = subprocess.run(["lean", "-DwarningAsError=true", str(path)], text=True, stdout=subprocess.PIPE)
        print(r.stdout, end="")
        r.check_returncode()
    deltas = re.findall(r'^"delta (-?\d+) (-?\d+) (-?\d+)"$', r.stdout, re.M)
    require([[int(n) for n in row] for row in deltas] ==
            [[1749, -1749, -1749], [3180, -3180, -3180], [0, 0, 0], [265, -265, -265], [0, 0, 0]],
            "account projection changed")
    audit = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                       r.stdout, re.M)
    require(len(audit) == 3 and {k for k, _ in audit} == {"Formal.hyperliquid_replay",
            "Hyperliquid.Replay.supported", "Hyperliquid.Replay.lot_change"}, "audit inventory")
    for name, ax in audit:
        require(set(ax.split(", ")) <= {"", "propext", "Classical.choice", "Quot.sound"}, name)
    print("Matched 6 fills, 6 conditional credits and 5 size, entry, raw USD and trigger projections.")
    print("Concurrent marks: 2 exact snapshots, 3 observed price-sensitive differences, alignment unknown.")
    print("Unknown: exact oracle, deployment version, opening collateral history and liquidation execution.")


if __name__ == "__main__":
    main()
