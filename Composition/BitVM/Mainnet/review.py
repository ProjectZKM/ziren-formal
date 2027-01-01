"""Replay one bounded GOAT event query and its separate native-bridge controls."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from Composition.BitVM.NativeBridge import check as native

PIN = "57af28f5db01f9fc24ae823e35f6fe3359fdba23ab7773a4dba92eecee417c3c"
TEMPLATES = "a4e30281a3e0ecadda1b9088b3e8644eb45e8fea85d6f17039ddc19645c2d75d"
END_HASH = "0xa0a088e9f960cdaf1722eeff76aa7e1c749bb033375d345cc86d483ef2e46f88"
FOUNDATION_TOPIC = "0x0553260a2e46b0577270d8992db02d30856ca880144c72d6e9503760946aef13"
SAT = 10**10


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pinned(path, digest):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, f"{path.name} digest")
    return json.loads(data)


def check_record(name, record, control, baseline):
    tx = record["transaction"]
    fields = ("hash", "blockNumber", "blockHash", "from", "to", "input", "value")
    require(tx == {k: baseline[k] for k in fields}, f"{name} transaction")
    require(record["transactions"] == [tx["hash"]] and record["status"] == "0x1", f"{name} status")
    require(int(record["gasUsed"], 16)*int(record["price"], 16) == baseline["gas"], f"{name} gas")
    expected_count = 1 if name == "withdraw" else 2
    require(len(record["logs"]) == expected_count and record["logs"][-1] == control,
            f"{name} query and receipt")
    for index, log in enumerate(record["logs"]):
        require(log["removed"] is False and log["transactionHash"] == tx["hash"]
                and log["transactionIndex"] == "0x0" and log["logIndex"] == hex(index)
                and log["blockHash"] == tx["blockHash"] and log["blockNumber"] == tx["blockNumber"],
                f"{name} log identity")
    require({k: control[k] for k in ("address", "topics", "data")} == baseline["event"],
            f"{name} event")


def reconcile(snapshot, baseline):
    """Compare independently fetched Bitcoin records with the pinned L2 inputs and balances."""
    native.projection(baseline)
    require(len(snapshot["controls"]) == 2, "missing control event")
    for step, control in zip(("withdraw", "paid"), snapshot["controls"], strict=True):
        check_record(step, snapshot["native"][step], control, baseline[step])
    btc = snapshot["bitcoin"]
    require(btc["input"] == btc["prev"] and btc["input"][2] == baseline["btc"]["inputs"][0],
            "Bitcoin prevout")
    for key in ("outputs", "fee", "txid", "status"):
        require(btc[key] == baseline["btc"][key], f"Bitcoin {key}")
    fee = btc["prev"][2] - sum(out["value"] for out in btc["outputs"])
    require(fee == btc["fee"] >= 0, "Bitcoin miner fee")
    w, p = baseline["withdraw"], baseline["paid"]
    txid, index, paid = native.words(p["event"]["data"])
    require(txid.to_bytes(32, "little").hex() == btc["txid"], "settled txid")
    delivered = btc["outputs"][index]["value"]
    require(paid == delivered*SAT, "delivered value")

    # Principal and gas are separate debits. Use the settings before the request.
    gross = int(w["value"], 16)
    minimum, rate, cap = native.words(w["calls"]["withdrawParam()"])
    tax = gross*rate // 10000
    net = (gross - (min(tax, cap) if cap else tax)) // SAT * SAT
    treasury = native.change(p, native.FOUNDATION)
    require(gross >= minimum and gross % SAT == treasury % SAT == 0, "satoshi conversion")
    require(native.words(w["event"]["data"])[:2] == [net, treasury], "withdrawal amounts")
    credit = snapshot["native"]["paid"]["logs"][0]
    require(credit["address"] == native.FOUNDATION and credit["topics"] == [FOUNDATION_TOPIC]
            and native.words(credit["data"]) == [int(native.BRIDGE, 16), treasury], "foundation credit")
    require(gross == native.change(w, native.BRIDGE) == -native.change(p, native.BRIDGE)
            == net + treasury and net == (delivered + fee)*SAT, "native principal accounting")
    return dict(status="Matched", gross_sats=gross//SAT, delivered_sats=delivered,
                miner_sats=fee, treasury_sats=treasury//SAT, gas_wei=w["gas"])


def review(snapshot):
    templates = pinned(HERE / "templates.json", TEMPLATES)
    baseline = pinned(HERE.parent / "NativeBridge/mainnet.json", native.PIN)
    require(snapshot["templates"] == TEMPLATES and snapshot["native_pin"] == native.PIN, "inputs")
    pins = json.loads((ROOT / "sources.json").read_text())
    require(templates["pin"] == pins[templates["repository"]], "source revision")
    require((snapshot["chain"], snapshot["start"], snapshot["end"], snapshot["block"],
             snapshot["timestamp"]) == (2345, 17908009, 18022496, END_HASH, 1798796003), "scope")
    topics = sorted(t for c in templates["contracts"].values() for t in c["topics"].values())
    require(len(set(topics)) == 17 and topics == snapshot["events"]["topics"], "topic coverage")
    require(snapshot["events"]["logs"] == [], "changed or incomplete event result needs review")

    # Never interpret the L2 native endpoint as a Gateway proxy. Sampled
    # runtime and historical archive pins are independent of the local build.
    runtime = snapshot["native_runtime"]
    require(runtime == dict(address=native.BRIDGE, size=7484, sha256=native.CODE,
                            slots={k: "0x" + "00"*32 for k in ("implementation", "beacon")}),
            "native runtime or proxy slot")
    require(all(runtime["size"] != c["size"] for c in templates["contracts"].values()),
            "review candidate lengths")
    return dict(bitvm=dict(deployment="Unknown", principal="Unknown", topics=len(topics),
                           reason="No independently bound Gateway proxy or settlement in this sample"),
                native_5030=reconcile(snapshot, baseline))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fresh", nargs="?", type=Path, help="compare a new capture to the reviewed one")
    args = parser.parse_args()
    data = pinned(HERE / "snapshot.json", PIN)
    result = review(data)
    if args.fresh:
        observed = json.loads(args.fresh.read_text())
        review(observed)
        require(observed == data, "capture changed")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
