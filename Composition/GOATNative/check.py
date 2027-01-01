"""Offline verification of GOAT withdrawal 5030 and its Bitcoin outpoint."""
import json
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

HERE = Path(__file__).resolve().parent
PIN = "d12a56f7db9c49f21e2cdcf5916404893998cdb552531b248c528812d6062e10"
CODE = "76f88a0de4c551693b14409d0513d4da8b678d7a36c8098308928be0f6d85982"
BRIDGE = "0xbc10000000000000000000000000000000000003"
FOUNDATION = BRIDGE[:-1]+"2"
WITHDRAW = "0xbe7c38d37e8132b1d2b29509df9bf58cf1126edf2563c00db0ef3a271fb9f35b"
PAID = "0xb74f5dbf34aabe02f20ff775b898acf1a9f70e4fbd48ad50548acae86e1ccd78"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def words(s):
    require(s.startswith("0x") and (len(s)-2) % 64 == 0, "ABI word alignment")
    return [int(s[k:k+64], 16) for k in range(2, len(s), 64)]


def string(data, offset, count):
    require(data[offset] == count*32, "dynamic offset")
    raw = b"".join(n.to_bytes(32, "big") for n in data[count+1:])
    size = data[count]
    require(33 < size < 91 and size <= len(raw) and not any(raw[size:]), "receiver")
    return raw[:size].decode("ascii")


def change(t, user):
    before, after = t["changes"][user]
    return after-before


def projection(d):
    w, p, b = d["withdraw"], d["paid"], d["btc"]
    require(d["chain"] == 2345 and d["interval"] == [w["hash"], p["hash"]], "network or interval")
    require(int(w["blockNumber"], 16) < int(p["blockNumber"], 16) and b["status"]["confirmed"], "blocks")
    for t in (w, p):
        st = t["storage"]
        require(t["status"] == "0x1" and t["to"] == t["event"]["address"] == BRIDGE, "contract")
        require(t["runtime"] == [CODE, CODE] and int(st["beacon"], 16) == int(st["implementation"], 16) == 0,
                "deployment")
        require(int(t["calls"]["REQUEST_PER_BLOCK()"], 16) == 32, "immutable")
        require(int(st["post"], 16)-int(st["pre"], 16) == change(t, BRIDGE), "balance projection")
    require(w["input"][:10] == "0xa81de869" and p["input"][:10] == "0xb670ab5e", "selectors")
    abi = words("0x"+w["input"][10:])
    wid, txid, index, paid = words("0x"+p["input"][10:])
    wt, pt = w["event"]["topics"], p["event"]["topics"]
    require(wt[0] == WITHDRAW and pt[0] == PAID and int(wt[1], 16) == wid == int(pt[1], 16)
            and int(wt[2], 16) == int(w["from"], 16), "withdrawal ID or payer")
    wd = words(w["event"]["data"])
    require(words(p["event"]["data"]) == [txid, index, paid], "settlement parameters")
    require(txid.to_bytes(32, "little").hex() == b["txid"] and index < len(b["outputs"]), "outpoint")
    out = b["outputs"][index]
    require(string(abi, 0, 2) == string(wd, 3, 4) == out["scriptpubkey_address"] and
            abi[1] == wd[2], "recipient or price limit")
    require(sum(b["inputs"]) == sum(x["value"] for x in b["outputs"])+b["fee"], "Bitcoin fee")
    gross = int(w["value"], 16)
    minimum, rate, cap = words(w["calls"]["withdrawParam()"])
    require(gross >= minimum and -change(w, w["from"]) == gross + w["gas"], "user debit")
    values = [gross, rate, cap, wd[0], wd[1], b["fee"], paid, out["value"],
              change(w, BRIDGE), -change(p, BRIDGE), change(p, FOUNDATION)]
    require(all(type(v) is int and v >= 0 for v in values), "unsigned units")
    return ", ".join(map(str, values))


def main():
    data = (HERE/"mainnet.json").read_bytes()
    require(sha256(data).hexdigest() == PIN, "projection digest")
    d = json.loads(data)
    values = projection(d)
    for section, key, wrong in (("paid", "to", FOUNDATION), ("btc", "txid", "00"*32), ("btc", "fee", 0),
                                ("withdraw", "status", "0x0"), ("withdraw", "gas", 0)):
        e = deepcopy(d)
        e[section][key] = wrong
        try:
            projection(e)
        except ValueError:
            continue
        raise ValueError(f"Accepted changed {key}")
    src = f"""import Composition.GOATNative.Receipt
open Goat.Native
def actual : Receipt := ⟨{values}⟩
theorem recorded : matchesReceipt actual = true := by decide +kernel
theorem changes :
    matchesReceipt {{actual with outputSats := actual.outputSats + 1}} = false ∧
    matchesReceipt {{actual with rate := 20}} = false ∧
    matchesReceipt {{actual with treasury := 0}} = false ∧
    matchesReceipt {{actual with custodyIn := 0}} = false := by decide +kernel
#print axioms recorded
#print axioms changes
#print axioms Goat.Native.reconcile
#print axioms Goat.Native.total
"""
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"Receipt5030.lean"
        path.write_text(src)
        audit = subprocess.check_output(["lean", "-DwarningAsError=true", path], text=True)
    print(audit, end="")
    for k in ["recorded", "changes", "Goat.Native.reconcile", "Goat.Native.total"]:
        reports = [x for x in audit.splitlines() if x.startswith(f"'{k}' ")]
        require(len(reports) == 1 and (reports[0].endswith("does not depend on any axioms") or
                (k in {"Goat.Native.reconcile", "Goat.Native.total"} and reports[0].endswith("depends on axioms: [propext, Quot.sound]"))),
                f"unexpected axiom report {k}")
    print("PASS native bridge 5030. 52000 sats = 51643 received + 305 miner fee + 52 tax.")


if __name__ == "__main__":
    main()
