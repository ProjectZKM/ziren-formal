"""Offline replay and regression controls for the historical bridge only."""
from copy import deepcopy
from hashlib import sha256
import json
import re
import subprocess

from observe import (CREDITS, HERE, IMPL, L1, L2, LINK, L2_USDT, RECIPIENT, RPC, TRANSFER,
                     TXS, USDT, WINDOWS, fields, require, word)
import check as legacy


PIN = "e79bf944b7a866b3a7ed4c18894370dac292b4b1febc794b38ac047f9abc027a"
TOKEN_CODE = {
    LINK: "9792a60e149086e16264936114044e08b07981f87f64293339df5cd659e92a29",
    USDT: "6d967f98f2f3843065688dc2065248e3686b56fc0b6ddfa82007df016148becb",
    L2_USDT: "728aa9f15b5b5da3a85157572cd6817af25e30d0c140af6afcaf4ce8535d632e",
}
OUT = legacy.ROOT / ".work/metis-mainnet/history"


def endpoint(row, chain, height, token):
    require(row["number"] == hex(height) and row["tokenCode"] == TOKEN_CODE[token], "endpoint")
    require(row["bridgeCode"] == legacy.RUNTIME[L1 if chain == 1 else L2], "legacy bridge code")
    if chain == 1:
        require(row["impl"] == "0x" + word(IMPL) and
                row["implementationCode"] == legacy.RUNTIME[IMPL], "legacy proxy")
    else:
        require(int(row["impl"], 16) == 0 and row["dispatcher"] == "0x", "deployment scope")


def anchor(event, tx):
    keys = "blockNumber blockHash transactionIndex"
    require(event["removed"] is False and event["transactionHash"] == tx["hash"] and
            fields(event, keys) == fields(tx, keys), "event provenance")


def validate(data, inputs):
    lock, _, burn = inputs
    require(data["providers"] == {str(c): url for c, url in RPC.items()}, "provider set")
    for row, (height, txid) in zip(data["credits"], CREDITS, strict=True):
        a, b, tx = row["before"], row["after"], row["tx"]
        endpoint(a, 1, height - 1, LINK)
        endpoint(b, 1, height, LINK)
        require(row["chain"] == 1 and tx["hash"] == txid and row["status"] == "0x1" and
                tx["blockNumber"] == b["number"] and tx["blockHash"] == b["hash"]
                and b["parentHash"] == a["hash"], "credit block")
        require(row["bridgeLogs"] == [] and len(row["movements"]) == 1, "extra bridge activity")
        event = row["movements"][0]
        anchor(event, tx)
        sender = tx["to"] or row["created"]
        require(event["address"] == LINK and
                event["topics"] == [TRANSFER, "0x" + word(sender), "0x" + word(L1)], "movement")
        quantity = int(event["data"], 16)
        require(quantity > 0 and a["deposits"] == b["deposits"] and
                b["balance"] == a["balance"] + quantity, "unbooked movement")
    require(burn["account"] == RECIPIENT, "USDT sender")
    for search, (chain, first, last, token) in zip(data["searches"], WINDOWS, strict=True):
        require(search["chain"] == chain and search["address"] == token and
                search["topics"] == [TRANSFER, None, "0x" + word(RECIPIENT)], "query binding")
        start, end = search["start"], search["end"]
        endpoint(start, chain, first, token)
        endpoint(end, chain, last, token)
        if chain == 1:
            require(start["number"] == burn["tx"]["l1BlockNumber"], "origin")
        else:
            require(start["hash"] == burn["tx"]["blockHash"] and
                    start["balance"] == int(burn["balance0"], 16), "burn block")
        require(start["balance"] == end["balance"] == 0, "recipient balance")
        expected = [[h, min(h + 49, last), []] for h in range(first, last + 1, 50)]
        require(search["pages"] == expected, "incomplete search or new transfer requires review")
        reference = lock if chain == 1 else burn
        [item] = search["control"]
        anchor(item, reference["tx"])
        require(fields(item, "address topics data logIndex") == reference["logs"][0], "positive control")


def regressions(data, inputs):
    # Alter parsed fields independently of the digest check.
    controls = [
        (("credits", 0, "after", "deposits"), 0),
        (("credits", 1, "after", "balance"), 0),
        (("credits", 1, "before", "impl"), "0x0"),
        (("credits", 0, "movements", 0, "removed"), True),
        (("credits", 1, "movements", 0, "transactionHash"), CREDITS[0][1]),
        (("credits", 0, "movements", 0, "topics", 2), "0x" + word(RECIPIENT)),
        (("credits", 0, "bridgeLogs"), [{}]),
        (("searches", 0, "address"), L2_USDT),
        (("searches", 1, "end", "dispatcher"), "0x01"),
        (("searches", 0, "pages"), data["searches"][0]["pages"][:-1]),
        (("searches", 1, "pages", 2, 2), [inputs[2]["logs"][0]]),
        (("searches", 1, "control", 0, "data"), "0x00"),
        (("searches", 0, "end", "balance"), 3098420557),
    ]
    for path, replacement in controls:
        bad = deepcopy(data)
        target = bad
        for step in path[:-1]:
            target = target[step]
        target[path[-1]] = replacement
        try:
            validate(bad, inputs)
        except ValueError:
            continue
        raise ValueError(f"accepted changed observation {path}")
    return len(controls)


def credit(row):
    a, b = row["before"], row["after"]
    return (f"⟨{row['tx']['to'] or row['created']}, {legacy.log(row['movements'][0])}, "
            f"{a['balance']}, {b['balance']}, {a['deposits']}, {b['deposits']}⟩")


def search(row):
    hits = [legacy.log(event) for _, _, page in row["pages"] for event in page]
    return (f"⟨{row['chain']}, {row['address']}, {row['topics'][2]}, "
            f"{row['start']['balance']}, {row['end']['balance']}, [{', '.join(hits)}]⟩")


def audit(data, inputs):
    x, y = map(credit, data["credits"])
    eth, metis = map(search, data["searches"])
    laws = ["Metis.Mainnet.History." + name for name in ("excess", "forward", "reverse_open")]
    laws.append("observed_principal")
    concrete = ["unbooked_units", "no_terminal_observation", "history_controls"]
    code = "import Composition.Metis.Mainnet.History.Balance\n" + legacy.program(*inputs)
    code += f"""
open Metis.Mainnet.History
def firstCredit : Credit := {x}
def secondCredit : Credit := {y}
def payment : Search := {eth}
def refund : Search := {metis}
theorem unbooked_units : explains firstCredit secondCredit deposit = true ∧
    firstCredit.units + secondCredit.units = 1410000000000000 := by decide +kernel
theorem no_terminal_observation : unmatched burn payment refund = true := by decide +kernel
theorem observed_principal :
    deposit.tx.totalAfter = deposit.recordedAfter + 1410000000000000 ∧
    deposit.tx.balanceBefore + deposit.earlier.data.value + mint.tx.balanceBefore =
      deposit.tx.balanceAfter + mint.tx.balanceAfter ∧
    burn.balanceBefore + payment.startBalance =
      refund.endBalance + payment.endBalance + 3098420557 := by
  have gap := excess firstCredit secondCredit deposit mint unbooked_units.1 link_accounts.1
  have debit := reverse_open burn payment refund no_terminal_observation
  exact ⟨unbooked_units.2 ▸ gap.2, (forward deposit mint link_accounts.1).1,
    burn_only.2 ▸ debit.2.1⟩
theorem history_controls :
    explains secondCredit firstCredit deposit = false ∧
    explains {{firstCredit with sender := 0}} secondCredit deposit = false ∧
    explains firstCredit {{secondCredit with bookAfter := 0}} deposit = false ∧
    explains firstCredit secondCredit {{deposit with recordedBefore := 0}} = false ∧
    unmatched burn {{payment with recipient := 0}} refund = false ∧
    unmatched burn {{payment with inbound := [transfer tether l1 burn.sender (burned burn)]}} refund = false ∧
    unmatched burn payment {{refund with inbound := [transfer usdt 0 burn.sender (burned burn)]}} = false :=
  by decide +kernel
"""
    code += "".join(f"#print axioms {name}\n" for name in laws + concrete)
    path = OUT / "Replay.lean"
    path.write_text(code)
    output = subprocess.check_output(["lean", "-DwarningAsError=true", path], cwd=legacy.ROOT, text=True)
    print(output, end="")
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                      output, re.M)
    require(sorted(k for k, _ in rows) == sorted(laws + concrete), "missing declaration")
    for name, deps in rows:
        allowed = {"propext", "Quot.sound"} if name in laws else set()
        require(set(filter(None, deps.split(", "))) <= allowed, f"unexpected axioms for {name}")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    raw = (HERE / "history.json").read_bytes()
    require(sha256(raw).hexdigest() == PIN, "history digest changed")
    data = json.loads(raw)
    inputs = list(map(legacy.load, TXS))
    validate(data, inputs)
    controls = regressions(data, inputs)
    audit(data, inputs)
    result = dict(history=PIN, legacyInputs=legacy.PINS, currentERC20="Unknown",
                  linkExcess=sum(int(row["movements"][0]["data"], 16) for row in data["credits"]),
                  usdtPayment="Unknown", usdtRefund="Unknown", controls=controls,
                  noInboundTransfer=[dict(chain=x["chain"], first=x["pages"][0][0],
                                          last=x["pages"][-1][1]) for x in data["searches"]])
    (OUT / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
