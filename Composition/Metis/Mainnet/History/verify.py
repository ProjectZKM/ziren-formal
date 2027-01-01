"""Offline replay and regression controls for the historical bridge only."""
from copy import deepcopy
from hashlib import sha256
import json
import re
import subprocess

from observe import (CREDITS, HERE, IMPL, L1, L2, LINK, L2_USDT, PAID_ACCOUNT, PAID_PAIR,
                     RECIPIENT, RPC, TRANSFER, TXS, USDT, WINDOWS, MESSENGER, PREVIOUS, fields, require, word)
import check as legacy


PIN = "89659d9b96d410313bd710abd227004e797cae699ca256045bcca626f1bcb590"
PAYMENT_PIN = "45e244f63f7e22d471849636297fb8e92530e933c11c205a25a9e85b176a1a3b"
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
        split = PREVIOUS[chain]
        left, right = search["join"]
        endpoint(left, chain, split, token)
        endpoint(right, chain, split + 1, token)
        require(left["hash"] == right["parentHash"] and left["balance"] == right["balance"] == 0,
                "discontinuous search window")
        expected = [[h, min(h + 49, hi), []] for lo, hi in ((first, split), (split + 1, last))
                    for h in range(lo, hi + 1, 50)]
        require(search["pages"] == expected, "incomplete search or new transfer requires review")
        reference = lock if chain == 1 else burn
        [item] = search["control"]
        anchor(item, reference["tx"])
        require(fields(item, "address topics data logIndex") == reference["logs"][0], "positive control")


    # No message hash assumption. Only outbound SentMessage events are
    # present in this interval on the L1 messenger used by the paid control.
    messenger = data["messenger"]
    require(messenger["address"] == MESSENGER, "wrong messenger")
    [control] = messenger["control"]
    require(control["address"] == MESSENGER and control["removed"] is False and
            control["transactionHash"] == PAID_PAIR[1][2] and
            control["topics"][0] == "0x4641df4a962071e12719d8c8c8e5ac7fc4d97b927346a3d7a335b1f7517e133c",
            "wrong relay control")
    _, first, last, _ = WINDOWS[0]
    ranges = [[n, min(last, n + 49)] for n in range(first, last + 1, 50)]
    require([page[:2] for page in messenger["pages"]] == ranges, "relay coverage")
    for lo, hi, events in messenger["pages"]:
        for item in events:
            require(item["address"] == MESSENGER and item["removed"] is False and
                    lo <= int(item["blockNumber"], 16) <= hi and
                    item["topics"][0] == "0x678d1db16886696652bddc90d68217be474de2ce959bf7383cb63eaa8c6f1afa",
                    "unexpected messenger event requires attribution")
    require(int(burn["logs"][2]["data"][130:194], 16) == 108498 and
            int(burn["balance-1"], 16) - int(burn["balance0"], 16) == 3098420557,
            "wrong unresolved message")


def validate_pair(pair):
    for row, (chain, height, identity) in zip(pair, PAID_PAIR, strict=True):
        tx, pre, post = row["tx"], row["before"], row["after"]
        asset = USDT if chain == 1 else L2_USDT
        require(row["chain"] == chain and row["token"] == asset and
                row["account"] == PAID_ACCOUNT and row["status"] == "0x1", "payment identity")
        endpoint(pre, chain, height - 1, asset)
        endpoint(post, chain, height, asset)
        require(pre["hash"] == post["parentHash"] and tx["blockHash"] == post["hash"] and
                tx["blockNumber"] == post["number"] and tx["hash"] == identity, "payment block")
        require(len(row["logs"]) == 4 and row["movements"] == row["logs"][:1], "payment transfers")
        previous = -1
        for event in row["logs"]:
            anchor(event, tx)
            index = int(event["logIndex"], 16)
            require(index > previous, "event order")
            previous = index
    require(int(pair[0]["after"]["timestamp"], 16) < int(pair[1]["after"]["timestamp"], 16),
            "payment precedes request")


def regressions(data, inputs, pair):
    # Alter parsed fields independently of the digest check.
    controls = [
        (("credits", 0, "after", "deposits"), 0),
        (("credits", 1, "after", "balance"), 0),
        (("credits", 1, "before", "impl"), "0x0"),
        (("credits", 0, "movements", 0, "removed"), True),
        (("credits", 1, "movements", 0, "transactionHash"), CREDITS[0][1]),
        (("credits", 0, "movements", 0, "topics", 2), "0x" + word(RECIPIENT)),
        (("credits", 0, "bridgeLogs"), [{}]),
        (("searches", 1, "join", 1, "parentHash"), "0x0"),
        (("messenger", "address"), L1),
        (("messenger", "pages"), data["messenger"]["pages"][:-1]),
        (("messenger", "pages", 0, 2), [data["messenger"]["control"][0]]),
        (("messenger", "control", 0, "removed"), True),
        (("searches", 0, "address"), L2_USDT),
        (("searches", 1, "end", "dispatcher"), "0x01"),
        (("searches", 0, "pages"), data["searches"][0]["pages"][:-1]),
        (("searches", 1, "pages", 2, 2), [inputs[2]["logs"][0]]),
        (("searches", 1, "control", 0, "data"), "0x00"),
        (("searches", 0, "end", "balance"), 3098420557),
    ]
    paired = [
        ((0, "account"), RECIPIENT),
        ((0, "tx", "hash"), TXS[2][3]),
        ((1, "movements"), []),
        ((1, "after", "implementationCode"), "0" * 64),
        ((1, "logs", 2, "blockHash"), pair[0]["after"]["hash"]),
    ]
    for candidate, mutations, validate_one in [
        (data, controls, lambda x: validate(x, inputs)), (pair, paired, validate_pair)
    ]:
        reject_mutations(candidate, mutations, validate_one)
    return len(controls) + len(paired)


def reject_mutations(data, controls, check):
    for path, replacement in controls:
        bad = deepcopy(data)
        target = bad
        for step in path[:-1]:
            target = target[step]
        target[path[-1]] = replacement
        try:
            check(bad)
        except ValueError:
            continue
        raise ValueError(f"accepted changed observation {path}")


def credit(row):
    a, b = row["before"], row["after"]
    return (f"⟨{row['tx']['to'] or row['created']}, {legacy.log(row['movements'][0])}, "
            f"{a['balance']}, {b['balance']}, {a['deposits']}, {b['deposits']}⟩")


def search(row):
    hits = [legacy.log(event) for _, _, page in row["pages"] for event in page]
    return (f"⟨{row['chain']}, {row['address']}, {row['topics'][2]}, "
            f"{row['start']['balance']}, {row['end']['balance']}, [{', '.join(hits)}]⟩")


def settled_tx(row):
    # The historical Tx field total denotes L2 supply or L1 actual escrow.
    tx, before, after = row["tx"], row["before"], row["after"]
    total = "escrow" if row["chain"] == 1 else "supply"
    values = [row["chain"], tx["blockNumber"], row["status"], tx["from"], tx["to"],
              legacy.blob(tx["input"]), "[" + ", ".join(map(legacy.log, row["logs"])) + "]",
              row["token"], row["account"], before["balance"], after["balance"],
              before[total], after[total]]
    return "⟨" + ", ".join(map(str, values)) + "⟩"


def audit(data, inputs, pair):
    x, y = map(credit, data["credits"])
    eth, metis = map(search, data["searches"])
    laws = ["Metis.Mainnet.History." + name for name in ("excess", "forward", "reverse_open")]
    laws.extend(["observed_principal", "Metis.Mainnet.History.reverse_paid", "settled_principal"])
    concrete = ["unbooked_units", "no_terminal_observation", "history_controls",
                "paid_pair", "payment_controls"]
    code = "import Composition.Metis.Mainnet.History.Balance\n" + legacy.program(*inputs)
    code += f"""
open Metis.Mainnet.History
def redeemed : Tx := {settled_tx(pair[0])}
def release : Release := ⟨{settled_tx(pair[1])}, {pair[1]["before"]["deposits"]}, {pair[1]["after"]["deposits"]}⟩
theorem paid_pair : paid redeemed release = true ∧ burned redeemed = 3419443598 := by decide +kernel
theorem settled_principal :
    redeemed.balanceBefore + release.tx.balanceBefore =
      redeemed.balanceAfter + release.tx.balanceAfter ∧
    redeemed.totalBefore + release.tx.balanceBefore =
      redeemed.totalAfter + release.tx.balanceAfter ∧
    release.tx.totalBefore + release.tx.balanceBefore =
      release.tx.totalAfter + release.tx.balanceAfter ∧
    release.bookBefore + release.tx.balanceBefore =
      release.bookAfter + release.tx.balanceAfter :=
  reverse_paid redeemed release paid_pair.1
def changedWord (offset : Nat) : Release :=
  {{release with tx.input.value := release.tx.input.value + 256^(release.tx.input.size - offset - 32)}}
theorem payment_controls :
    paid burn release = false ∧
    paid redeemed (changedWord (4 + 4 * 32)) = false ∧
    paid redeemed (changedWord (4 + 7 * 32 + 4 + 5 * 32)) = false ∧
    paid redeemed {{release with tx.owner := burn.sender}} = false ∧
    paid redeemed {{release with tx.balanceAfter := 0}} = false ∧
    paid redeemed {{release with tx.totalAfter := release.tx.totalAfter + 1}} = false ∧
    paid redeemed {{release with bookAfter := release.bookAfter + 1}} = false ∧
    paid redeemed {{release with tx.logs := release.tx.logs.drop 1}} = false :=
  by decide +kernel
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
    run = subprocess.run(["lean", "-DwarningAsError=true", path], cwd=legacy.ROOT, text=True,
                         stdout=subprocess.PIPE)
    output = run.stdout
    print(output, end="")
    run.check_returncode()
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
    payment = (HERE / "payment.json").read_bytes()
    require(sha256(payment).hexdigest() == PAYMENT_PIN, "payment digest changed")
    pair = json.loads(payment)
    validate_pair(pair)
    require(data["messenger"]["control"] == [pair[1]["logs"][-1]], "relay control mismatch")
    controls = regressions(data, inputs, pair)
    audit(data, inputs, pair)
    result = dict(history=PIN, legacyInputs=legacy.PINS, currentERC20="Unknown",
                  linkExcess=sum(int(row["movements"][0]["data"], 16) for row in data["credits"]),
                  observedRelease=dict(digest=PAYMENT_PIN, burn=pair[0]["tx"]["hash"],
                                       payment=pair[1]["tx"]["hash"],
                                       units=pair[1]["after"]["balance"] - pair[1]["before"]["balance"]),
                  unresolvedBurn=inputs[2]["tx"]["hash"], usdtPayment="Unknown", usdtRefund="Unknown",
                  controls=controls, messageNonce=108498, unresolvedUnits=3098420557,
                  relayPages=len(data["messenger"]["pages"]), messenger=MESSENGER,
                  noInboundTransfer=[dict(chain=x["chain"], first=x["pages"][0][0],
                                          last=x["pages"][-1][1]) for x in data["searches"]])
    (OUT / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
