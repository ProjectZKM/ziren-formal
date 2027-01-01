"""Reject settlement prices with no reproducible, aligned Core block identity."""
from hashlib import sha256
import json
from probe import ROOT


def classify(row):
    a, b = row["reads"]
    if any(sample["before"] != row["core"] or sample["after"] != row["core"] for sample in (a, b)):
        return "Unknown: height"
    if a["oracleE1"] != b["oracleE1"] or a["oracleE1"] <= 0:
        return "Unknown: price"
    return "Candidate"


def require(test):
    if not test:
        raise ValueError("Unexpected evidence for the historical precompile probe")


def main():
    blob = (ROOT/"mainnet.json").read_bytes()
    require(sha256(blob).hexdigest() == "223a97d59db45dec7d6de56aa96bbe77c5caec28d0e584d71169c1bd03ceec94")
    rows = json.loads(blob)
    hours = json.loads((ROOT.parent/"mainnet.json").read_bytes())["hours"]
    require(len(rows) == 6)
    for row, ledger in zip(rows, hours, strict=True):
        require((row["core"], row["time"]) == (ledger["block"], ledger["time"]))
        require(row["stamp"] < row["time"] // 1000 <= row["nextStamp"])
        a, b = row["reads"]
        require(row["core"] < a["before"] < a["after"] <= b["before"] < b["after"])
        require(classify(row) == "Unknown: height")
        print(row["core"], row["height"], a["oracleE1"], b["oracleE1"], classify(row))
    require(sum(x["reads"][0]["oracleE1"] != x["reads"][1]["oracleE1"] for x in rows) == 2)
    a = dict(before=1, after=1, oracleE1=100)
    require(classify(dict(core=1, reads=[a, a])) == "Candidate")
    require(classify(dict(core=1, reads=[a, dict(a, oracleE1=110)])) == "Unknown: price")
    require(classify(dict(core=1, reads=[a, dict(a, after=2)])) == "Unknown: height")
    print("PASS all six source rejections. No canonical BTC oracle price established.")


if __name__ == "__main__":
    main()
