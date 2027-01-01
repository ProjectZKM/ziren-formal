"""Audit legacy evidence without treating a legacy transfer as a current bridge run."""
from hashlib import sha256
import json
import re
import subprocess

from capture import HERE, L1, L2, IMPL, DISPATCHER, TXS, require

ROOT = HERE.parents[2]
PINS = {
    "lock": "9cae6dc86db8d061de3c4e62752e1084cd48224e0bc3fdf732565b5aacd484e8",
    "mint": "1e745124171f9c3492388cb110e2e70f4035807083129cb0ad75cfb530418568",
    "burn": "2e022940c8509bb1f9826468a55e226b78fe988af2af2c266bf58d4483c5e917",
}
RUNTIME = {
    L1: "7b10142b7b93c3be7291db24cde9f80fdc7d3a8a35d4ac089cff044745edb347",
    IMPL: "8be226e8eb824e3fbd573a83498951ca8ff075cd3bf81873e5aa830e93cce461",
    L2: "ad1bd7e8cf51a3bd63f6cd735aa3556c8864698b04a2b352b200876df94dbe71",
}


def load(case):
    name, chain, height, identity = case
    raw = (HERE / "evidence" / f"{name}.json").read_bytes()
    require(sha256(raw).hexdigest() == PINS[name], f"Changed evidence {name}")
    record = json.loads(raw)
    check_record(record, chain, height, identity)
    return record


def check_record(record, chain, height, identity):
    t, d = record["tx"], record["deployment"]
    address = L1 if chain == 1 else L2
    slots = d["slots"]
    require(record["chain"] == chain and t["hash"] == identity and int(t["blockNumber"], 16) == height,
            "Wrong transaction")
    require(d["address"] == address and d["previousRuntime"] == d["runtime"] ==
            d["emitters"][address] == RUNTIME[address], "Wrong runtime")
    require(d["since"] == height - 49 and d["upgrades"] == [] and d["previousImpl"] == slots["impl"]
            and int(slots["beacon"], 16) == int(slots["legacyImplementation"], 16) == 0, "Proxy state")
    require(d["messenger"] == slots["slot0"] and d["opposite"] == slots["slot1"] and
            int(d["opposite"], 16) == int(L2 if chain == 1 else L1, 16), "Bridge getters")
    if chain == 1:
        require(slots["impl"] == d["getImplementation"] and int(slots["impl"], 16) == int(IMPL, 16) and
                slots["admin"] == d["getOwner"] and d["implementationRuntime"] == RUNTIME[IMPL], "L1 proxy")
        require(int(record["incoming"]["transactionIndex"], 16) < int(t["transactionIndex"], 16),
                "Unexpected same-block ordering")
    else:
        require(d["dispatcher"] == DISPATCHER and d["dispatcherCode"] == "0x" and
                int(slots["impl"], 16) == int(slots["admin"], 16) == 0, "Wrong legacy profile")
        require(t["queueOrigin"] == ("l1" if t["hash"] == TXS[1][3] else "sequencer"), "Queue origin")


# Pass raw length and big-endian integer to Lean, preserving leading zero bytes.
def blob(x):
    return f"⟨{len(bytes.fromhex(x[2:]))}, {hex(int(x[2:] or '0', 16))}⟩"


def log(x):
    return f"⟨{x['address']}, [{', '.join(x['topics'])}], {blob(x['data'])}⟩"


def transaction(x):
    t = x["tx"]
    a, b = ("from", "to") if x["chain"] == 1 else ("balance", "supply")
    fields = [str(x["chain"]), t["blockNumber"], x["status"], t["from"], t["to"], blob(t["input"]),
              "[" + ", ".join(map(log, x["logs"])) + "]", x["token"], x["account"],
              x[a + "-1"], x[a + "0"], x[b + "-1"], x[b + "0"]]
    return "⟨" + ", ".join(fields) + "⟩"


def program(d, m, w):
    t = m["tx"]
    return f"""import Composition.Metis.Mainnet.Legacy
open Metis.Mainnet.Legacy
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def deposit : Lock := ⟨{transaction(d)}, {log(d['incoming'])}, {d['deposits'][0]}, {d['deposits'][1]}⟩
def mint : Relay := ⟨{transaction(m)}, {t['l1BlockNumber']}, {t['l1Timestamp']}, {t['l1TxOrigin']}, {t['queueIndex']}⟩
def burn : Tx := {transaction(w)}
theorem lock_mint : linked deposit mint = true ∧ amount deposit = 296317761233803264 := by decide +kernel
theorem link_accounts : linkBalances deposit mint = true ∧
    deposit.tx.totalBefore = deposit.recordedBefore + 1410000000000000 ∧
    deposit.tx.totalAfter = deposit.recordedAfter + 1410000000000000 := by decide +kernel
theorem burn_only : withdrawal burn = true ∧ burned burn = 3098420557 := by decide +kernel
theorem link_controls :
    linked deposit {{mint with nonce := mint.nonce + 1}} = false ∧
    linked deposit {{mint with tx.owner := 0}} = false ∧
    linked deposit {{mint with tx.input.value := mint.tx.input.value + 1}} = false ∧
    linked {{deposit with tx.input.value := deposit.tx.input.value + 256^96}} mint = false ∧
    linkBalances {{deposit with earlier.data.value := 0}} mint = false ∧
    linkBalances {{deposit with recordedAfter := deposit.recordedAfter + 1}} mint = false ∧
    linkBalances deposit {{mint with tx.totalAfter := mint.tx.totalAfter + 1}} = false := by decide +kernel
theorem burn_controls :
    withdrawal {{burn with token := wrapped}} = false ∧
    withdrawal {{burn with owner := 0}} = false ∧
    withdrawal {{burn with totalAfter := burn.totalAfter + 1}} = false ∧
    withdrawal {{burn with logs := burn.logs.drop 1}} = false := by decide +kernel
"""


def main():
    data = list(map(load, TXS))
    for case, item in zip(TXS, data, strict=True):
        bad = json.loads(json.dumps(item))
        bad["deployment"]["slots"]["impl"] = "0x01"
        try:
            check_record(bad, *case[1:])
        except ValueError:
            continue
        raise ValueError("Modified deployment accepted")
    names = ["Metis.Mainnet.Legacy.same_delta", "Metis.Mainnet.Legacy.burn_delta",
             "lock_mint", "link_accounts", "burn_only", "link_controls", "burn_controls"]
    code = program(*data) + "".join(f"#print axioms {name}\n" for name in names)
    path = ROOT / ".work/metis-mainnet/Replay.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(code)
    run = subprocess.run(["lean", "-DwarningAsError=true", path], text=True, capture_output=True, cwd=ROOT)
    print(run.stdout, end="")
    require(run.returncode == 0, run.stderr or "Lean historical replay failed")
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                      run.stdout, re.M)
    require(sorted(k for k, _ in rows) == sorted(names), "Incomplete historical audit")
    for key, deps in rows:
        allowed = {"propext", "Quot.sound"} if key.startswith("Metis.Mainnet.Legacy.") else set()
        require(set(filter(None, deps.split(", "))) <= allowed, f"Unexpected axioms {key}")
    result = dict(legacyLink="lock and mint", legacyUsdt="burn only", usdtL1="Unknown",
                  currentERC20="Unknown", observations=PINS)
    (path.parent / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
