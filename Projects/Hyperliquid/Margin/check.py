"""Audit the BTC perpetual margin proofs and compare executable Lean with the published tier rule."""
import argparse
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LOCK = json.loads((HERE / "btc.json").read_bytes())


def require(ok, error):
    if not ok:
        raise SystemExit(error)


def btc(meta):
    """Select exactly one BTC market, then follow its table ID rather than its list index."""
    assets = [asset for asset in meta["universe"] if asset["name"] == "BTC"]
    require(len(assets) == 1, "Expected exactly one BTC perpetual")
    tables = [row for row in meta["marginTables"] if row[0] == assets[0]["marginTableId"]]
    require(len(tables) == 1, "Missing or ambiguous BTC margin table")
    return {"universe": assets, "marginTables": tables}


def verify(meta):
    selected = btc(meta)
    require(json.dumps(selected, sort_keys=True) == json.dumps(LOCK["projection"], sort_keys=True),
            "BTC market or tiers changed, review the model and policy snapshot")
    asset, = selected["universe"]
    (_, table), = selected["marginTables"]
    tiers = [(Fraction(row["lowerBound"]), row["maxLeverage"]) for row in table["marginTiers"]]
    require(asset["marginTableId"] == 56 and asset["maxLeverage"] == tiers[0][1] and
            tiers == [(0, 40), (150_000_000, 20)] and asset["szDecimals"] == 5, "Unexpected BTC rules")
    return asset["szDecimals"], tiers


def controls():
    for change in ["tier", "leverage", "precision", "link", "duplicate"]:
        candidate = deepcopy(LOCK["projection"])
        asset = candidate["universe"][0]
        high = candidate["marginTables"][0][1]["marginTiers"][1]
        if change == "tier":
            high["lowerBound"] = "150000001.0"
        elif change == "leverage":
            high["maxLeverage"] += 1
        elif change == "precision":
            asset["szDecimals"] += 1
        elif change == "link":
            asset["marginTableId"] += 1
        else:
            candidate["marginTables"].append(candidate["marginTables"][0])
        try:
            verify(candidate)
        except SystemExit:
            continue
        raise SystemExit(f"Accepted altered BTC metadata for {change}")


def expected(q, p, leverage, decimals, tiers):
    """Use the recursive maintenance deduction, independently of Lean's excess formula."""
    usd = Fraction(q, 10**decimals) * Fraction(p, 10**6)
    cap = tiers[0][1]
    rate = Fraction(1, 2 * cap)
    deduction = Fraction(0)
    for lower, new_cap in tiers[1:]:
        if usd <= lower:
            break
        next_rate = Fraction(1, 2 * new_cap)
        deduction += lower * (next_rate - rate)
        cap, rate = new_cap, next_rate
    maintenance = (usd * rate - deduction) * 10**6
    row = [q * p, cap, maintenance.numerator, maintenance.denominator]
    if 1 <= leverage <= cap:
        initial = usd * 10**6 / leverage
        row += [initial.numerator, initial.denominator]
    return row


def regression(decimals, tiers):
    # Realistic marks and quantities, then synthetic vectors one E11 unit from the cut.
    positions = set(product([0, 1, 99_999, 100_000, 149_999_999, 150_000_000, 150_000_001, 500_000_000],
                            [0, 1, 67_123_456_789, 99_999_999_999, 100_000_000_000, 100_000_000_001]))
    cut = int(tiers[1][0]) * 10**(decimals + 6)
    positions.update((1, cut + d) for d in (-1, 0, 1))
    samples = [(q, p, leverage) for q, p in sorted(positions) for leverage in range(42)]
    stream = "".join(f"{q} {p} {l}\n" for q, p, l in samples)
    output = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", HERE / "Probe.lean"],
                                     cwd=ROOT, text=True, input=stream)
    rows = [json.loads(line) for line in output.splitlines()]
    require(len(rows) == len(samples), "Incomplete margin probe")
    for args, got in zip(samples, rows, strict=True):
        want = expected(*args, decimals, tiers)
        require(got == want, f"Margin at {args}: expected {want}, got {got}")
    print(f"PASS {len(rows)} exact checks of notional, leverage cap, initial and maintenance margin")


def audit():
    files = [(HERE / f"{name}.lean", "Hyperliquid.Margin") for name in ("Model", "Proofs")]
    files.append((ROOT / "Claims/HyperliquidMargin.lean", "Formal"))
    names = []
    for path, namespace in files:
        text = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|opaque)\b", text),
                f"Unexpected proof construct in {path}")
        names.extend(namespace + "." + name for name in re.findall(r"^theorem (\w+)", text, re.M))
    require(len(names) == len(set(names)) == 14, "Review the margin proof inventory")
    script = "import Claims.HyperliquidMargin\n" + "".join(f"#print axioms {n}\n" for n in names)
    report = subprocess.check_output(["lean", "-DwarningAsError=true", "--stdin"],
                                     text=True, input=script, cwd=ROOT)
    rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                      report, re.M)
    require([n for n, _ in rows] == names, "Incomplete margin proof audit")
    print(report, end="")
    for name, used in rows:
        extra = {a.strip() for a in used.split(",") if a.strip()} - {"propext", "Classical.choice", "Quot.sound"}
        require(not extra, f"Unexpected axioms for {name}: {extra}")
    print(f"PASS {len(rows)} theorems including three public BTC margin claims")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--meta", type=Path, help="also check BTC in an external mainnet meta response")
    source = parser.parse_args().meta
    policy = verify(LOCK["projection"])
    if source:
        raw = source.read_bytes()
        verify(json.loads(raw))
        exact = sha256(raw).hexdigest() == LOCK["meta_sha256"]
        print(f"PASS BTC market and linked tier table (full response digest matches snapshot: {exact})")
    controls()
    print("PASS BTC metadata and five rejection controls")
    audit()
    regression(*policy)


if __name__ == "__main__":
    main()
