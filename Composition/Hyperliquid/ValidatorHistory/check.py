"""Bound independent BTC quotes, then compare the implied funding credits."""

import argparse
from datetime import datetime
from decimal import Decimal
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from collect import HERE, targets

PIN = '1b53c5d1dc6a2c89ae9cab66eca06caae31b626e1445b52a55f740d276d3b92b'
HOUR = 3_600_000
SPAN = 3_000
EXTENDED_PIN = '2d03569580e476b598a1c138c99d66a35f40a8563dd204059e3784cc501a8dd2'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def price_e6(value):
    require(isinstance(value, str) and re.fullmatch(r'[0-9]+(?:\.[0-9]{1,6})?', value), 'BTC decimal')
    whole, _, part = value.partition('.')
    units = int(whole) * 10**6 + int(part.ljust(6, '0'))
    require(units > 0, 'nonpositive BTC price')
    return units


def hex_id(value, width=64):
    return re.fullmatch('0x[0-9a-f]{' + str(width) + '}', value)


def validate(sample, span=SPAN):
    """The first block brackets the lower time limit. Its quotes are excluded."""
    require(span in (SPAN, 5000, 8000), "unsupported lookback")
    active = sample['active']
    require(active and len(dict(active)) == len(active), 'empty or duplicate validators')
    for key, stake in active:
        require(hex_id(key, 40) and type(stake) is int and stake > 0, 'validator stake')
    anchors = targets()
    require(len(anchors) == len(sample['windows']) == 6, 'window count')
    as_of = datetime.fromisoformat(sample['asOf'])
    require(as_of.tzinfo and as_of.timestamp() * 1000 > anchors[-1][1], 'snapshot chronology')
    block_hashes, reports = set(), {}
    for rows, (height, ms, block_hash) in zip(sample['windows'], anchors):
        require(2 <= len(rows) <= (50 if span == SPAN else 160) and rows[-1][:3] == [height, ms, block_hash], 'anchor')
        require(rows[-2][1] < ms // HOUR * HOUR <= ms, 'hour transition')
        require(rows[0][1] < ms - span <= rows[1][1], 'lower time bracket')
        for left, right in zip(rows, rows[1:]):
            require(left[0] + 1 == right[0] and left[1] < right[1], 'block gap or disorder')
        for block, time, digest, n, updates in rows:
            require(type(block) is int and type(time) is int, 'block height or time')
            require(hex_id(digest) and digest not in block_hashes and type(n) is int and n >= 0,
                    'block hash or transaction count')
            block_hashes.add(digest)
            previous, senders = -1, set()
            for index, tx, sender, px in updates:
                require(type(index) is int and previous < index < n, 'transaction index')
                require(hex_id(tx) and tx not in reports, 'transaction identity')
                require(hex_id(sender, 40) and sender not in senders, 'duplicate or invalid sender')
                price_e6(px)
                reports[tx] = (block, time, px)
                previous = index
                senders.add(sender)

    # A one-way inclusion check. The earlier replay's financial outputs are never inputs.
    hours = json.loads((HERE.parent / 'mainnet.json').read_text())['hours']
    prior = {u['hash']: (u['block'], u['time'], u['price']) for h in hours for u in h['updates']}
    require(len(prior) == 25 and prior.items() <= reports.items(), 'earlier reports not reproduced')
    return len(prior)


def interval(known, total):
    """Find both strict-majority cutoffs, retaining unknown stake in the denominator."""
    def cutoff(pairs):
        running = 0
        for price, stake in pairs:
            running += stake
            if 2 * running > total:
                return price
        return None

    ordered = sorted(known)
    lo, hi = cutoff(reversed(ordered)), cutoff(ordered)
    return [lo, hi] if lo is not None else None


def scenario(rows, weights, include):
    # Each sender carries weight once. Older reports from that sender are superseded.
    latest = {}
    for _, _, _, _, updates in (rows[1:] if include else rows[1:-1]):
        for _, _, sender, px in updates:
            latest[sender] = price_e6(px)
    known = [(px, weights[v]) for v, px in latest.items() if v in weights]
    return known, {
        'represented': len(known),
        'outsideRoster': len(latest.keys() - weights.keys()),
        'representedStake': sum(w for _, w in known),
        'conditionalBoundsE6': interval(known, sum(weights.values())),
    }


def analyze(sample, span=SPAN):
    reproduced = validate(sample, span)
    weights = dict(sample['active'])
    stake = sum(weights.values())
    results, certificates = [], []
    for rows in sample['windows']:
        h, t, digest, _, updates = rows[-1]
        prices = [price_e6(px) for row in rows[1:] for _, _, _, px in row[4]]
        result = {
            'height': h, 'time': t, 'hash': digest,
            'settlementOracle': 'Unknown',
            'reports': len(prices),
            'observedRangeE6': [min(prices), max(prices)] if prices else None,
            'atHeight': len(updates),
        }
        for key, include in [('before', False), ('through', True)]:
            known, result[key] = scenario(rows, weights, include)
            bounds = result[key]['conditionalBoundsE6']
            certificates.append((known, stake, bounds))
        results.append(result)
    return {
        'asset': 'BTC', 'lookbackMs': span, 'matchedPriorReports': reproduced,
        'proxyAsOf': sample['asOf'], 'proxyTotalStake': stake,
        'missingEvidence': ['historical stake and membership', 'eligibility and activation at funding'],
        'windows': results,
    }, certificates


def slice_rows(rows, span):
    first = next(i for i, r in enumerate(rows) if r[1] >= rows[-1][1] - span)
    require(first > 0, 'no lower bracket')
    return rows[first-1:]


def sensitivity(sample, prefixes):
    """Keep the original three-second projection and a single fixed roster."""
    full = [p + w for p, w in zip(prefixes, sample['windows'], strict=True)]
    validate(dict(sample, windows=full), 8000)
    require([slice_rows(w, SPAN) for w in full] == sample['windows'], 'three-second overlap')
    results = []
    proofs = []
    for span in (5000, 8000):
        windows = [slice_rows(w, span) for w in full]
        report, checks = analyze(dict(sample, windows=windows), span)
        results.append(report)
        for idx, (known, stake, bounds) in enumerate(checks):
            if bounds is None:
                proofs.append((known, stake, None))
                continue
            lo, hi = bounds
            support = min(sum(w for px, w in known if px >= lo),
                          sum(w for px, w in known if px <= hi))
            # Largest integer growth + 2*loss feasible under both strict inequalities.
            budget = 2 * support - stake - 1
            require(budget >= 0, 'not a strict majority')
            key = ('before', 'through')[idx % 2]
            report['windows'][idx // 2][key]['growthPlusTwiceLossBudget'] = budget
            proofs.append((known, stake + budget, bounds))
    return results, proofs


ACCOUNT = HERE.parent / 'mainnet.json'
RATES = HERE.parents[2] / 'Projects/Hyperliquid/Funding/fixtures/fundingHistory.json'


def credit_inputs():
    account, rates = ACCOUNT.read_bytes(), RATES.read_bytes()
    require(sha256(account).hexdigest() == '0f113a1fed4b1008c86dc005740b1f6ab3ef3fa8df2a8fc20f8e1103887bd2d7',
            'changed account history')
    require(sha256(rates).hexdigest() == '70facf11a4c2e9e3fac5af0d1cb5cb61ad12bc4fef6bb360d030fa61a63704c7',
            'changed independent rates')
    return json.loads(account), json.loads(rates)


def units(value, scale):
    n = Decimal(value).scaleb(scale)
    require(n == int(n), 'quantity precision')
    return int(n)


def compare_credits(reports, account, rates):
    """Project from flat using the trades. Consult the ledger only after pricing."""
    orders = account['orders']
    totals = dict.fromkeys(orders, 0)
    fills, ids = [], set()
    for f in account['fills']:
        order = orders[f['hash']]
        size = units(f['sz'], 5)
        require(f['tid'] not in ids and order['time'] == f['time'] > account['start']
                and size > 0 and f['side'] == ('B' if order['buy'] else 'A'), 'fill evidence')
        ids.add(f['tid'])
        totals[f['hash']] += size
        fills.append((order['block'], size if order['buy'] else -size))
    require(len(ids) == 6 and len(orders) == 5 and
            all(n == units(orders[k]['size'], 5) for k, n in totals.items()), 'incomplete orders')
    checks = []
    for report in reports:
        for w, h in zip(report['windows'], account['hours'], strict=True):
            require((w['height'], w['time']) == (h['block'], h['time']) and
                    all(b != w['height'] for b, _ in fills), 'ambiguous settlement order')
            lots = sum(d for b, d in fills if b < w['height'])
            matches = [units(r['fundingRate'], 18) for r in rates
                       if r['coin'] == 'BTC' and r['time'] == w['time']]
            require(len(matches) == 1 and lots <= 0 and matches[0] >= 0, 'unsupported rate or direction')
            rate = matches[0]
            for phase in ('before', 'through'):
                view = w[phase]
                bounds = view['conditionalBoundsE6']
                view['creditCheck'] = 'Unknown'
                if bounds is None:
                    continue
                lo, hi = bounds
                lower, upper = (-lots * px * rate // 10**23 for px in (lo, hi))
                if lower != upper:
                    continue
                checks.append((lots, rate, lo, hi, lower))
                obs = h['observed']
                actual = units(obs['usdc'], 6)
                view['expectedCreditE6'] = lower
                view['observedCreditE6'] = actual
                same = (lots, rate, lower) == (units(obs['szi'], 5), units(obs['fundingRate'], 18), actual)
                view['creditCheck'] = 'ConditionalMatch' if same else 'Mismatch'
    return checks


def audit(certificates, credits):
    names = {f'Hyperliquid.ValidatorHistory.{n}' for n in ('median_bounds', 'forced', 'possible', 'stable_bounds',
                                                              'credit_mono', 'constant_credit')}
    source = ['import Composition.Hyperliquid.ValidatorHistory.Bounds', 'open Hyperliquid.ValidatorHistory',
              'set_option maxRecDepth 2048',
              'example : certificate [(1, 3), (4, 3)] 10 1 4 = true := by decide +kernel',
              'example : certificate [(1, 5)] 10 1 1 = false := by decide +kernel',
              'example : certificate [(1, 6)] 10 1 1 = true := by decide +kernel']
    for known, stake, bounds in certificates:
        pairs = ', '.join(f'({px}, {w})' for px, w in known)
        if bounds is None:
            claim = f'2 * total [{pairs}] ≤ {stake}'
        else:
            lo, hi = bounds
            claim = f'certificate [{pairs}] {stake} {lo} {hi} = true'
        source.append(f'example : {claim} := by decide +kernel')
    for lots, rate, lo, hi, amount in credits:
        source.append(f"""example (x : Nat) (hx : {lo} ≤ x ∧ x ≤ {hi}) :
  Hyperliquid.Funding.payment .towardZero ({lots}) x {rate} = {amount} :=
  constant_credit (lo := {lo}) (hi := {hi}) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) x hx""")
    source.extend(f'#print axioms {name}' for name in sorted(names))
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / 'Certificates.lean'
        path.write_text('\n'.join(source) + '\n')
        run = subprocess.run(['lean', '-DwarningAsError=true', str(path)], text=True, stdout=subprocess.PIPE)
        print(run.stdout, end='')
        run.check_returncode()
    found = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                       run.stdout, re.M)
    require(len(found) == len(names) and {n for n, _ in found} == names, 'axiom inventory')
    for name, axioms in found:
        require(set(axioms.split(', ')) <= {'', 'propext', 'Classical.choice', 'Quot.sound'}, name)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--sample', type=Path, help='compare a public re-fetch with pinned blocks')
    args.add_argument('--json', type=Path, help='write conditional ranges and evidence status')
    opts = args.parse_args()
    raw = (HERE / 'sample.json').read_bytes()
    require(sha256(raw).hexdigest() == PIN, 'changed sample')
    sample = json.loads(raw)
    extra = (HERE / 'prefixes.json').read_bytes()
    require(sha256(extra).hexdigest() == EXTENDED_PIN, 'changed lookback evidence')
    prefixes = json.loads(extra)
    if opts.sample:
        fresh = json.loads(opts.sample.read_bytes())
        full = [p + w for p, w in zip(prefixes, sample['windows'], strict=True)]
        require(fresh['windows'] in (sample['windows'], full), 'public block projection changed')
        # Preserve the original three-second checks even on a longer capture.
        sample = dict(fresh, windows=sample['windows'])
        print('Refreshed eight-second projection' if fresh['windows'] == full
              else 'Refreshed only the three-second suffix. Earlier blocks remain pinned.')
    report, certificates = analyze(sample)
    report['sensitivity'], more = sensitivity(sample, prefixes)
    require(len(more) == 24, 'incomplete sensitivity audit')
    credits = compare_credits([report, *report['sensitivity']], *credit_inputs())
    audit(certificates + more, credits)
    print(len(credits), 'conditional constant-credit intervals across six settlements')
    require(all(w[k]['creditCheck'] != 'Mismatch' for r in [report, *report['sensitivity']]
                for w in r['windows'] for k in ('before', 'through')), 'credit mismatch')
    for r in report['sensitivity']:
        covered = sum(w[k]['conditionalBoundsE6'] is not None
                      for w in r['windows'] for k in ('before', 'through'))
        print(r['lookbackMs'], 'ms,', covered, 'of 12 conditional majority certificates')
    windows = report['windows']
    require(len(certificates) == 12, 'missing conditional certificates')
    if opts.json:
        opts.json.write_text(json.dumps(report, indent=2) + '\n')
    for w in windows:
        print(w['height'], w['reports'], 'reports, observed range E6', w['observedRangeE6'])
        for key in ('before', 'through'):
            observation = w[key]
            share = 100 * observation['representedStake'] / report['proxyTotalStake']
            result = observation['conditionalBoundsE6'] or 'no strict majority'
            print(f'    {key} {share:.2f}% of later stake, conditional bounds E6 {result}')
    print(sum(map(len, sample['windows'])), 'blocks,', sum(w['reports'] for w in windows),
          'reports,', len(certificates), 'conditional certificates. Actual funding oracle Unknown for all 6.')


if __name__ == '__main__':
    main()
