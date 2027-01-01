"""Audit independent BTC oracle reports without using funding credits or positions."""

import argparse
from datetime import datetime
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


def validate(sample):
    """The first block brackets the lower time limit. Its quotes are excluded."""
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
        require(2 <= len(rows) <= 50 and rows[-1][:3] == [height, ms, block_hash], 'anchor')
        require(rows[-2][1] < ms // HOUR * HOUR <= ms, 'hour transition')
        require(rows[0][1] < ms - SPAN <= rows[1][1], 'lower time bracket')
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


def analyze(sample):
    reproduced = validate(sample)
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
        'asset': 'BTC', 'lookbackMs': SPAN, 'matchedPriorReports': reproduced,
        'proxyAsOf': sample['asOf'], 'proxyTotalStake': stake,
        'missingEvidence': ['historical stake and membership', 'eligibility and activation at funding'],
        'windows': results,
    }, certificates


def audit(certificates):
    names = {f'Hyperliquid.ValidatorHistory.{n}' for n in ('median_bounds', 'forced', 'possible')}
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
    if opts.sample:
        fresh = json.loads(opts.sample.read_bytes())
        require(fresh['windows'] == sample['windows'], 'public block projection changed')
        sample = fresh  # Live stake normally differs. Never replace the pinned observation.
    report, certificates = analyze(sample)
    audit(certificates)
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
