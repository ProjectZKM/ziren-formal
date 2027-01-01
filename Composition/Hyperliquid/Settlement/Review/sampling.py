"""Reproduce the single-account BTC liquidation sample independently of PnL."""
from collections import defaultdict
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from cohort import load, Q, require, units
from collect_cohort import VAULT

PIN = '75fc34bdde867d19c48505848a50e488a2c0d56f4b85356af62c14cf1bdb0743'
CONTROL = '0x4c2a06d2a932620e4da3044a409654013f001eb8443580e0eff2b22568363bf8'


def read(path):
    with gzip.open(path) as f:
        return json.load(f)


def peers(cache):
    result = {}
    for path in sorted(cache.glob('vault-6-*.json.gz')):
        for f in read(path):
            if f['coin'] == 'BTC' and f.get('liquidation') and f['dir'].startswith('Liquidated Isolated '):
                require(f['liquidation']['method'] == 'backstop' and
                        result.setdefault(f['hash'], f) == f, 'ambiguous vault leg')
    require(len(result) == 179, 'candidate coverage')
    return result


def select(peer, rows):
    """Preserve the fill API order within a timestamp. Tids are identities."""
    owner = peer['liquidation']['liquidatedUser']
    side = peer['dir'].split()[-1]
    sign = 1 if side == 'Long' else -1
    keys = ('coin', 'hash', 'tid', 'time', 'px', 'sz', 'liquidation', 'dir')
    matches = [i for i, f in enumerate(rows) if all(f.get(k) == peer[k] for k in keys)
               and {f['side'], peer['side']} == {'A', 'B'}]
    if len(matches) != 1:
        return 'counterfill'
    tail = rows[:matches[0]+1]
    start = [i for i, f in enumerate(tail) if Q(f['startPosition']) == 0]
    if not start:
        return 'no flat entry'
    legs = tail[start[-1]:]
    if len({f['tid'] for f in legs}) != len(legs) or any(
            a['time'] > b['time'] for a, b in zip(legs, legs[1:])):
        return 'ordering'
    pos, closing = 0, False
    for f in legs:
        require(f['coin'] == 'BTC' and f['feeToken'] == 'USDC'
                and f['side'] in ('B', 'A') and Q(f['sz']) > 0, 'market')
        if sign * Q(f['startPosition']) != pos:
            return 'start position'
        qty = sign * Q(f['sz']) * (1 if f['side'] == 'B' else -1)
        if closing and qty > 0:
            return 'reopened'
        closing = qty < 0
        pos += qty
        if pos < 0:
            return 'flip'
    if pos:
        return 'residual'
    if any(f.get('liquidation') and f['liquidation']['liquidatedUser'] != owner for f in legs):
        return 'other liquidated account'
    return legs


def project(peer, legs):
    side = peer['dir'].split()[-1]
    result = dict(accountDigest=sha256(peer['liquidation']['liquidatedUser'].encode()).hexdigest(),
                  tx=peer['hash'], side=side, time=peer['time'], trades=[], observed=[],
                  vault=[peer[k] for k in ('time', 'tid', 'sz', 'px')])
    for f in legs:
        opening = f['dir'] == 'Open ' + side
        require((f['side'] == 'B') == (opening == (side == 'Long')), 'fill direction')
        role = 'open' if opening else f.get('liquidation', {}).get('method', 'ordinary')
        result['trades'].append([f['time'], f['tid'], role, f['startPosition'], f['sz'], f['px']])
        if not opening:
            result['observed'].append(f['closedPnl'])
    return result


def rebuild(cache, at):
    prior = load()
    old = {c['tx']: c for c in prior['positions']}
    excluded, additional, common = defaultdict(list), [], set()
    for tx, peer in sorted(peers(cache).items()):
        legs = select(peer, read(cache / f'fill-{tx}.json.gz'))
        if isinstance(legs, str):
            excluded[legs].append(tx)
            continue
        c = project(peer, legs)
        if tx in old:
            require(all(old[tx][k] == v for k, v in c.items()), 'changed prior projection')
            common.add(tx)
            continue
        b = at(c['time'], [tx])
        [action] = b['rows']
        a = action['action']
        require({k: b[k] for k in ('time', 'height', 'hash', 'count')} in prior['blocks']
                and b['time'] == c['time'] and action['hash'] == tx and action['error'] is None
                and a['type'] == 'liquidate' and a['defaultLiquidator'] == VAULT
                and a['user'] == peer['liquidation']['liquidatedUser'], 'unbound action')
        c.update(index=action['position'], mode=a['request'])
        additional.append(c)
    return dict(excluded=excluded, additions=additional, removed=sorted(old.keys()-common))


def selected():
    raw = (HERE / 'sample.json').read_bytes()
    require(sha256(raw).hexdigest() == PIN, 'sample changed')
    data = json.loads(raw)
    prior = load()
    old = {c['tx']: c for c in prior['positions']}
    excluded = [tx for group in data['excluded'].values() for tx in group]
    require(len(set(excluded)) == len(excluded) == 31 and
            sorted(old.keys() & set(excluded)) == data['removed'], 'exclusion inventory')
    cases = [old[t] for t in old.keys()-set(excluded)] + data['additions']
    require(len(cases) == len({c['accountDigest'] for c in cases}) == 148 and
            len({c['tx'] for c in cases} | set(excluded)) == 179, 'duplicate position')
    blocks = {b['time']: b for b in prior['blocks']}
    require(len({(c['time'], c['index']) for c in cases}) == 148, 'duplicate action')
    for c in cases:
        require(0 <= c['index'] < blocks[c['time']]['count'] and
                c['mode'] == {'Isolated': {'asset': 0}}, 'wrong isolated action')
    return sorted(cases, key=lambda c: c['tx'])


def focus():
    raw = (HERE / 'selection.json').read_bytes()
    require(sha256(raw).hexdigest() == '51742a968417a47ffa56a028aabc2a403b89f71eef5515895ea5de80594ac1c6',
            'changed control or case selection')
    plan = json.loads(raw)
    require(plan['control'] == CONTROL and CONTROL not in plan['selected'], 'control in focus set')
    return plan['selected']
