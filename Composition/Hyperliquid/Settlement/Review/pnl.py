"""Reported gross closedPnl minus predicted amounts, in rational micro-USDC."""
import argparse
from collections import Counter
import json
from pathlib import Path

from sampling import CONTROL, HERE, Q, focus, rebuild, require, selected, units
from grid import predict
from kernel import PREFIX, audit

RULES = ('exact', 'dollars', 'grid', 'allocated')
MICRO = 10**6


def model(c):
    require(c['side'] in ('Long', 'Short'), 'direction')
    sign = 1 if c['side'] == 'Long' else -1
    opens, closes, expected, ids = [], [], [], set()
    lots = cost = initial = basis = last = 0
    for t, tid, role, start, sz, px in c['trades']:
        require(t >= last and type(tid) is int and tid > 0 and tid not in ids and units(start, 100000) == sign * lots,
                'order, identity or position')
        ids.add(tid)
        last = t
        n, p = units(sz, 100000), units(px, 10)
        require(n > 0 and p > 0, 'invalid price or size')
        if role == 'open':
            require(not closes, 'new opening after reduction')
            opens.append((n, p))
            lots += n
            cost += n*p
            initial, basis = lots, cost
            continue
        require(role in ('market', 'ordinary', 'backstop') and n <= lots and
                (role == 'backstop') == (n == lots), 'bad close')
        closes.append((n, p))
        share = cost * n // lots
        expected.append((sign * (n*p*initial - n*basis),
                         sign * n * (p - 10 * (basis // (10*initial))),
                         sign * n * (p - cost // lots), sign * (n*p - share)))
        lots -= n
        cost -= share
    require(opens and closes and not lots and not cost, 'incomplete position')
    t, tid, _, _, sz, px = c['trades'][-1]
    require(c['vault'] == [t, tid, sz, px] and c['time'] == t, 'counterfill')
    if all(x[2] != 'ordinary' for x in c['trades']):
        require(predict(c['trades'], c['side']) == [x[2] for x in expected], 'grid disagreement')
    return initial, opens, closes, expected


def score(c):
    initial, opens, closes, expected = model(c)
    require(len(c['observed']) == len(expected), 'missing close observation')
    book = [units(x, MICRO) for x in c['observed']]
    changes = {}
    for j, key in enumerate(RULES):
        delta = [a - Q(v[j], initial if j == 0 else 1) for v, a in zip(expected, book, strict=True)]
        bad = [i for i, x in enumerate(delta) if x]
        first = bad[0] if bad else None
        changes[key] = dict(total=str(sum(delta)), exact=len(delta)-len(bad),
                            first=first, firstTid=None if first is None else c['trades'][len(opens)+first][1],
                            delta=list(map(str, delta)))
    ok = tuple(changes[x]['first'] is None for x in RULES[:2])
    category = {(True, True): 'both', (False, True): 'dollars', (True, False): 'exact',
                (False, False): 'neither'}[ok]
    item = dict(tx=c['tx'], time=c['time'], side=c['side'], category=category, closes=len(closes),
                actualE6=book, changes=changes)
    claim = (f"example : Hyperliquid.Gross.replay {str(c['side']=='Long').lower()} {opens} {closes}"
             f" = some {expected} := by decide +kernel")
    return item, claim


def totals(ds):
    return {k: [len(v), str(sum(v))] for k, v in (
        ('lower', [x for x in ds if x < 0]), ('equal', [x for x in ds if x == 0]),
        ('higher', [x for x in ds if x > 0]))}


def stats(items):
    summary = {}
    for name in RULES:
        vs = [x['changes'][name] for x in items]
        summary[name] = dict(positions=totals([Q(v['total']) for v in vs]),
                             fills=totals([Q(d) for v in vs for d in v['delta']]),
                             matched=sum(v['first'] is None for v in vs))
    return summary


def run():
    items, claims = zip(*(score(c) for c in selected()))
    cats = Counter(i['category'] for i in items)
    require([i["tx"] for i in items if i["category"] == "neither"] == focus(), "selection drift")
    require(cats == dict(both=94, dollars=6, exact=1, neither=47), 'different sample')
    require([i['tx'] for i in items if i['category'] == 'exact'] == [CONTROL], 'control changed')
    groups = {k: stats([i for i in items if i['category'] == k]) for k in cats}
    return dict(unit='micro-USDC', sign='observed minus model', counts=cats, groups=groups,
                cases=items), claims


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--json', type=Path)
    parser.add_argument('--raw', type=Path, help='rebuild sample from original compressed fill pages')
    opts = parser.parse_args()
    if opts.raw:
        from collect_cohort import block
        require(rebuild(opts.raw, block) == json.loads((HERE / 'sample.json').read_bytes()), 'history changed')
    report, claims = run()
    audit(['Composition.Hyperliquid.Settlement.Grid', PREFIX+'Pnl'],
          ['Hyperliquid.Gross.'+k for k in ('append_fill', 'exact_long', 'opposite', 'carried_cost')],
          [*claims, *('example : Hyperliquid.Gross.replay true '+xs+' = none := by decide +kernel'
                      for xs in ('[] []', '[(1,1)] [(2,1)]', '[(1,2)] [(0,3)]', '[(2,3)] [(1,4)]'))])
    print(json.dumps(report['counts']))
    print(json.dumps(report['groups']['neither']))
    if opts.json:
        opts.json.write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
