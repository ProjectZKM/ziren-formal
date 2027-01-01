"""Offline BTC liquidation and funding comparison for one isolated HyperCore position."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from capture import HERE, require

ROOT = HERE.parents[2]
HOUR = 3_600_000
PRICE = 1_000_000
LOTS = 100_000
PINS = {
    HERE/'mainnet.json': '5de5978a19fb3a5424a48ca187997c1da9141d3e0784bae7165927c67dcd5066',
    ROOT/'Projects/Hyperliquid/rules.json': 'bdfa463853d03eeab7b39ae6c22568128bac5d310b51e5bc2637bc9ce179a7e7',
    ROOT/'Projects/Hyperliquid/Margin/btc.json': 'c1539cbfa771b70206695a40934088e6f7888f9d4d3dc611f3aa8f5c7329ef29',
}


def fixture():
    for path, digest in PINS.items():
        require(sha256(path.read_bytes()).hexdigest() == digest, f'changed evidence or rules: {path}')
    return json.loads((HERE/'mainnet.json').read_bytes())


def units(text, digits=6):
    require(isinstance(text, str) and re.fullmatch(r'-?[0-9]+(?:\.[0-9]+)?', text), 'non-decimal')
    value = Fraction(text) * 10**digits
    require(value.denominator == 1, 'precision loss')
    return value.numerator


def valid_id(value, n=64):
    return isinstance(value, str) and re.fullmatch('0x[0-9a-f]{' + str(n) + '}', value)


def candidate(window, boundary):
    """The last published BTC report strictly before the funding block, with no ledger input."""
    require(len(window) >= 2 and window[-2]['time'] < boundary <= window[-1]['time'],
            'unbracketed hour')
    for a, b in zip(window, window[1:]):
        require(a['height']+1 == b['height'] and a['time'] < b['time'], 'noncontiguous block window')
    seen = set()
    for i, block in enumerate(window):
        require(valid_id(block['hash']) and 0 <= block['count'], 'block metadata')
        slots = set()
        for j, tx, sender, px in block['quotes']:
            require(0 <= j < block['count'] and valid_id(tx) and valid_id(sender, 40)
                    and tx not in seen and (not slots or j > max(slots)) and units(px) > 0,
                    'invalid validator report')
            seen.add(tx)
            slots.add(j)
        for j, tx, pair in block['globalActions']:
            require(0 <= j < block['count'] and valid_id(tx) and j not in slots and tx not in seen
                    and len(pair) == 2 and all(units(x) > 0 for x in pair), 'global price pair')
            seen.add(tx)
            slots.add(j)
        if 0 < i < len(window)-1:
            require(not block['quotes'], 'a newer report was skipped')
    return window[0]['quotes'][-1] if window[0]['quotes'] else None


def history(periods, size, opened, market, guards):
    boundaries = range((opened['time']//HOUR+1)*HOUR, market['time'], HOUR)
    require(len(periods) == len(boundaries) == 14, 'incomplete funding history')
    previous = opened['height']
    results = []
    for h, boundary in zip(periods, boundaries, strict=True):
        blocks = h['blocks']
        quote = candidate(blocks, boundary)
        target = blocks[-1]
        t = h['time']
        require(previous < blocks[0]['height'] <= target['height'] < market['height']
                and target['time'] == t and boundary <= t < boundary + HOUR, 'wrong funding anchor')
        previous = target['height']
        rate = units(h['rate'], 18)
        require(rate > 0, 'positive-rate bound requires a positive rate')
        obs = h['observed']
        require(units(obs['szi'], 5) == size and units(obs['fundingRate'], 18) == rate,
                'ledger size or rate differs')
        observed = units(obs['usdc'])
        require(observed <= 0, 'funding direction')
        result = dict(height=target['height'], time=t, rate=h['rate'], cashE6=observed,
                      settlementOracle='Unknown', comparison='Unknown')
        if quote:
            px = units(quote[3])
            expected = int(Fraction(-size * px * rate, LOTS * 10**18))
            guards.append(f'Funding.payment .towardZero {size} {px} {rate} = ({expected})')
            result.update(sourceHeight=blocks[0]['height'], sourceTx=quote[1], report=quote[3],
                          candidateE6=expected, differenceE6=expected-observed,
                          comparison='Matched' if expected == observed else 'Differs')
        results.append(result)
    return results


def replay(data):
    require(data['network'] == 'HyperCore mainnet' and data['market'] == 'BTC', 'wrong market')
    actions = data['actions']
    require([x['type'] for x in actions] == ['order', 'SetGlobalAction', 'liquidate'], 'action order')
    opened, market, transfer = actions
    require(transfer['request'] == {'Isolated': {'asset': 0}}, 'not an isolated BTC liquidation')
    for a in actions:
        require(valid_id(a['tx']) and valid_id(a['hash']) and 0 <= a['index'] < a['count'], 'action identity')
    require(len({a['tx'] for a in actions}) == 3 and all(
        l['height'] < r['height'] and l['time'] < r['time'] for l, r in zip(actions, actions[1:])),
        'transaction chronology')
    fills = data['fills']
    require(len(fills) == 16 and len({x['tid'] for x in fills}) == 16, 'missing or duplicated trade')
    total = units(opened['order']['s'], 5)
    limit = units(opened['order']['p'])
    require(total > 0 and limit > 0, 'buy order')
    guards = []
    funding = history(data['funding'], total, opened, market, guards)

    # Opening and book fills supply executions. startPosition and closedPnl
    # remain observations, including when checking the final backstop fill.
    size = basis = outflow = fees = opening_fees = reported_pnl = 0
    quantities = []
    for i, fill in enumerate(fills):
        action = opened if i < 11 else market if i < 15 else transfer
        qty, px, fee = units(fill['sz'], 5), units(fill['px']), units(fill['fee'])
        require(fill['hash'] == action['tx'] and fill['time'] == action['time']
                and qty > 0 and px > 0 and fee >= 0 and fill['side'] == ('B' if i < 11 else 'A'),
                f'fill identity {i}')
        require(units(fill['startPosition'], 5) == size, f'pre-fill position {i}')
        if quantities:
            guards.append(f'({quantities} : List Int).sum = {size}')
        pnl = units(fill['closedPnl'])
        reported_pnl += pnl
        fees += fee
        quantities.append(qty if i < 11 else -qty)
        if i < 11:
            require(px <= limit and pnl == 0 and 'liquidation' not in fill
                    and fill['dir'] == 'Open Long', f'opening leg {i}')
            basis += qty*px
            opening_fees += fee
            size += qty
            if i == 10:
                require(size == total, 'order not fully filled')
                # Competing PnL conventions. Neither estimate uses the reported PnL.
                whole_price = (basis // (total*PRICE))*PRICE
        else:
            kind = fill['liquidation']
            require(kind['method'] == ('market' if i < 15 else 'backstop') and
                    fill['dir'] == ('Close Long' if i < 15 else 'Liquidated Isolated Long'),
                    f'execution route {i}')
            require(size >= qty and qty*(px-whole_price) == pnl*LOTS, f'whole-dollar PnL {i}')
            guards.append(f'Liquidation.pnl ⟨{qty}, {whole_price}, 0⟩ {px} = ({pnl})')
            outflow += qty*px
            size -= qty
    require(size == 0, 'expected a full close')
    peer, last = data['counterparty'], fills[-1]
    require(peer['side'] == 'B' and peer['dir'] == last['dir'] and units(peer['fee']) == 0
            and units(peer['closedPnl']) == units(peer['startPosition'], 5) == 0
            and all(peer[k] == last[k] for k in ('tid', 'oid', 'px', 'sz', 'time', 'hash', 'liquidation')),
            'counterparty disagreement')
    mark = units(peer['liquidation']['markPx'])
    require(mark > 0 and all(units(f['liquidation']['markPx']) == mark for f in fills[11:])
            and units(market['pxs'][1]) == mark, 'mark observations disagree')
    # The 20% rule is conditional on first liquidation, no active cooldown
    # and full execution of the market slice. Rounding down to lots is explicit.
    require(100_000*PRICE*LOTS < total*mark <= 150_000_000*PRICE*LOTS, 'outside replay tier')
    tranche = total//5
    remainder = total-tranche
    require(-sum(quantities[11:15]) == tranche and -quantities[-1] == remainder, 'market slice or residual')
    ledger = data['ledger']
    event = ledger['delta']
    require(ledger['time'] == transfer['time'] and ledger['hash'] == transfer['tx']
            and event['type'] == 'liquidation' and event['leverageType'] == 'Isolated',
            'liquidation ledger identity')
    position, = event['liquidatedPositions']
    require(position['coin'] == 'BTC' and units(position['szi'], 5) == remainder
            and units(event['liquidatedNtlPos'])*LOTS == remainder*mark, 'residual or marked notional')
    equity = units(event['accountValue'])
    maintenance = Fraction(remainder*mark, 80*LOTS)
    # Given positive rates, missing historical oracles cannot *increase* the
    # long's cash. No ledger funding amounts enter the pre-market scenario.
    bound = Fraction(basis, 40*LOTS) - opening_fees + Fraction(total*mark-basis, LOTS)
    pre_mm = Fraction(total*mark, 80*LOTS)
    eligibility = equity*3 < 2*maintenance
    guards.extend([
        f'({quantities} : List Int).sum = 0',
        f'Margin.maintenance {total} {mark} = {pre_mm.numerator} / {pre_mm.denominator}',
        f'Margin.maintenance {remainder} {mark} = {maintenance.numerator} / {maintenance.denominator}',
        f'Margin.maxLeverage (Margin.notional {total} {mark}) = 40',
        f'Margin.initial {total} {mark} 40 = some ({total*mark} / {40*LOTS})',
        f'(if Margin.notional {total} {mark} > {100_000*LOTS*PRICE} '
        f'then ({total} : Nat) / 5 else {total}) = {tranche}',
        f'({total} : Nat) - {tranche} = {remainder}',
        f'({remainder} : Nat) * {mark} = {units(event["liquidatedNtlPos"])} * {LOTS}',
        f'(({basis} : Rat) / {40*LOTS} - {opening_fees} + ({total*mark} - {basis}) / {LOTS}) '
        f'= {bound.numerator} / {bound.denominator}',
        f'Liquidation.liquidatable ⟨{total}, {mark}, ({bound.numerator}) / {bound.denominator}⟩ '
        f'{mark} (Margin.maintenance {total} {mark}) = {str(bound < pre_mm).lower()}',
        f'Liquidation.backstopEligible ⟨{remainder}, {mark}, ({equity})⟩ '
        f'{mark} (Margin.maintenance {remainder} {mark}) true = {str(eligibility).lower()}',
        f'Liquidation.backstopEligible ⟨{remainder}, {mark}, ({equity})⟩ '
        f'{mark} (Margin.maintenance {remainder} {mark}) false = false',
    ])
    exact = Fraction(outflow-basis, LOTS)
    require(exact.denominator == 1, 'sample PnL scale')
    report = dict(
        firstHeight=opened['height'], marketHeight=market['height'], lastHeight=transfer['height'],
        initialSnapshot='Unknown', chosenLeverage='Unknown', originalTrigger='Unknown',
        finalAccountBalance='Unknown', funding=funding, observedFundingE6=sum(x['cashE6'] for x in funding),
        fillPrefixes='Matched', openedLots=total, marketLots=tranche, backstopLots=remainder, finalLots=size,
        markE6=mark, executionE6=units(peer['px']), feesE6=fees, reportedPnlE6=reported_pnl,
        fullPrecisionPnlE6=int(exact), pnlDifferenceE6=int(exact)-reported_pnl,
        wholeDollarEntryE6=whole_price, wholeDollarPnl='Matched', backstopTransfer='Matched',
        conditionalPreEquityUpperE6=str(bound), conditionalMarketBreach=bound < pre_mm,
        observedAccountValueE6=equity, residualMaintenanceE6=str(maintenance),
        conditionalBackstop='Matched' if eligibility else 'Differs')
    return report, guards


def lean(guards):
    """Compile the three existing models from source and reduce the finite cases in the kernel."""
    modules = ['Funding', 'Liquidation', 'Margin']
    imports = [f'Projects.Hyperliquid.{name}.Model' for name in modules]
    with TemporaryDirectory() as directory:
        temp = Path(directory)
        env = dict(os.environ, LEAN_PATH=directory)
        for module in imports:
            stem = Path(*module.split('.'))
            output = (temp/stem).with_suffix('.olean')
            output.parent.mkdir(parents=True)
            subprocess.run(['lean', '-o', output, stem.with_suffix('.lean')], cwd=ROOT, check=True, env=env)
        path = temp/'History.lean'
        body = [f'import {m}' for m in imports] + ['open Hyperliquid', 'set_option maxRecDepth 2048']
        body.extend(f'example : {g} := by decide +kernel' for g in guards)
        path.write_text('\n'.join(body)+'\n')
        subprocess.run(['lean', path], cwd=ROOT, env=env, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    report, cases = replay(fixture())
    lean(cases)
    from grid_check import check
    check()
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(f"PASS {len(cases)} kernel reductions, 16 fills and 14 funding boundaries")
        print("Unknown settlement oracles. Individual report scenarios follow in micro-USDC.")
        print("Height       Candidate   Ledger   Difference")
        for h in report['funding']:
            print(h['height'], h.get('candidateE6'), h['cashE6'], h.get('differenceE6'))
        print(json.dumps({k: v for k, v in report.items() if k != 'funding'}, indent=2))
