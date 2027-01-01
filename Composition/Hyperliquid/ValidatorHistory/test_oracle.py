"""Offline controls for the collector, the historical join and the median inequalities."""

from copy import deepcopy
from itertools import product
import json
import unittest

from collect import HERE, ORACLE, extract
from check import analyze, compare_credits, credit_inputs, interval, price_e6, scenario, sensitivity, validate


class Controls(unittest.TestCase):
    def test_cutoffs(self):
        self.assertIsNone(interval([(1, 5)], 10))
        self.assertEqual(interval([(1, 5), (3, 5)], 10), [1, 3])
        self.assertEqual(interval([(1, 3), (2, 6)], 10), [2, 2])
        # Enumerate every price for one missing voter and every tie choice.
        for a, b, gap in product(range(1, 5), repeat=3):
            total = a + b + gap
            feasible = set()
            for extra in range(1, 6):
                rows = [(2, a), (4, b), (extra, gap)]
                for px in range(1, 6):
                    if 2 * sum(w for x, w in rows if x < px) <= total and \
                            2 * sum(w for x, w in rows if x > px) <= total:
                        feasible.add(px)
            result = interval(rows[:2], total)
            self.assertEqual([min(feasible), max(feasible)], result or [1, 5])

    def test_latest(self):
        rows = [[0, 0, '', 1, [[0, '', v, px]]] for v, px in
                [('stale', '3'), ('a', '1'), ('b', '1'), ('a', '2'), ('unlisted', '4'), ('a', '5')]]
        weights = {'a': 6, 'b': 2, 'stale': 2}
        for include, expected in [(False, 2), (True, 5)]:
            _, result = scenario(rows, weights, include)
            self.assertEqual(result['representedStake'], 8)
            self.assertEqual(result['outsideRoster'], 1)
            self.assertEqual(result['conditionalBoundsE6'], [expected * 10**6] * 2)

    def test_extraction(self):
        tx = {'block': 1, 'time': 2, 'hash': 'h', 'user': 'a', 'error': None,
              'action': {'type': ORACLE, 'oraclePxs': [['ETH', '1'], ['BTC', '2']]}}
        block = {'height': 1, 'blockTime': 2, 'hash': 'b', 'numTxs': 1, 'txs': [tx]}
        self.assertEqual(extract({'blockDetails': block}, 1)[4], [[0, 'h', 'a', '2']])
        for changed in [dict(block, numTxs=2), dict(block, height=0),
                        dict(block, txs=[dict(tx, error='failed')]),
                        dict(block, txs=[dict(tx, time=4)])]:
            with self.assertRaises(ValueError):
                extract({'blockDetails': changed}, 1)
        tx['action']['oraclePxs'].append(['BTC', '3'])
        with self.assertRaises(ValueError):
            extract({'blockDetails': block}, 1)
        for px in (0, '0', '-1', '1.0000001', '1e5'):
            with self.assertRaises(ValueError):
                price_e6(px)

    def test_observations(self):
        sample = json.loads((HERE / 'sample.json').read_text())
        report, proofs = analyze(sample)
        self.assertEqual(sum(map(len, sample['windows'])), 267)
        self.assertEqual([w['reports'] for w in report['windows']], [18, 19, 19, 20, 20, 20])
        self.assertEqual(report['matchedPriorReports'], 25)
        self.assertTrue(all(w['settlementOracle'] == 'Unknown' for w in report['windows']))
        self.assertEqual(len(proofs), 12)
        for known, stake, bounds in proofs:
            self.assertIsNone(bounds)
            self.assertLess(2 * sum(weight for _, weight in known), stake)

    def test_longer_scenarios(self):
        sample = json.loads((HERE / 'sample.json').read_text())
        prefixes = json.loads((HERE / 'prefixes.json').read_text())
        results, checks = sensitivity(sample, prefixes)
        self.assertEqual(len(checks), 24)
        self.assertEqual([r['lookbackMs'] for r in results], [5000, 8000])
        for known, cap, bounds in checks:
            if not bounds:
                self.assertLessEqual(sum(w for _, w in known) * 2, cap)
                continue
            lo, hi = bounds
            supporting = min(sum(w for x, w in known if x >= lo),
                             sum(w for x, w in known if x <= hi))
            self.assertEqual(supporting * 2, cap + 1)
        for report in results:
            for row in report['windows']:
                self.assertEqual(row['settlementOracle'], 'Unknown')
        for mutated in (prefixes[:-1], [prefixes[0][1:]] + prefixes[1:],
                        [prefixes[0][:-1]] + prefixes[1:]):
            with self.assertRaises(ValueError):
                sensitivity(sample, mutated)

    def test_independent_credits(self):
        sample = json.loads((HERE / 'sample.json').read_text())
        report, _ = analyze(sample)
        extended, _ = sensitivity(sample, json.loads((HERE / 'prefixes.json').read_text()))
        account, rates = credit_inputs()
        self.assertEqual(compare_credits([report], account, rates), [])
        self.assertTrue(all(w['before']['creditCheck'] == 'Unknown' for w in report['windows']))
        expected = compare_credits(extended, account, rates)
        self.assertEqual(len(expected), 24)
        for r in extended:
            for key in ('before', 'through'):
                self.assertEqual([w[key]['expectedCreditE6'] for w in r['windows']],
                                 [277, 187, 277, 276, 276, 276])
                self.assertTrue(all(w[key]['creditCheck'] == 'ConditionalMatch' for w in r['windows']))
        account['hours'][0]['observed']['usdc'] = '0.000276'
        self.assertEqual(compare_credits(extended, account, rates), expected)
        self.assertEqual(extended[0]['windows'][0]['before']['creditCheck'], 'Mismatch')
        with self.assertRaises(ValueError):
            compare_credits(extended, account, [])
        account['fills'].pop()
        with self.assertRaises(ValueError):
            compare_credits(extended, account, rates)

    def test_window(self):
        sample = json.loads((HERE / 'sample.json').read_text())
        validate(sample)
        for change in ['gap', 'drop', 'stake', 'duplicate', 'anchor', 'tx', 'join']:
            mutated = deepcopy(sample)
            blocks = mutated['windows'][0]
            if change == 'gap':
                blocks.pop(2)
            elif change == 'drop':
                blocks.pop(0)
            elif change == 'stake':
                mutated['active'][0][1] = 0
            elif change == 'duplicate':
                mutated['active'].append(mutated['active'][0])
            elif change == 'anchor':
                blocks[-1][2] = '0x' + '1' * 64
            elif change == 'tx':
                blocks[-1][4][0][0] = blocks[-1][3]
            else:
                earlier = json.loads((HERE.parent / 'mainnet.json').read_text())['hours'][0]
                tx = earlier['updates'][0]['hash']
                next(q for row in blocks for q in row[-1] if q[1] == tx)[3] = '1'
            with self.subTest(change=change), self.assertRaises(ValueError):
                validate(mutated)


if __name__ == '__main__':
    unittest.main()
