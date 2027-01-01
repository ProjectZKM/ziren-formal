"""Reject malformed bindings and require real Ethos failures for invalid derivations."""

import re

from bootstrap import require
from checker import verify, EthosError


def reject_mutations(tools, queries, proofs):
    name = 'Hyperliquid/margin-normal'
    source, proof = queries[name], proofs[name]
    rejected = []

    def reject(case, candidate, message, *, query=source, external=False):
        try:
            verify(tools, source, query, candidate)
        except ValueError as error:
            require(isinstance(error, EthosError) == external and message in str(error),
                    f'unexpected rejection for {case}: {error}')
            rejected.append(case)
            return
        raise ValueError(f'accepted invalid certificate: {case}')

    reject('changed query', proof, 'query bytes', query=source.replace(b'40', b'41', 1))
    reject('swapped proof', proofs['Hyperliquid/funding-normal'], 'wrong or extra global assumption')
    reject('empty proof', b'', 'missing CPC envelope')
    reject('missing assertion', re.sub(rb'\(assume @p1 [^\n]+\n', b'', proof), 'wrong or extra global assumption')
    reject('forged assertion', re.sub(rb'\(assume @p2 [^\n]+', b'(assume @p2 false)', proof),
           'wrong or extra global assumption')
    reject('missing false', proof.replace(b' false :rule chain_m_resolution', b' true :rule chain_m_resolution'),
           'missing root refutation')
    reject('reference reset', b'(\n(reset)\n' + proof[2:], 'malformed command')
    for rule in (b'trust', b'hole', b'unsupported'):
        reject(rule.decode(), proof.replace(b':rule bool-double-not-elim', b':rule ' + rule, 1), 'unchecked rule')
    # Change both sides of the encoded definition reflection. Only the original
    # SMT-LIB reference supplied directly to Ethos still has the correct value.
    reject('wrong definition', proof.replace(b'15000000000000000000', b'15000000000000000001'),
           'not part of the referenced assertions', external=True)
    reject('unknown rule', proof.replace(b':rule bool-double-not-elim', b':rule noSuchRule', 1),
           'Could not find proof rule', external=True)
    reject('invalid inference', re.sub(rb'(\(step @p\d+) :rule refl ', rb'\1 false :rule refl ', proof, count=1),
           'Unexpected conclusion', external=True)
    return rejected
