"""Require failures on altered generated inputs, certificates and singleton derivations."""

import re

from bootstrap import require
from checker import EthosError, emit, expressions, verify


def controls(tools, queries, proofs, results):
    rejected = []

    def reject(name, key, candidate, message, *, external=False, changed_query=None):
        source = queries[key]
        try:
            verify(tools, source, source if changed_query is None else changed_query, candidate)
        except ValueError as error:
            require(isinstance(error, EthosError) == external and message in str(error),
                    f'unexpected rejection for {name}: {error}')
            rejected.append(name)
            return
        raise ValueError(f'accepted mutation: {name}')

    key = 'Funding/symbolic'
    proof = proofs[key]
    reject('source bytes', key, proof, 'query bytes', changed_query=queries[key] + b'\n')
    reject('proof substitution', key, proofs['Funding/samples'], 'wrong or extra global assumption')
    reject('missing proof', key, b'', 'missing CPC envelope')
    reject('forged property', key, re.sub(rb'\(assume @p1 [^\n]+', b'(assume @p1 false)', proof, count=1),
           'wrong or extra global assumption')
    reject('missing refutation', key, proof.replace(b' false :rule ', b' true :rule '),
           'missing root refutation')
    for rule in (b'trust', b'hole', b'unsupported'):
        reject(rule.decode(), key, proof.replace(b':rule arith_poly_norm ', b':rule ' + rule + b' ', 1),
               'unchecked rule')
    reject('unknown rule', key, proof.replace(b':rule arith_poly_norm ', b':rule badRule ', 1),
           'Could not find proof rule', external=True)

    # Substitute the definition of reference for actual in both reflected positions.
    refs = dict(re.findall(rb'\(= (actual|reference) (@t[0-9]+)\) :rule refl', proof))
    rhs = refs[b'actual']
    reflected = b'(= actual ' + rhs + b') :rule refl :args (' + rhs + b')'
    reject('wrong definition', key, proof.replace(reflected, reflected.replace(rhs, refs[b'reference']), 1),
           'not part of the referenced assertions', external=True)

    for name, row in results.items():
        if not row['link_steps']:
            continue
        lines = proofs[name].decode().splitlines()
        i = next(i for i, line in enumerate(lines) if ':rule aci_norm ' in line)
        step, = expressions(lines[i])
        step[-1][0][2] = 'false'
        lines[i] = emit(step)
        reject(f'{name} invalid singleton reduction', name, ('\n'.join(lines) + '\n').encode(),
               'aci_norm failed to check', external=True)
    return rejected
