"""Supply CPC derivations for the unary Boolean connectives removed by cvc5."""

from itertools import count
import re

from bootstrap import require
from checker import bind, emit, expressions, matches


def collapse(term):
    if isinstance(term, str):
        return term
    if len(term) == 2 and term[0] in ('and', 'or'):
        return collapse(term[1])
    return [collapse(child) for child in term]


def link(query, raw):
    """Preserve the reference text and derive the solver's simplified definition.

    Only nullary definitions with singleton and/or inside Boolean conjunction
    or disjunction trees are supported. All extra steps are checked by Ethos.
    """
    commands = expressions(query.decode('ascii'))
    definitions = [x for x in commands if x[0] == 'define-fun']
    changes = {x[1]: x[4] for x in definitions if not x[2] and collapse(x[4]) != x[4]}
    if not changes:
        return raw, 0
    # Check the raw envelope, exact assertion order and unmodified definition
    # reflections before replacing any references or adding inference steps.
    bind(query, raw)
    lines = raw.decode('ascii').splitlines()
    labels = count(1 + max(int(i) for i in re.findall(rb'@p([0-9]+)', raw)))
    extra = []

    def fresh():
        return f'@p{next(labels)}'

    def prove(source, target):
        if source == target:
            rule = [':rule', 'refl', ':args', [source]]
        elif source[0] in ('and', 'or') and source[1:] == [target]:
            rule = [':rule', 'aci_norm', ':args', [['=', source, target]]]
        else:
            require(source[0] in ('and', 'or') and source[0] == target[0],
                    'unsupported context around singleton')
            premises = [prove(x, y) for x, y in zip(source[1:], target[1:], strict=True)]
            rule = [':rule', 'nary_cong', ':premises', premises, ':args', [source]]
        label = fresh()
        extra.append(emit(['step', label, *rule]))
        return label

    aliases = {}
    pos = 1
    while lines[pos].startswith('(define '):
        term, = expressions(lines[pos])
        aliases[term[1]] = term[3]
        pos += 1
    pos += sum(x[0] == 'assert' for x in commands)
    for _, name, _, _, _ in definitions:
        current, = expressions(lines[pos])
        require(current[2][1] == name, 'incorrect definition order')
        if name in changes:
            original = changes[name]
            target = collapse(original)
            require(matches(current[2][2], target, aliases), 'definition differs beyond singleton elimination')
            # The standard adapter maps this reflection to a reference assumption.
            # Ethos accepts it only if it equals the original source definition.
            label = fresh()
            lines[pos] = emit(['step', label, ['=', name, original], ':rule', 'refl', ':args', [original]])
            equality = prove(original, target)
            extra.append(emit(['step', current[1], current[2], ':rule', 'trans',
                               ':premises', [label, equality]]))
        pos += 1
    lines[pos:pos] = extra
    return ('\n'.join(lines) + '\n').encode(), len(extra)
