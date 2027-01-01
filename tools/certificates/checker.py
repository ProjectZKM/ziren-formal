"""Check the restricted CPC reference format with a separate Ethos process.

No solver bindings are imported. The original query supplies all global
assumptions. Only local assumptions discharged by scope may be added.
"""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from bootstrap import require


def expressions(text):
    """Small S-expression reader for this closed corpus, excluding comments and quoted symbols."""
    stack = [[]]
    for token in re.findall(r'[()]|[^()\s]+', text):
        if token == '(':
            stack.append([])
        elif token == ')':
            require(len(stack) > 1, 'unmatched close')
            node = stack.pop()
            stack[-1].append(node)
        else:
            require(re.fullmatch(r'[A-Za-z0-9_@=/:+*<>-]+|"[A-Za-z]+"', token), 'unsupported token')
            stack[-1].append(token)
    require(len(stack) == 1, 'incomplete expression')
    return stack[0]


def emit(term):
    if isinstance(term, str):
        return term
    return '(' + ' '.join(map(emit, term)) + ')'


def matches(term, expected, aliases):
    """Match a source assertion after expanding CPC sharing, with no logical rewriting."""
    if isinstance(term, str):
        if term in aliases:
            return matches(aliases[term], expected, aliases)
        return term == expected
    return (isinstance(expected, list) and len(term) == len(expected)
            and all(matches(x, y, aliases) for x, y in zip(term, expected)))


def bind(query, proof):
    commands = expressions(query.decode('ascii'))
    require(commands[0] == ['set-logic', 'QF_LIA'] and commands[-1][0] == 'assert', 'logic or property')
    definitions, assertions = [], []
    for cmd in commands[1:]:
        if cmd[0] == 'assert':
            assertions.append(cmd[1])
        elif cmd[0] == 'define-fun':
            definitions.append(cmd[1])
        else:
            require(cmd[0] == 'declare-const', 'unsupported query command')

    # The cvc5 API returns one parenthesized list with one command per line.
    lines = proof.decode('ascii').splitlines()
    require(len(lines) > 2 and lines[0] == '(' and lines[-1] == ')', 'missing CPC envelope')
    checked, aliases = [], {}
    assumed = bound = depth = steps = 0
    for line in lines[1:-1]:
        expr, = expressions(line)
        require(isinstance(expr, list) and len(expr) > 2, 'malformed command')
        op, label = expr[:2]
        if op == 'define':
            require(len(expr) == 4 and expr[2] == [] and re.fullmatch('@t[0-9]+', label)
                    and label not in aliases and not assumed, 'invalid term alias')
            aliases[label] = expr[3]
        else:
            require(re.fullmatch('@p[0-9]+', label), 'invalid proof label')
            if op == 'assume':
                require(not bound and assumed < len(assertions) and len(expr) == 3 and
                        matches(expr[2], assertions[assumed], aliases), 'wrong or extra global assumption')
                assumed += 1
            elif bound < len(definitions):
                # In reference mode cvc5 prints "f = its body" as a reflexive
                # equality. Ethos ho reference mode instead binds f (including a
                # function's formal parameters) by that exact defining equality.
                require(assumed == len(assertions), 'missing source assumption')
                name = definitions[bound]
                rhs = expr[2][2] if isinstance(expr[2], list) and len(expr[2]) == 3 else None
                require(expr == ['step', label, ['=', name, rhs], ':rule', 'refl', ':args', [rhs]],
                        'invalid definition reflection')
                line = emit(['assume', label, expr[2]])
                bound += 1
            elif op == 'assume-push':
                require(len(expr) == 3, 'invalid local assumption')
                depth += 1
            else:
                require(op in {'step', 'step-pop'} and expr.count(':rule') == 1, 'unsupported command')
                rule = expr[expr.index(':rule') + 1]
                require(rule not in {'trust', 'sorry', 'hole', 'admit', 'unsupported'}, 'unchecked rule')
                if op == 'step-pop':
                    require(depth and rule == 'scope', 'invalid assumption discharge')
                    depth -= 1
                steps += 1
        checked.append(line)
    require(assumed == len(assertions) and bound == len(definitions), 'incomplete source correspondence')
    require(steps and depth == 0 and expr[0] == 'step' and expr[2] == 'false', 'missing root refutation')
    return ('\n'.join(checked) + '\n').encode(), {
        'assertions': assumed, 'definitions': bound, 'steps': steps,
        'disagreement': emit(assertions[-1]), 'conclusion': 'false',
    }


class EthosError(ValueError):
    pass


def verify(tools, expected, query, proof):
    require(query == expected, 'query bytes do not match source')
    checked, record = bind(query, proof)
    ethos, signature = tools
    with TemporaryDirectory() as tmp:
        ref, script = Path(tmp) / 'reference.smt2', Path(tmp) / 'proof.cpc'
        # One check-sat delimits the exact original declaration/assertion prefix.
        ref.write_bytes(query + b'(check-sat)\n')
        script.write_bytes(checked)
        run = subprocess.run([ethos, f'--include={signature}', '--reference-define-fun=ho',
                              f'--reference={ref}', '--require-proof-of-false', script],
                             capture_output=True, timeout=30)
    if run.returncode or run.stdout.strip() != b'correct' or run.stderr:
        raise EthosError(f'Ethos rejected proof ({run.returncode}) '
                         f'{(run.stdout + run.stderr)[:1000].decode(errors="replace")}')
    return dict(record, query_sha256=sha256(query).hexdigest(), proof_sha256=sha256(proof).hexdigest(),
                checked_sha256=sha256(checked).hexdigest(), verdict='correct')
