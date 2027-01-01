"""Emit a raw cvc5 CPC proof on stdout. This process cannot report validation."""

from importlib.metadata import version
import sys

import cvc5

from bootstrap import LOCK, require


def produce(text):
    require(version('cvc5') == LOCK['cvc5']['version'], 'cvc5 wheel version')
    solver = cvc5.Solver()
    solver.setOption('tlimit-per', '15000')
    solver.setOption('produce-proofs', 'true')
    solver.setOption('proof-format-mode', 'cpc')
    solver.setOption('proof-allow-trust', 'false')
    solver.setOption('proof-print-reference', 'true')
    parser = cvc5.InputParser(solver)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, text, 'query')
    while not (cmd := parser.nextCommand()).isNull():
        require(cmd.getCommandName() in {'declare-fun', 'declare-const', 'define-fun', 'set-logic', 'assert'},
                'unsupported SMT command')
        reply = cmd.invoke(solver, parser.getSymbolManager())
        require(reply.strip() in ('', 'success'), reply)
    require(solver.checkSat().isUnsat(), 'no refutation')
    proof, = solver.getProof()
    return solver.proofToString(proof, cvc5.ProofFormat.CPC)


if __name__ == '__main__':
    sys.stdout.buffer.write(produce(sys.stdin.buffer.read().decode('utf-8')))
