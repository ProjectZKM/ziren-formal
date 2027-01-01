"""Isolated QF_LIA workers. Each receives the same UTF-8 SMT-LIB declarations and assertions."""
import json
from importlib.metadata import version
import resource
import sys


def solve_z3(text, ms):
    import z3
    solver = z3.Solver()
    solver.set(timeout=ms)
    solver.from_string(text)
    result = solver.check()
    return str(result), lambda v: solver.model().eval(z3.Int(v), model_completion=True).as_long()


def solve_cvc5(text, ms):
    import cvc5
    solver = cvc5.Solver()
    solver.setOption("tlimit-per", str(ms))
    solver.setOption("produce-models", "true")
    reader = cvc5.InputParser(solver)
    reader.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, text, "query")
    symbols = reader.getSymbolManager()
    while True:
        command = reader.nextCommand()
        if command.isNull():
            break
        if command.getCommandName() not in {"set-logic", "define-fun", "assert", "declare-fun", "declare-const"}:
            raise ValueError(command.getCommandName())
        reply = command.invoke(solver, symbols)
        if reply.strip() not in ("", "success"):
            raise ValueError(reply)
    terms = {str(t): t for t in symbols.getDeclaredTerms()}
    result = solver.checkSat()
    return str(result), lambda v: solver.getValue(terms[v]).getIntegerValue()


if __name__ == "__main__":
    _, backend, timeout, memory, *variables = sys.argv
    limit = int(memory) * 2**20
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    name, pin, solve = {"z3": ("z3-solver", "4.15.4.0", solve_z3),
                        "cvc5": ("cvc5", "1.3.2", solve_cvc5)}[backend]
    if version(name) != pin:
        raise ValueError(f"Expected {name}=={pin}")
    status, lookup = solve(sys.stdin.read(), int(timeout))
    witness = {v: lookup(v) for v in variables} if status == "sat" else None
    print(json.dumps(dict(status=status, witness=witness, version=pin)))
