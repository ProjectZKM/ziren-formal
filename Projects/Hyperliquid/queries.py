"""Linear projections of Margin, Funding and Liquidation Model.lean.

Each query asks for disagreement with a separate arithmetic relation. Products
such as position × oracle × rate are inputs, so these checks do not establish
the upstream calculations. The mutation in each sat query changes just one rule.
"""

from fractions import Fraction

THRESHOLD = 150_000_000 * 10**11
DENOMINATOR = 10**5 * 10**18


def _case(name, change, variables, rules):
    declarations = "".join(f"(declare-const {v} Int)\n" for v in variables)
    return {
        "id": f"{name}-{change}",
        "body": "(set-logic QF_LIA)\n" + declarations + rules.strip() + "\n",
        "variables": variables,
        "expected": "unsat" if change == "normal" else "sat",
    }


def _margin(change):
    # n is absolute notional in 10^-11 units. Clear the common denominator 80.
    lower = "<" if change == "boundary" else "<="
    excess = "n" if change == "deduction" else "(- n cut)"
    return _case("margin", change, ["n", "leverage"], f"""
(define-fun cut () Int {THRESHOLD})
(assert (and (>= n 0) (>= leverage 0)))
(define-fun cap () Int (ite ({lower} n cut) 40 20))
(define-fun allowed () Bool (and (> leverage 0) (<= leverage cap)))
(define-fun maintenance () Int (+ n (ite (> n cut) {excess} 0)))
(define-fun eligible () Bool
  (and (<= 1 leverage) (<= leverage 40) (or (<= leverage 20) (<= n cut))))
(assert (or (distinct allowed eligible)
            (ite (<= n cut) (distinct maintenance n)
                           (distinct (+ maintenance cut) (* 2 n)))))
""")


def _funding(change):
    # Signed gross in lots × micro-price × hourly rate scaled by 10^18.
    # The independent truncation relation bounds the magnitude and checks sign.
    numerator = "gross" if change == "direction" else "(- gross)"
    delta = "q" if change == "rounding" else "(ite (and (< amount 0) (distinct r 0)) (+ q 1) q)"
    return _case("funding", change, ["gross"], f"""
(define-fun scale () Int {DENOMINATOR})
(define-fun amount () Int {numerator})
(define-fun q () Int (div amount scale))
(define-fun r () Int (mod amount scale))
(define-fun cash () Int {delta})
(define-fun magnitude () Int (ite (>= gross 0) gross (- gross)))
(define-fun paid () Int (ite (>= gross 0) (- cash) cash))
(assert (not (and (<= (* {DENOMINATOR} paid) magnitude)
                  (< magnitude (* {DENOMINATOR} (+ paid 1))))))
""")


def _liquidation(change):
    # Exact equity and maintenance, cleared to any common positive scale.
    breach = "<=" if change == "boundary" else "<"
    trigger = "<=" if change == "backstop" else "<"
    return _case("liquidation", change, ["lots", "equity", "required", "failed"], f"""
(assert (and (>= required 0) (or (= failed 0) (= failed 1))))
(define-fun active () Bool (distinct lots 0))
(define-fun breached () Bool (and active ({breach} equity required)))
(define-fun backstop () Bool
  (and (= failed 1) breached ({trigger} (* 3 equity) (* 2 required))))
(define-fun gap () Int (- required equity))
(assert (or (distinct breached (and active (> gap 0)))
            (distinct backstop (and active (= failed 1) (> (* 3 gap) required)))))
""")


def cases() -> list[dict]:
    return [
        *(_margin(mode) for mode in ("normal", "boundary", "deduction")),
        *(_funding(mode) for mode in ("normal", "direction", "rounding")),
        *(_liquidation(mode) for mode in ("normal", "boundary", "backstop")),
    ]


def replay(case: dict, values: dict[str, int]) -> bool:
    """Recompute a witness using rational quantities, without evaluating SMT."""
    if case not in cases() or set(values) != set(case["variables"]) or \
            any(type(v) is not int for v in values.values()):
        return False
    family, change = case["id"].split("-")
    if family == "margin":
        n, leverage = values["n"], values["leverage"]
        if min(n, leverage) < 0:
            return False
        lower = n < THRESHOLD if change == "boundary" else n <= THRESHOLD
        admitted = 0 < leverage <= (40 if lower else 20)
        deduction = 0 if change == "deduction" else THRESHOLD
        charge = Fraction(n, 80) if n <= THRESHOLD else Fraction(2 * n - deduction, 80)
        expected = Fraction(min(n, THRESHOLD), 80) + Fraction(max(n - THRESHOLD, 0), 40)
        return (admitted, charge) != (1 <= leverage <= (40 if n <= THRESHOLD else 20), expected)
    if family == "funding":
        gross = values["gross"]
        numerator = gross if change == "direction" else -gross
        q, r = divmod(numerator, DENOMINATOR)
        if change != "rounding" and numerator < 0 and r:
            q += 1
        return q != int(Fraction(-gross, DENOMINATOR))
    lots, equity = values["lots"], values["equity"]
    required, failed = values["required"], values["failed"]
    if required < 0 or failed not in (0, 1):
        return False
    hit = lots != 0 and (equity <= required if change == "boundary" else equity < required)
    gap = required - equity
    trigger = 3 * gap >= required if change == "backstop" else 3 * gap > required
    actual = (hit, bool(failed) and hit and trigger)
    breach = lots != 0 and equity < required
    return actual != (breach, bool(failed) and breach and equity < Fraction(2 * required, 3))
