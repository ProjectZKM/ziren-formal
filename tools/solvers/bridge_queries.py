"""Check the two finite bridge profiles and an immediate retry of each call."""
# These profiles bind the indices used by the formulas to the exported names.
GOAT = ("Ready", "Initialized", "Canceled", "Processing")
METIS = ("Pending", "Delivered", "Cancelled", "Refunded")
PROFILES = {
    "Goat": (GOAT, ("Init", "Cancel", "Proceed"),
             ("withdrawal", "pegin", "gatewaySats", "operatorSats", "supplySats")),
    "Metis": (METIS, ("Strict", "NonStrict", "Cancel", "Refund"),
              ("amount", "delivered", "refunded", "outstanding", "cancelled")),
}
PATH = ("src", "action", "ok", "dst", "again", "finalState")
SNAPSHOTS = ("src", "dst", "finalState")

# Start each fault at an actual source/action pair. A retry fault affects
# only the second invocation along that path. Normal queries have no such filter.
FAULTS = {
    "Goat": {"amount": (0, 0), "cancel": (1, 1), "processing": (1, 2),
             "rollback": (0, 1), "retry": (1, 2)},
    "Metis": {"amount": (0, 0), "cancel": (0, 2), "refund": (0, 3),
              "rollback": (1, 2), "skip": (1, 1), "retry": (2, 3)},
}


def _profile(rules):
    project = rules["id"]
    if project not in PROFILES:
        raise ValueError("Unknown bridge profile")
    states, actions, fields = PROFILES[project]
    if (type(rules["initial"]) is not int or rules["initial"] != 0 or
            tuple(s["name"] for s in rules["states"]) != states or
            tuple(a["name"] for a in rules["actions"]) != actions):
        raise ValueError("Unexpected bridge profile")
    for state in rules["states"]:
        v = state["values"]
        if set(v) != set(fields) or any(type(x) is not int or x < 0 for x in v.values()):
            raise ValueError("Unexpected bridge observations")
    for i, action in enumerate(rules["actions"]):
        args = action["args"]
        if args != ({"graph": 0, "entry": 4 + i} if project == "Goat" else {}) or any(
                type(v) is not int for v in args.values()):
            raise ValueError("Unexpected bridge parameters")
    seen = set()
    for s, a, ok, t in rules["rows"]:
        if (any(type(i) is not int for i in (s, a, t)) or type(ok) is not bool or
                not (0 <= s < len(states) and 0 <= a < len(actions) and 0 <= t < len(states)) or
                (s, a) in seen):
            raise ValueError("Invalid transition row")
        seen.add((s, a))
    if len(seen) != len(states) * len(actions):
        raise ValueError("Partial bridge transition table")
    return project


def _subject(rules, project, mode):
    values = [s["values"].copy() for s in rules["states"]]
    edges = {(s, a): (int(ok), t) for s, a, ok, t in rules["rows"]}
    if mode == "normal":
        return values, edges
    s, a = FAULTS[project][mode]
    if mode == "amount":
        # Preserve the accounting sum, but move one unit less than required.
        if project == "Goat":
            values[1]["operatorSats"] += 1
            values[1]["gatewaySats"] -= 1
        else:
            values[1]["delivered"] -= 1
            values[1]["outstanding"] += 1
    elif mode == "retry":
        t = edges[s, a][1]
        edges[t, a] = (1, t)
    else:
        edges[s, a] = {"cancel": (1, 3), "processing": (1, 2), "refund": (1, 3),
                       "rollback": (0, 2), "skip": (0, 1)}[mode]
    return values, edges


# Independent balance and authorization laws. The observed fields below are
# lookup functions over the supplied table, not recomputed from the laws.
GOAT_LAWS = """
(define-fun valid ((s Int)) Bool
  (and (= (withdrawal s) (ite (= s 0) 0 (ite (= s 1) 2 (ite (= s 2) 3 1))))
       (= (pegin s) (ite (or (= s 1) (= s 3)) 4 2))
       (= (- (supplySats s) (operatorSats s) (gatewaySats s)) 990000)))
(define-fun conforms ((s Int) (a Int) (b Int) (t Int)) Bool
  (let ((lock (and (= a 0) (= (pegin s) 2)))
        (cancel (and (= a 1) (= (withdrawal s) 2)))
        (burn (and (= a 2) (= (withdrawal s) 2))))
    (and (= b (ite (or lock cancel burn) 1 0))
         (=> (= b 0) (= s t))
         (= (withdrawal t) (ite lock 2 (ite cancel 3 (ite burn 1 (withdrawal s)))))
         (= (gatewaySats t) (- (+ (gatewaySats s) (ite lock 1000000 0))
                               (ite (or cancel burn) 1000000 0)))
         (= (operatorSats t) (- (+ (operatorSats s) (ite cancel 1000000 0))
                                (ite lock 1000000 0)))
         (= (supplySats t) (- (supplySats s) (ite burn 1000000 0))))))
(define-fun opening () Bool
  (and (= (gatewaySats 0) 10000) (= (operatorSats 0) 100000000) (= (supplySats 0) 101000000)))
(define-fun retryOK ((a Int)) Int 0)
"""

METIS_LAWS = """
(define-fun valid ((s Int)) Bool
  (and (= (amount s) 30)
       (= (amount s) (+ (delivered s) (refunded s) (outstanding s)))
       (or (= (delivered s) 0) (= (refunded s) 0))
       (= (cancelled s) (ite (>= s 2) 1 0))
       (= (> (delivered s) 0) (= s 1)) (= (> (refunded s) 0) (= s 3))))
(define-fun conforms ((s Int) (a Int) (b Int) (t Int)) Bool
  (let ((deliver (and (< a 2) (= (cancelled s) 0) (> (outstanding s) 0)))
        (cancel (and (= a 2) (= (cancelled s) 0) (> (outstanding s) 0)))
        (refund (and (= a 3) (= (cancelled s) 1) (> (outstanding s) 0))))
    (and (= b (ite (or (= a 1) deliver cancel refund) 1 0))
         (=> (not (or deliver cancel refund)) (= s t))
         (= (cancelled t) (ite cancel 1 (cancelled s)))
         (= (delivered t) (+ (delivered s) (ite deliver (amount s) 0)))
         (= (refunded t) (+ (refunded s) (ite refund (amount s) 0))))))
(define-fun opening () Bool (= (outstanding 0) 30))
(define-fun retryOK ((a Int)) Int (ite (= a 1) 1 0))
"""


def _case(rules, project, mode):
    states, edges = _subject(rules, project, mode)
    fields = PROFILES[project][2]
    variables = [*PATH, *(f"{step}_{f}" for step in SNAPSHOTS for f in fields)]
    lines = ["(set-logic QF_LIA)", *(f"(declare-const {key} Int)" for key in variables)]
    for field in fields:
        value = str(states[-1][field])
        for i in reversed(range(len(states) - 1)):
            value = f"(ite (= s {i}) {states[i][field]} {value})"
        lines.append(f"(define-fun {field} ((s Int)) Int {value})")
        for step in SNAPSHOTS:
            lines.append(f"(assert (= {step}_{field} ({field} {step})))")
    lines.append("(define-fun step ((s Int) (a Int) (b Int) (t Int)) Bool (or")
    for (s, a), (ok, t) in sorted(edges.items()):
        lines.append(f"  (and (= s {s}) (= a {a}) (= b {ok}) (= t {t}))")
    lines.append("))")
    lines.append(GOAT_LAWS if project == "Goat" else METIS_LAWS)
    if mode != "normal":
        s, a = FAULTS[project][mode]
        lines.append(f"(assert (and (= src {s}) (= action {a})))")
    lines.extend(["(assert (step src action ok dst))",
                  "(assert (step dst action again finalState))",
                  "(assert (not (and opening (valid src) (valid dst) (valid finalState)",
                  "  (conforms src action ok dst) (conforms dst action again finalState)",
                  "  (= dst finalState) (= again (retryOK action)))))"])
    return {"id": f"{project.lower()}-{mode}", "variables": variables,
            "expected": "unsat" if mode == "normal" else "sat", "body": "\n".join(lines) + "\n"}


def cases(rules: dict) -> list[dict]:
    project = _profile(rules)
    return [_case(rules, project, mode) for mode in ("normal", *FAULTS[project])]


def _snapshot(project, i):
    """Reconstruct the fixture's balances by phase using integer debits and credits."""
    if project == "Goat":
        held = 1_000_000 if i == 1 else 0
        burned = 1_000_000 if i == 3 else 0
        return dict(withdrawal=(0, 2, 3, 1)[i], pegin=4 if held or burned else 2,
                    gatewaySats=10_000 + held, operatorSats=100_000_000 - held - burned,
                    supplySats=101_000_000 - burned)
    paid = 30 if i == 1 else 0
    returned = 30 if i == 3 else 0
    return dict(amount=30, delivered=paid, refunded=returned, outstanding=30 - paid - returned,
                cancelled=int(i in (2, 3)))


def _result(project, s, a):
    """Independent phase guards for witness replay, including non-strict skips."""
    if project == "Goat":
        if s in (0, 2) and a == 0:
            return 1, 1
        if s == 1 and a in (1, 2):
            return 1, 2 if a == 1 else 3
    else:
        if s == 0 and a in (0, 1, 2):
            return 1, 2 if a == 2 else 1
        if a == 1:
            return 1, s
        if s == 2 and a == 3:
            return 1, 3
    return 0, s


def replay(rules: dict, case: dict, values: dict[str, int]) -> bool:
    """Bind the entire witness to the subject, then check it without evaluating SMT."""
    if (case not in cases(rules) or set(values) != set(case["variables"]) or
            any(type(v) is not int for v in values.values())):
        return False
    project = rules["id"]
    mode = case["id"].split("-")[1]
    s, a, ok, t, again, u = (values[k] for k in PATH)
    if mode != "normal" and (s, a) != FAULTS[project][mode]:
        return False
    observed, edges = _subject(rules, project, mode)
    if edges.get((s, a)) != (ok, t) or edges.get((t, a)) != (again, u):
        return False
    for label, i in zip(SNAPSHOTS, (s, t, u), strict=True):
        if any(values[f"{label}_{k}"] != v for k, v in observed[i].items()):
            return False
    return (any(observed[i] != _snapshot(project, i) for i in (0, s, t, u))
            or (ok, t) != _result(project, s, a) or (again, u) != _result(project, t, a))
