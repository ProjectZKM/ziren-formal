"""Match the symbolic LogUp transition, including all nested partial sumcheck equations."""
from sources import ROOT, require
from sumcheck import trace


def layer(dim, offset):
    point = [f"p{i}" for i in range(dim)]
    weight = ""
    for i in range(dim):
        factor = f"(((1-p{i})*(1-x{i}))+(p{i}*x{i}))"
        weight = f"({weight}*{factor})" if weight else f"({factor}*1)"
    point.insert(offset, "t")
    return [
        "sum=((n*lambda)+d)",
        *trace([4] * dim, "reverse")[:-1],
        f"eval=({weight}*((((n0*d1)+(n1*d0))*lambda)+(d0*d1)))",
        "observe n0", "observe n1", "observe d0", "observe d1",
        "(n0+((n1-n0)*t))=N", "(d0+((d1-d0)*t))=D",
        " ".join(point), "END",
    ]


def render_logup(repo, events):
    code = (repo / "crates/recursion/circuit/src/zerocheck.rs").read_text()
    require("assert_eq!(a.len(), b.len()," in code, "Missing equality polynomial dimension check")
    expected = [row for dim, offset in [(1, 0), (2, 1), (4, 1)] for row in layer(dim, offset)]
    require(events.splitlines() == expected, "Unexpected LogUp layer, sample order or point")
    print("PASS LogUp-GKR layer, dimensions 1, 2 and 4 on both stages", flush=True)
    return (ROOT / "scripts/recursion/Logup.lean.in").read_text()


def total(terms):
    acc = f"({terms[0]}+0)"
    for term in terms[1:]:
        acc = f"({acc}+{term})"
    return acc


def weights(dim):
    ws = ["1"]
    for i in range(dim):
        products = [f"({w}*x{i})" if i else "(x0*1)" for w in ws]
        ws = [f"({w}-{p})" for w, p in zip(ws, products)] + products
    return ws


def table(k, flags):
    ws = weights(k + 1)
    cells = range(len(ws))
    groups = ([], [])
    for i in cells:
        col = i % (2 ** k)
        flag = col < len(flags) and flags[col]
        groups[flag].append(f"(n{i}/d{i})")
    local, shared = groups
    return [
        *(f"d{i}!=0" for i in cells),
        f"{total(local)}=(-digest)",
        *(f"observe {v}{i}" for v in "nd" for i in cells),
        f"{total(shared)}=G" if shared else "G=0",
        *(f"({total([f'({v}{i}*{w})' for i, w in enumerate(ws)])}+0)={v.upper()}" for v in "nd"),
        "END",
    ]


def render_table(repo, events):
    code = (repo / "crates/recursion/circuit/src/logup_gkr.rs").read_text()
    require("assert_eq!(mle_evals.len(), 1 << dim," in code, "Missing MLE dimension check")
    expected = [row for k, flags in [(0, []), (1, [True, False]), (2, [False, True, True])]
                for row in table(k, flags)]
    require(events.splitlines() == expected, "Unexpected LogUp table evaluation")
    print("PASS LogUp-GKR output, local/global sums and multilinear evaluations", flush=True)
    return (ROOT / "scripts/recursion/Table.lean.in").read_text()


def leaf(dim, send):
    mask = "1"
    for i in reversed(range(dim)):
        factor = f"(((1-x{i})*(1-h{i}))+(x{i}*h{i}))"
        mask = f"(({factor}*{mask})+(x{i}*(1-h{i})))"
    n = f"(n-(pn*{mask}))"
    return [f"{n}=N" if send else f"(-{n})=N", f"(d+((1-pd)*{mask}))=D", "END"]


def render_leaves(repo, events):
    src = repo / "crates/recursion/circuit/src"
    for name, line, padding in [("compress_jagged", 382, "_"), ("wrap", 480, "")]:
        code = (src / f"machine/{name}.rs").read_text().splitlines()
        require(any("noop_eval_public_values_fn::<C>()" in row for row in code[:line]),
                "Unexpected public-values folder")
        require([row.strip() for row in code[line - 1:line + 2]] ==
                [padding + "eval_public_values_fn,", padding + "jagged_evaluator_fn,", "None,"],
                "Unexpected recursive shard interface")
    code = (src / "logup_gkr.rs").read_text()
    for marker in ["round_proofs.len() + 1,", "eval_point.split_at(log_num_interactions)",
                   "builder.assert_ext_eq(*claimed, *expected);", "point_extended.push(SymbolicExt::ZERO)",
                   "trace_point.iter().rev()", "None => geq_eval", "lookup.is_global()",
                   "numerator_values.resize(1usize << interaction_point.len(), SymbolicExt::ZERO)",
                   "denominator_values.resize(1usize << interaction_point.len(), SymbolicExt::ONE)",
                   "builder.assert_ext_eq(numerator_eval, expected_numerator)",
                   "builder.assert_ext_eq(denominator_eval, expected_denominator)"]:
        require(marker in code, f"Unexpected LogUp leaf interface at {marker}")
    expected = [row for dim in (1, 3, 5) for send in (False, True) for row in leaf(dim, send)]
    require(events.splitlines() == expected, "Unexpected LogUp leaf adjustments")
    print("PASS ordinary LogUp folder, degree masks and leaf equations on both stages", flush=True)
    return (ROOT / "scripts/recursion/Leaves.lean.in").read_text()
