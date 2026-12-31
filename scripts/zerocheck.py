"""Match the opening batches and both zerocheck accumulators in the pinned circuit."""
from sources import ROOT, require


def aggregate(extra):
    claim = value = "zero"
    for i, (main, prep) in enumerate([(1, 0), (2, 1), (1, 1)]):
        cols = [f"m{i}{j}" for j in range(main)] + [f"p{i}{j}" for j in range(prep)]

        def batch(full):
            power, result = "(b*1)", "0"
            for col in cols:
                term = f"({col.upper() if full else col}*{power})"
                result = f"({term}+0)" if result == "0" else f"({result}+{term})"
                power = f"({power}*b)"
            return result

        claim = f"((l*{claim})+{batch(True)})"
        term = f"((eq*((a{i}-(d{i}*h{i}))+{batch(False)}))+0)"
        value = f"((({value}*l)+{term})+0)"
    if extra:
        claim = f"(({claim}*l)+claim)"
        value = f"((({value}*l)+value)+0)"
    return [f"S={claim}", f"V={value}", "END"]


def render_zero(repo, events):
    code = (repo / "crates/recursion/circuit/src/zerocheck.rs").read_text()
    for marker in [
        "opening.preprocessed.local.len() != chip.preprocessed_width()",
        "opening.main.local.len() != chip.width()",
        "gkr_point[SKIP_BITS..].iter().rev()", "eq_eval::<C>(&gkr_hi_anchor, z_hi)",
        "point_symbolic[n_point - 1]", "z_extended.push(SymbolicExt::ZERO)",
        "*x * (*x - SymbolicExt::ONE)", "*x * *degree_symbolic.first().unwrap()",
        "chip.width() + chip.preprocessed_width()", "zerocheck_proof.claimed_sum, zerocheck_sum_modification",
        "builder.assert_ext_eq(rlc_eval, zerocheck_proof.point_and_eval.1)",
        "crate::sumcheck::verify_zerocheck_skip_sumcheck",
    ]:
        require(marker in code, f"Unexpected zerocheck code at {marker}")
    require(events.splitlines() == aggregate(False) + aggregate(True),
            "Unexpected zerocheck batching or opening order")
    print("PASS zerocheck opening batches and both accumulators with and without binding", flush=True)
    return (ROOT / "scripts/recursion/Zerocheck.lean.in").read_text()
