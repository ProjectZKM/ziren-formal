use super::sumcheck::{expressions, B, E};
use super::*;
use crate::zerocheck::full_geq;
use std::collections::BTreeMap;
use zkm_recursion_compiler::ir::{Ext, SymbolicExt};

fn adjust<C: CircuitConfig>(
    builder: &mut Builder<C>,
    threshold: &[SymbolicExt<C::F, C::EF>],
    point: &[SymbolicExt<C::F, C::EF>],
    inputs: [Ext<C::F, C::EF>; 4],
    is_send: bool,
    outputs: [Ext<C::F, C::EF>; 2],
) where
    SymbolicExt<C::F, C::EF>: p3_field::Algebra<C::EF>,
{
    let [real_numerator, real_denominator, padding_numerator, padding_denominator] =
        inputs.map(|x| -> SymbolicExt<C::F, C::EF> { x.into() });
    let geq_eval = full_geq::<C>(threshold, point);
    let numerator_geq = geq_eval;
    let mut numerator_values: Vec<SymbolicExt<C::F, C::EF>> = Vec::new();
    let mut denominator_values: Vec<SymbolicExt<C::F, C::EF>> = Vec::new();
    // @update
    builder.assert_ext_eq(numerator_values[0], outputs[0]);
    builder.assert_ext_eq(denominator_values[0], outputs[1]);
}

fn trace(dim: usize, send: bool, stage: RecursionProgramType) -> Vec<String> {
    let mut b = B::new(stage);
    let mut names = BTreeMap::new();
    let mut fresh = |s: String| {
        let x: E = b.uninit();
        assert!(names.insert(x.idx, s).is_none());
        x
    };
    let threshold: Vec<_> = (0..dim).map(|i| fresh(format!("h{i}")).into()).collect();
    let point: Vec<_> = (0..dim).map(|i| fresh(format!("x{i}")).into()).collect();
    let inputs = ["n", "d", "pn", "pd"].map(|s| fresh(s.into()));
    let outputs = ["N", "D"].map(|s| fresh(s.into()));
    adjust(&mut b, &threshold, &point, inputs, send, outputs);
    let (events, observed) = expressions(&b.into_operations().vec, names);
    assert!(observed.is_empty());
    events
}

fn check_folder(stage: RecursionProgramType) {
    let mut b = B::new(stage);
    let alpha: E = b.uninit();
    let seed = [b.uninit(), b.uninit()];
    let row: Vec<Reg> = (0..N).map(|_| b.uninit()).collect();
    let digest = crate::logup_gkr::verify_public_values::<InnerConfig, _>(
        &mut b,
        alpha,
        &alpha,
        &seed,
        &row,
        crate::machine::noop_eval_public_values_fn::<InnerConfig>(),
    );
    b.assert_ext_eq(
        digest,
        SymbolicExt::<KoalaBear, zkm_pcs::InnerChallenge>::ZERO,
    );
    // The beta basis still emits arithmetic. No constraint or observation
    // remains after the two constant zero checks.
    let names = BTreeMap::from([
        (seed[0].idx, "x0".to_string()),
        (seed[1].idx, "x1".to_string()),
    ]);
    let (events, observed) = expressions(&b.into_operations().vec, names);
    assert!(events.is_empty() && observed.is_empty());
}

pub(super) fn run() {
    check_folder(RecursionProgramType::Compress);
    check_folder(RecursionProgramType::Shrink);
    println!("-- LEAF MODULE");
    for dim in [1, 3, 5] {
        for send in [false, true] {
            let result = trace(dim, send, RecursionProgramType::Compress);
            assert_eq!(result, trace(dim, send, RecursionProgramType::Shrink));
            println!("{}\nEND", result.join("\n"));
        }
    }
}
