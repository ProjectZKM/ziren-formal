use super::sumcheck::{expressions, B, E};
use super::*;
use crate::chip_opened_values::JaggedAirOpenedValues;
use p3_field::Algebra;
use std::collections::BTreeMap;
use zkm_recursion_compiler::ir::{Ext, SymbolicExt};

struct Input<T> {
    main: JaggedAirOpenedValues<T>,
    preprocessed: JaggedAirOpenedValues<T>,
    full_main: Vec<T>,
    full_prep: Vec<T>,
    air: T,
    pad: T,
    mask: T,
}

fn aggregate<C: CircuitConfig>(
    builder: &mut Builder<C>,
    beta: Ext<C::F, C::EF>,
    lambda: Ext<C::F, C::EF>,
    zero_ext: Ext<C::F, C::EF>,
    zerocheck_eq_val: Ext<C::F, C::EF>,
    inputs: &[Input<Ext<C::F, C::EF>>],
    binding: Option<(Ext<C::F, C::EF>, Ext<C::F, C::EF>)>,
    expected: [Ext<C::F, C::EF>; 2],
) where
    SymbolicExt<C::F, C::EF>: Algebra<C::EF>,
{
    let gkr_batch_open_challenge: SymbolicExt<C::F, C::EF> = beta.into();
    let max_elements = 3;
    // @powers
    let mut chip_contributions = Vec::new();
    let mut zerocheck_sum_modifications_from_gkr = Vec::new();
    for opening in inputs {
        let constraint_eval_ext = opening.air;
        let padded_row_adjustment = opening.pad;
        let geq_val: SymbolicExt<C::F, C::EF> = opening.mask.into();
        // @term
        let contribution: Ext<C::F, C::EF> = match None::<()> {
            Some(_) => unreachable!(),
            // @plain
        };
        chip_contributions.push(contribution);
        let main_full = &opening.full_main;
        let prep_full = &opening.full_prep;
        zerocheck_sum_modifications_from_gkr.push(
            // @modification
        );
    }
    // @values
    // @claims
    builder.assert_ext_eq(expected[0], zerocheck_sum_modification);
    builder.assert_ext_eq(expected[1], rlc_eval);
}

fn trace(extra: bool, stage: RecursionProgramType) -> Vec<String> {
    let mut b = B::new(stage);
    let mut names = BTreeMap::new();
    let mut fresh = |s: String| {
        let x: E = b.uninit();
        assert!(names.insert(x.idx, s).is_none());
        x
    };
    let beta = fresh("b".into());
    let lambda = fresh("l".into());
    let zero = fresh("zero".into());
    let eq = fresh("eq".into());
    let mut inputs = Vec::new();
    for (i, (m, p)) in [(1, 0), (2, 1), (1, 1)].into_iter().enumerate() {
        inputs.push(Input {
            main: JaggedAirOpenedValues {
                local: (0..m).map(|j| fresh(format!("m{i}{j}"))).collect(),
            },
            preprocessed: JaggedAirOpenedValues {
                local: (0..p).map(|j| fresh(format!("p{i}{j}"))).collect(),
            },
            full_main: (0..m).map(|j| fresh(format!("M{i}{j}"))).collect(),
            full_prep: (0..p).map(|j| fresh(format!("P{i}{j}"))).collect(),
            air: fresh(format!("a{i}")),
            pad: fresh(format!("d{i}")),
            mask: fresh(format!("h{i}")),
        });
    }
    let binding = extra.then(|| (fresh("claim".into()), fresh("value".into())));
    let expected = [fresh("S".into()), fresh("V".into())];
    aggregate(&mut b, beta, lambda, zero, eq, &inputs, binding, expected);
    let (events, observed) = expressions(&b.into_operations().vec, names);
    assert!(observed.is_empty());
    events
}

pub(super) fn run() {
    println!("-- ZERO MODULE");
    for extra in [false, true] {
        let result = trace(extra, RecursionProgramType::Compress);
        assert_eq!(result, trace(extra, RecursionProgramType::Shrink));
        println!("{}\nEND", result.join("\n"));
    }
}
