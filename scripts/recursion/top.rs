use super::sumcheck::{expressions, Trace, B, E};
use super::*;
use crate::challenger::FieldChallengerVariable;
use crate::logup_gkr::{evaluate_mle_ext, observe_ext_slice, sample_point};
use p3_field::Algebra;
use std::collections::BTreeMap;
use zkm_recursion_compiler::ir::{Ext, SymbolicExt};

struct Metadata {
    log_num_interactions: usize,
}

fn top<C, FC>(
    builder: &mut Builder<C>,
    challenger: &mut FC,
    chip_metadata: Metadata,
    numerator: &[Ext<C::F, C::EF>],
    denominator: &[Ext<C::F, C::EF>],
    local_interaction_digest: SymbolicExt<C::F, C::EF>,
    lookup_is_global: &[bool],
    global: Option<()>,
    output: [Ext<C::F, C::EF>; 3],
) where
    C: CircuitConfig,
    FC: FieldChallengerVariable<C, C::Bit>,
    SymbolicExt<C::F, C::EF>: Algebra<C::EF>,
{
    // @digest
    // @top
    builder.assert_ext_eq(global_sum, output[0]);
    builder.assert_ext_eq(numerator_eval, output[1]);
    builder.assert_ext_eq(denominator_eval, output[2]);
}

fn trace(k: usize, flags: &[bool], stage: RecursionProgramType) -> Vec<String> {
    let mut b = B::new(stage);
    let n = 1usize << (k + 1);
    let mut names = BTreeMap::new();
    let mut fresh = |s: String| {
        let x: E = b.uninit();
        assert!(names.insert(x.idx, s).is_none());
        x
    };
    let num: Vec<_> = (0..n).map(|i| fresh(format!("n{i}"))).collect();
    let den: Vec<_> = (0..n).map(|i| fresh(format!("d{i}"))).collect();
    let digest = fresh("digest".into());
    let output = [fresh("G".into()), fresh("N".into()), fresh("D".into())];
    let mut log = Trace::default();
    top(
        &mut b,
        &mut log,
        Metadata {
            log_num_interactions: k,
        },
        &num,
        &den,
        digest.into(),
        flags,
        flags.contains(&true).then_some(()),
        output,
    );
    assert_eq!(log.rounds.len(), k + 1);
    assert!(log.observed.is_empty());
    let mut seen = Vec::new();
    for (i, (obs, coord)) in log.rounds.into_iter().enumerate() {
        assert_eq!(obs.len(), if i == 0 { 2 * n * 5 } else { 0 });
        seen.extend(obs);
        assert!(names.insert(coord.idx, format!("x{i}")).is_none());
    }
    let (events, observed) = expressions(&b.into_operations().vec, names);
    assert_eq!(seen, observed);
    events
}

pub(super) fn run() {
    println!("-- TOP MODULE");
    for (k, flags) in [
        (0, &[][..]),
        (1, &[true, false][..]),
        (2, &[false, true, true][..]),
    ] {
        let result = trace(k, flags, RecursionProgramType::Compress);
        assert_eq!(result, trace(k, flags, RecursionProgramType::Shrink));
        println!("{}\nEND", result.join("\n"));
    }
}
