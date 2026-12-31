// Run one iteration on symbolic incoming evaluations, including the actual
// partial sumcheck verifier. The induction over layers lives in Lean.
use super::sumcheck::{expressions, Trace, B, E};
use super::*;
use crate::challenger::FieldChallengerVariable;
use crate::logup_gkr::observe_ext_element;
use crate::logup_proof::LogupGkrRoundProof;
use crate::partial_sumcheck::PartialSumcheckProof;
use crate::univariate::UnivariatePolynomial;
use p3_field::Algebra;
use std::collections::BTreeMap;
use zkm_recursion_compiler::ir::{Ext, SymbolicExt};

struct Metadata {
    log_num_interactions: usize,
}

fn layers<C, FC>(
    builder: &mut Builder<C>,
    challenger: &mut FC,
    round_proofs: &[LogupGkrRoundProof<Ext<C::F, C::EF>>],
    mut eval_point: Vec<Ext<C::F, C::EF>>,
    mut numerator_eval: SymbolicExt<C::F, C::EF>,
    mut denominator_eval: SymbolicExt<C::F, C::EF>,
    chip_metadata: Metadata,
    output: [Ext<C::F, C::EF>; 2],
) -> Vec<Ext<C::F, C::EF>>
where
    C: CircuitConfig,
    FC: FieldChallengerVariable<C, C::Bit>,
    SymbolicExt<C::F, C::EF>: Algebra<C::EF>,
{
    // @rounds
    builder.assert_ext_eq(numerator_eval, output[0]);
    builder.assert_ext_eq(denominator_eval, output[1]);
    eval_point
}

fn trace(dim: usize, offset: usize, stage: RecursionProgramType) -> Vec<String> {
    let mut b = B::new(stage);
    let mut names = BTreeMap::new();
    let mut fresh = |s: String| {
        let x: E = b.uninit();
        assert!(names.insert(x.idx, s).is_none());
        x
    };
    let proof = LogupGkrRoundProof {
        numerator_0: fresh("n0".into()),
        numerator_1: fresh("n1".into()),
        denominator_0: fresh("d0".into()),
        denominator_1: fresh("d1".into()),
        sumcheck_proof: PartialSumcheckProof {
            claimed_sum: fresh("sum".into()),
            point_and_eval: (
                (0..dim).map(|i| fresh(format!("p{i}"))).collect(),
                fresh("eval".into()),
            ),
            univariate_polys: (0..dim)
                .map(|i| UnivariatePolynomial {
                    coefficients: (0..4).map(|j| fresh(format!("c{i}_{j}"))).collect(),
                })
                .collect(),
        },
    };
    let point = (0..dim).map(|i| fresh(format!("x{i}"))).collect();
    let n = fresh("n".into());
    let d = fresh("d".into());
    let outputs = [fresh("N".into()), fresh("D".into())];
    let mut log = Trace::default();
    let result = layers(
        &mut b,
        &mut log,
        &[proof],
        point,
        n.into(),
        d.into(),
        Metadata {
            log_num_interactions: offset,
        },
        outputs,
    );
    assert!(log.observed.is_empty());
    assert_eq!(log.rounds.len(), dim + 2);
    let mut seen = Vec::new();
    for (i, (obs, coord)) in log.rounds.into_iter().enumerate() {
        assert_eq!(obs.len(), if i == 0 { 0 } else { 4 * 5 });
        seen.extend(obs);
        let name = if i == 0 {
            "lambda".to_string()
        } else if i == dim + 1 {
            "t".to_string()
        } else {
            format!("a{}", i - 1)
        };
        assert!(names.insert(coord.idx, name).is_none());
    }
    let coords = result
        .iter()
        .map(|x| names[&x.idx].clone())
        .collect::<Vec<_>>();
    let (mut events, observed) = expressions(&b.into_operations().vec, names);
    assert_eq!(seen, observed);
    events.push(coords.join(" "));
    events
}

pub(super) fn run() {
    println!("-- LOGUP MODULE");
    for (dim, offset) in [(1, 0), (2, 1), (4, 1)] {
        let result = trace(dim, offset, RecursionProgramType::Compress);
        assert_eq!(result, trace(dim, offset, RecursionProgramType::Shrink));
        println!("{}\nEND", result.join("\n"));
    }
}
