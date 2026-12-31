use super::sumcheck::{expressions, B, E};
use super::*;
use crate::partial_sumcheck::PartialSumcheckProof;
use std::collections::BTreeMap;
use zkm_recursion_compiler::ir::{Ext, SymbolicExt};

fn place<C: CircuitConfig>(
    builder: &mut Builder<C>,
    evaluation_claims: &[Vec<Ext<C::F, C::EF>>],
    insertion_points: &[usize],
    padding_row_heights: &[Vec<Felt<C::F>>],
) -> Vec<Ext<C::F, C::EF>> {
    // @inserts
    column_claims
}

fn product<C: CircuitConfig>(
    builder: &mut Builder<C>,
    jagged_eval: Ext<C::F, C::EF>,
    expected_eval: &Ext<C::F, C::EF>,
    sumcheck_proof: &PartialSumcheckProof<Ext<C::F, C::EF>>,
) {
    // @product
}

fn trace(stage: RecursionProgramType, widths: &[(usize, usize)]) {
    let mut b = B::new(stage);
    let mut expected = Vec::new();
    let mut cuts = Vec::new();
    let mut columns = Vec::new();
    let mut pads = Vec::new();
    let mut count = 0;
    for &(n, p) in widths {
        let cells: Vec<E> = (0..n).map(|_| b.uninit()).collect();
        count += n;
        cuts.push(count);
        expected.extend(cells.iter().map(|e| Some(e.idx)));
        expected.extend(std::iter::repeat_n(None, p));
        columns.push(cells);
        pads.push((0..p).map(|_| b.uninit()).collect());
    }
    expected.resize(expected.len().next_power_of_two(), None);
    let result = place(&mut b, &columns, &cuts, &pads);
    let ops = b.into_operations().vec;
    let [DslIr::ImmE(zero, k)] = ops.as_slice() else {
        panic!("unexpected column padding {ops:?}")
    };
    assert_eq!(*k, zkm_pcs::InnerChallenge::ZERO);
    let actual = result
        .iter()
        .map(|e| (e.idx != zero.idx).then_some(e.idx))
        .collect::<Vec<_>>();
    assert_eq!(actual, expected);
}

pub(super) fn run() {
    for compress in [true, false] {
        let stage = || {
            if compress {
                RecursionProgramType::Compress
            } else {
                RecursionProgramType::Shrink
            }
        };
        for widths in [
            vec![],
            vec![(3, 0)],
            vec![(1, 2), (2, 1)],
            vec![(1, 0), (0, 1), (2, 0)],
        ] {
            trace(stage(), &widths);
        }
        let mut b = B::new(stage());
        let proof = PartialSumcheckProof::<E> {
            univariate_polys: Vec::new(),
            claimed_sum: b.uninit(),
            point_and_eval: (Vec::new(), b.uninit()),
        };
        let j: E = b.uninit();
        let v: E = b.uninit();
        product(&mut b, j, &v, &proof);
        let names = BTreeMap::from([
            (j.idx, "j".into()),
            (v.idx, "v".into()),
            (proof.point_and_eval.1.idx, "y".into()),
        ]);
        let (events, obs) = expressions(&b.into_operations().vec, names);
        assert_eq!(events, ["((j*v)+0)=y"]);
        assert!(obs.is_empty());
    }
    eprintln!("PASS jagged column insertion, final resize and product in both programs");
}
