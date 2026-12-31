use super::sumcheck::{expressions, B, E};
use super::*;
use crate::univariate_skip::{
    assert_off_skip_domain, eq_sharp, lagrange_weights, skip_geq, weight_suffix_sums,
};
use std::collections::BTreeMap;
use zkm_pcs::{shard_level::univariate_skip as host, InnerChallenge as F};
use zkm_recursion_compiler::ir::SymbolicExt;

type S = SymbolicExt<KoalaBear, F>;

fn value(x: S) -> F {
    match x {
        SymbolicExt::Const(v) => v,
        _ => panic!("constant folding failed"),
    }
}

fn bits(n: usize, len: usize) -> Vec<S> {
    (0..len)
        .rev()
        .map(|i| S::from(F::from_bool((n >> i) & 1 == 1)))
        .collect()
}

fn guard(stage: RecursionProgramType) {
    let mut b = B::new(stage);
    let z: E = b.uninit();
    assert_off_skip_domain(&mut b, z.into());
    let (events, observed) = expressions(
        &b.into_operations().vec,
        BTreeMap::from([(z.idx, "z".into())]),
    );
    assert!(observed.is_empty());
    let mut power = "z".to_string();
    for _ in 0..4 {
        power = format!("({power}*{power})");
    }
    assert_eq!(events, [format!("{power}!=1")]);
}

pub(super) fn run() {
    guard(RecursionProgramType::Compress);
    guard(RecursionProgramType::Shrink);
    let dom = host::skip_domain::<KoalaBear>();
    assert_eq!(dom.len(), 16);
    assert_eq!(dom[1].exp_u64(16), KoalaBear::ONE);
    assert_ne!(dom[1].exp_u64(8), KoalaBear::ONE);
    for (i, w) in dom.iter().enumerate() {
        assert_eq!(*w, dom[1].exp_u64(i as u64));
    }
    for z in [F::ZERO, F::from_u32(2), F::from_u32(987654321)] {
        let ws = lagrange_weights::<InnerConfig>(S::from(z));
        let expected = host::lagrange_weights::<KoalaBear, F>(z);
        assert_eq!(ws.iter().copied().map(value).collect::<Vec<_>>(), expected);
        let suffix = weight_suffix_sums::<InnerConfig>(&ws);
        for i in 0..16 {
            assert_eq!(value(suffix[i]), host::tail_weight(&expected, i));
            assert_eq!(
                value(eq_sharp::<InnerConfig>(
                    &bits(i, 4).into_iter().rev().collect::<Vec<_>>(),
                    &ws
                )),
                expected[i]
            );
            for hi in 0..4 {
                let got = skip_geq::<InnerConfig>(&bits(16 + i, 6), &bits(hi, 2), &suffix);
                assert_eq!(
                    value(got),
                    match hi {
                        0 => F::ZERO,
                        1 => host::tail_weight(&expected, i),
                        _ => F::ONE,
                    }
                );
            }
        }
    }
    eprintln!("PASS skip domain guard, interpolation, all low digits and three block cases");
}
