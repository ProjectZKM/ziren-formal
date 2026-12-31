use super::sumcheck::{expressions, B, E};
use super::*;
use crate::jagged_eval_primitives::{emit_prefix_sum_lagrange_pre, precompute_eq_factors};
use std::collections::BTreeMap;
use zkm_recursion_compiler::circuit::CircuitV2Builder;

fn chip(n: usize) {
    let mut b = B::new(RecursionProgramType::Compress);
    let bits: Vec<Reg> = (0..n).map(|_| b.uninit()).collect();
    let coords: Vec<E> = (0..n).map(|_| b.uninit()).collect();
    let (lagrange, offset) = b.prefix_sum_checks_v2(bits.clone(), coords.clone());
    let ops = b.into_operations().vec;
    let [DslIr::ImmE(one, v), DslIr::ImmF(zero, k), DslIr::CircuitV2PrefixSumChecks(data)] =
        ops.as_slice()
    else {
        panic!("unexpected prefix sum opcode {ops:?}")
    };
    assert_eq!(*v, zkm_pcs::InnerChallenge::ONE);
    assert_eq!(*k, KoalaBear::ZERO);
    let (start, unit, accs, felts, xs, ys) = &**data;
    assert_eq!((start.idx, unit.idx), (zero.idx, one.idx));
    let indices = |s: &[Reg]| s.iter().map(|x| x.idx).collect::<Vec<_>>();
    let ext = |s: &[E]| s.iter().map(|x| x.idx).collect::<Vec<_>>();
    assert_eq!(indices(xs), indices(&bits));
    assert_eq!(ext(ys), ext(&coords));
    assert_eq!((accs.len(), felts.len()), (n, n));
    assert_eq!(lagrange.idx, accs[n - 1].idx);
    assert_eq!(offset.idx, felts[n / 2 - 1].idx);
}

fn factors(n: usize) {
    let mut b = B::new(RecursionProgramType::Shrink);
    let mut names = BTreeMap::new();
    let coords: Vec<E> = (0..n)
        .map(|i| {
            let x: E = b.uninit();
            names.insert(x.idx, format!("p{i}"));
            x
        })
        .collect();
    let bits: Vec<Reg> = (0..n).map(|_| b.uninit()).collect();
    let expected: E = b.uninit();
    names.insert(expected.idx, "y".to_string());
    let factors = precompute_eq_factors::<InnerConfig>(&mut b, &coords);
    let lagrange = emit_prefix_sum_lagrange_pre::<InnerConfig>(&bits, &factors);
    b.assert_ext_eq(lagrange * factors.scale_for_len(n), expected);
    let ops = b.into_operations().vec;
    let (result, obs) = expressions(&ops, names);
    assert!(obs.is_empty());
    println!(
        "BITS {}",
        bits.iter()
            .map(|x| format!("f{}", x.idx))
            .collect::<Vec<_>>()
            .join(" ")
    );
    println!("{}", result.join("\n"));
}

pub(super) fn run() {
    println!("-- PREFIX MODULE");
    for n in [2, 4, 10] {
        chip(n);
        factors(n);
    }
    eprintln!("PASS prefix sum chip seed and result registers, Shrink arithmetic traced");
}
