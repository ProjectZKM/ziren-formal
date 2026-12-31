use super::sumcheck::{expressions, B, E};
use super::*;
use crate::whir_circuit::RecursiveStackedWhirVerifier;
use std::collections::BTreeMap;
use zkm_recursion_compiler::ir::{Ext, SymbolicExt};

fn scan<C: CircuitConfig>(
    builder: &mut Builder<C>,
    batch_evaluations: &[Vec<Ext<C::F, C::EF>>],
    lambda: Ext<C::F, C::EF>,
    poly: [Ext<C::F, C::EF>; 3],
    rc: Ext<C::F, C::EF>,
) -> Ext<C::F, C::EF> {
    // @batch
    // @message
    // @next
    claim
}

fn probe(stage: RecursionProgramType, n: usize) -> Vec<String> {
    let mut b = B::new(stage);
    let mut names = BTreeMap::new();
    let mut fresh = |s| {
        let x: E = b.uninit();
        names.insert(x.idx, s);
        x
    };
    let values: Vec<_> = (0..(1 << n)).map(|i| fresh(format!("v{i}"))).collect();
    let point: Vec<_> = (0..n).map(|i| fresh(format!("x{i}"))).collect();
    let ys = [values[..1].to_vec(), vec![], values[1..].to_vec()];
    let lambda = fresh("l".into());
    let poly = std::array::from_fn(|i| fresh(format!("c{i}")));
    let rc = fresh("r".into());
    let target = fresh("y".into());
    let new_claim = scan(&mut b, &ys, lambda, poly, rc);
    b.assert_ext_eq(new_claim, target);
    let mono =
        RecursiveStackedWhirVerifier::<()>::mono_eval_lsb::<InnerConfig>(&mut b, &values, &point);
    b.assert_ext_eq(mono, target);
    let (eq, obs) = expressions(&b.into_operations().vec, names);
    assert!(obs.is_empty());
    assert_eq!(eq.len(), 3);
    eq
}

pub(super) fn run() {
    println!("-- WHIR MODULE");
    for n in 0..=3 {
        let equations = probe(RecursionProgramType::Compress, n);
        assert_eq!(equations, probe(RecursionProgramType::Shrink, n));
        for eq in equations {
            println!("{eq}");
        }
    }
}
