// Instrumented only in the disposable zkm-recursion-circuit source tree.
use super::{
    assert_complete, recursion_public_values_digest, PublicValuesOutputDigest, RootPublicValues,
};
use crate::{hash::FieldHasherVariable, CircuitConfig, KoalaBearFriParametersVariable};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::KoalaBear;
use std::{
    borrow::{Borrow, BorrowMut},
    cell::Cell,
    collections::BTreeSet,
};
use zkm_pcs::koala_bear_poseidon2::KoalaBearPoseidon2;
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::{
    config::InnerConfig,
    ir::{Builder, DslIr, Felt},
};
use zkm_recursion_core::air::{
    RecursionPublicValues, RECURSION_PUBLIC_VALUES_COL_MAP as COL, RECURSIVE_PROOF_NUM_PV_ELTS as N,
};

mod area;
mod binding;
mod bounds;
mod branch;
mod builder_ir;
mod duplex;
mod fold;
mod keys;
mod leaves;
mod logup;
mod prefix;
mod programs;
mod reduction;
mod shard;
mod shrink;
mod skip;
mod sponge;
mod stack;
mod sumcheck;
mod top;
mod whir;
mod zero;

type Reg = Felt<KoalaBear>;
type Row = RecursionPublicValues<Reg>;

thread_local! {
    static CALL: Cell<Option<(Row, Reg, usize)>> = const { Cell::new(None) };
}

pub(super) fn record(row: Row, flag: Reg, end: usize) {
    assert!(CALL.replace(Some((row, flag, end))).is_none());
}

fn compose<C, SC>(
    builder: &mut Builder<C>,
    _compress_public_values: &mut Row,
    is_complete: Reg,
    kind: PublicValuesOutputDigest,
) where
    C: CircuitConfig<F = zkm_pcs::InnerVal, EF = zkm_pcs::InnerChallenge>,
    SC: KoalaBearFriParametersVariable<C, Val = KoalaBear, DigestVariable = [Reg; 8]>
        + FieldHasherVariable<C>,
{
    let _contains_execution_shard = builder.uninit();
    let _exit_code = builder.uninit();
    let vk_root = std::array::from_fn(|_| builder.uninit());
    // @compose
}

fn normalize<C, SC>(
    builder: &mut Builder<C>,
    recursion_public_values: &mut Row,
    is_complete: Reg,
    cpu_shard_seen: bool,
) where
    C: CircuitConfig<F = zkm_pcs::InnerVal, EF = zkm_pcs::InnerChallenge>,
    SC: KoalaBearFriParametersVariable<C, Val = KoalaBear, DigestVariable = [Reg; 8]>
        + FieldHasherVariable<C>,
{
    let vk_root = std::array::from_fn(|_| builder.uninit());
    // @normalize
}

#[allow(unused_mut)]
fn shrink<C: CircuitConfig<F = KoalaBear>>(builder: &mut Builder<C>, public_values_raw: [Reg; N]) {
    // @shrink
}

fn slot(row: &Row, r: Reg) -> usize {
    row.as_array()
        .iter()
        .position(|x| x.idx == r.idx)
        .expect("unbound register")
}

// Compress maximal runs of identity wires. Only a literal zero register
// can replace a checked slot. Permutations and unknown writes are errors.
fn commit_expr(checked: &Row, committed: &Row, zero: Option<u32>) -> String {
    let mut keep = Vec::new();
    for (x, y) in checked.as_array().iter().zip(committed.as_array()) {
        assert!(x.idx == y.idx || Some(y.idx) == zero);
        keep.push(x.idx == y.idx);
    }
    if keep.iter().all(|&b| b) {
        return "p".into();
    }
    let mut ranges = Vec::new();
    let mut i = 0;
    while i < N {
        if !keep[i] {
            i += 1;
            continue;
        }
        let lo = i;
        while i < N && keep[i] {
            i += 1;
        }
        ranges.push(format!("({lo} ≤ i.val ∧ i.val < {i})"));
    }
    format!("fun i =>\n      if {} then p i else 0", ranges.join(" ∨ "))
}

fn caller(mode: Option<PublicValuesOutputDigest>, cpu: bool) -> (usize, String, String) {
    use DslIr::*;
    let normalize_mode = mode.is_none();
    let mut b = Builder::<InnerConfig>::new(if mode.is_some() {
        RecursionProgramType::Compress
    } else {
        RecursionProgramType::Core
    });
    let mut slots: [Reg; N] = std::array::from_fn(|_| b.uninit());
    let row: &mut Row = slots.as_mut_slice().borrow_mut();
    let flag = b.uninit();
    match mode {
        Some(kind) => compose::<_, KoalaBearPoseidon2>(&mut b, row, flag, kind),
        None => normalize::<_, KoalaBearPoseidon2>(&mut b, row, flag, cpu),
    }
    let (checked, arg, end) = CALL.take().expect("missing assert_complete");
    assert_eq!(arg.idx, flag.idx);
    assert_eq!(
        checked
            .as_array()
            .map(|r| r.idx)
            .into_iter()
            .collect::<BTreeSet<_>>()
            .len(),
        N
    );
    let ops = b.into_operations().vec;
    assert_eq!(
        ops.iter()
            .filter(|op| matches!(op, CircuitV2CommitPublicValues(_)))
            .count(),
        1
    );
    let (commit, zero) = match &ops[end..] {
        [CircuitV2CommitPublicValues(p)] => (p, None),
        [ImmF(z, k), CircuitV2CommitPublicValues(p)] if *k == KoalaBear::ZERO => (p, Some(z.idx)),
        tail => panic!("unexpected instructions after completion {tail:?}"),
    };
    let mut digest_ops = &ops[usize::from(normalize_mode)..];
    let (words, digest) = shrink::sponge(&mut digest_ops, &checked);
    assert_eq!(checked.digest.map(|r| r.idx), digest.map(|r| r.idx));
    (
        slot(&checked, arg),
        commit_expr(&checked, commit, zero),
        words,
    )
}

fn run_guard() -> (usize, u32) {
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Shrink);
    let slots = std::array::from_fn(|_| b.uninit());
    shrink(&mut b, slots);
    match b.into_operations().vec.as_slice() {
        [DslIr::AssertEqFI(x, k)] => (slot(slots.as_slice().borrow(), *x), k.as_canonical_u32()),
        ops => panic!("unexpected shrink guard {ops:?}"),
    }
}

fn boundary() {
    println!("def boundary (p : Row F) : BoundaryValues F where");
    macro_rules! scalar {
        ($($field:ident),+) => {
            $(println!("  {} := p {}", stringify!($field), COL.$field);)+
        };
    }
    macro_rules! words {
        ($($field:ident),+) => {
            $(let base = COL.$field[0];
            assert!(COL.$field.into_iter().eq(base..base + COL.$field.len()));
            println!("  {} i := p ⟨{} + i.val, by omega⟩", stringify!($field), base);)+
        };
    }
    scalar!(
        next_pc,
        start_shard,
        next_shard,
        contains_execution_shard,
        start_execution_shard,
        global_pow_witness
    );
    words!(
        start_reconstruct_deferred_digest,
        end_reconstruct_deferred_digest,
        deferred_proofs_digest,
        global_chain_start,
        global_chain_end,
        global_h_star,
        global_sum
    );
}

pub fn run() {
    use PublicValuesOutputDigest::*;
    let regular = caller(None, true);
    assert_eq!(regular, caller(None, false));
    let modes = [
        ("normalize", regular),
        ("reduce", caller(Some(Reduce), false)),
        ("root", caller(Some(Root), false)),
        ("reduceToRoot", caller(Some(ReduceToRoot), false)),
        ("statement", caller(Some(ReduceToRootStatement), false)),
    ];
    assert_eq!(N, 248);
    println!(
        "-- Generated by scripts/recursion/callers.rs from the pinned Ziren builder.\nmodule\n"
    );
    println!("public import Spec.Ziren.PublicValues\n\n@[expose] public section\n");
    println!("namespace zkm_recursion_circuit.machine\nopen Spec.Ziren\n\nvariable {{F : Type}}\n");
    boundary();
    println!("\ndef checkedFlag (m : Caller) (p : Row F) : F :=\n  match m with");
    for (name, (arg, _, _)) in &modes {
        println!("  | .{name} => p {arg}");
    }
    println!("\ndef commit [Zero F] (m : Caller) (p : Row F) : Row F :=\n  match m with");
    for (name, (_, expr, _)) in &modes {
        println!("  | .{name} => {expr}");
    }
    let (i, k) = run_guard();
    println!("\ndef shrinkGuard [One F] (p : Row F) : Prop := p {i} = {k}");
    println!("\ndef rootGuard [One F] (g : RootCheck) (p : Row F) : Prop :=\n  match g with");
    println!("  | .shrink => shrinkGuard p");
    // @host
    println!("\nend zkm_recursion_circuit.machine");
    eprintln!(
        "PASS callers, two Normalize shapes, four Compose modes, {N} slots each, Shrink guard"
    );
    shrink::render(&modes);
    fold::run();
    keys::run();
    programs::run();
    shard::run();
    binding::run();
    reduction::run();
    bounds::run();
    sumcheck::run();
    duplex::run();
    logup::run();
    top::run();
    leaves::run();
    skip::run();
    zero::run();
    bounds::heights();
    area::run();
    prefix::run();
    branch::run();
    stack::run();
    whir::run();
}

pub(crate) fn observe(id: u32) {
    programs::observe(id);
}
