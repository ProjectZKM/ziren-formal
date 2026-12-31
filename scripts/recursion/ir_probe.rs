//! Standalone probe for the aggregation cut. No other machine probes are loaded.
use crate::{hash::FieldHasherVariable, CircuitConfig, KoalaBearFriParametersVariable};
use p3_field::PrimeCharacteristicRing;
use p3_koala_bear::KoalaBear;
use std::borrow::{Borrow, BorrowMut};
use zkm_pcs::koala_bear_poseidon2::KoalaBearPoseidon2;
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::{
    config::InnerConfig,
    ir::{Builder, DslIr, Felt},
};
use zkm_recursion_core::air::{
    RecursionPublicValues, RECURSION_PUBLIC_VALUES_COL_MAP as COL, RECURSIVE_PROOF_NUM_PV_ELTS as N,
};

mod builder_ir;
mod fold;
mod sponge;
type Reg = Felt<KoalaBear>;
type Row = RecursionPublicValues<Reg>;

fn slot(row: &Row, r: Reg) -> usize {
    row.as_array().iter().position(|x| x.idx == r.idx).unwrap()
}

pub fn run() {
    match std::env::args().nth(1) {
        Some(n) => fold::trace(n.parse().unwrap()),
        None => fold::run(),
    }
}
