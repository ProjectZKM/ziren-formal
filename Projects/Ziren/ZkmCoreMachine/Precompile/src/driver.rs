//! Runs inside a temporary copy of the pinned `zkm-picus` crate as an example.
//! It prints the Memory and Syscall messages of every module of the named chips after the
//! selector specialization of the extractor, and the syscall numbers of the precompiles.
use std::collections::BTreeMap;

use p3_air::{PairCol, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use zkm_core_executor::syscalls::SyscallCode;
use zkm_core_machine::MipsAir;
use zkm_pcs::{air::LookupScope, LookupKind, MachineAir};
use zkm_picus::{
    pcl::{set_field_modulus, Felt},
    picus_builder::build_selector_env,
};

const PRIME: u64 = 0x7f00_0001;

/// `constant;column*weight;...` after substituting the specialized columns.
fn affine(e: &VirtualPairCol<Felt>, env: &BTreeMap<usize, u64>) -> String {
    let mut constant = e.constant_term();
    let mut weights = BTreeMap::new();
    for (column, weight) in e.column_weights() {
        let PairCol::Main(i) = column else { panic!("preprocessed column in a message") };
        match env.get(i) {
            Some(v) => constant += *weight * Felt::from_u64(*v),
            None => *weights.entry(*i).or_insert(Felt::ZERO) += *weight,
        }
    }
    let mut out = constant.as_canonical_u32().to_string();
    for (i, weight) in weights.into_iter().filter(|(_, w)| *w != Felt::ZERO) {
        out += &format!(";{i}*{}", weight.as_canonical_u32());
    }
    out
}

fn main() {
    let names: Vec<String> = std::env::args().skip(1).collect();
    let _ = set_field_modulus(PRIME);
    for code in [
        SyscallCode::U256_COPY,
        SyscallCode::U256_SWAP,
        SyscallCode::U256_SET,
        SyscallCode::U256_REVCOPY,
        SyscallCode::U256_ADD,
        SyscallCode::U256_SUB,
        SyscallCode::U256_AND,
        SyscallCode::U256_OR,
        SyscallCode::U256_XOR,
        SyscallCode::U256_NOT,
        SyscallCode::U256_LT,
        SyscallCode::U256_GT,
        SyscallCode::U256_SLT,
        SyscallCode::U256_SGT,
        SyscallCode::U256_EQ,
        SyscallCode::U256_ISZERO,
        SyscallCode::UINT256_MUL,
        SyscallCode::U256XU2048_MUL,
        SyscallCode::ED_ADD,
        SyscallCode::ED_DECOMPRESS,
        SyscallCode::SECP256K1_ADD,
        SyscallCode::SECP256K1_DOUBLE,
        SyscallCode::SECP256K1_DECOMPRESS,
        SyscallCode::SECP256R1_ADD,
        SyscallCode::SECP256R1_DOUBLE,
        SyscallCode::SECP256R1_DECOMPRESS,
        SyscallCode::BN254_ADD,
        SyscallCode::BN254_DOUBLE,
        SyscallCode::BLS12381_ADD,
        SyscallCode::BLS12381_DOUBLE,
        SyscallCode::BLS12381_DECOMPRESS,
    ] {
        println!("ID {code:?} {}", code.syscall_id());
    }
    let chips = MipsAir::<Felt>::chips();
    for name in &names {
        let chip = chips.iter().find(|c| c.name() == *name).expect("chip");
        let info = chip.picus_info();
        let mut modules = Vec::new();
        for (column, selector) in &info.selector_indices {
            assert!(chip.picus_selector_specialization_allowed(selector));
            let env = build_selector_env(&info, Some(*column), true);
            modules.push((format!("{name}_{selector}"), env));
        }
        if modules.is_empty() {
            modules.push((name.clone(), build_selector_env(&info, None, true)));
        }
        for (module, env) in modules {
            for (direction, lookups) in [("send", chip.sends()), ("receive", chip.receives())] {
                for lookup in lookups {
                    let kind = match lookup.kind {
                        LookupKind::Memory => "memory",
                        LookupKind::Syscall => "syscall",
                        LookupKind::Byte => continue,
                        _ => panic!("unexpected message of {name}"),
                    };
                    assert!(matches!(lookup.scope, LookupScope::Local));
                    let fields: Vec<_> = std::iter::once(&lookup.multiplicity)
                        .chain(&lookup.values)
                        .map(|e| affine(e, &env))
                        .collect();
                    println!("BUS {module} {direction} {kind} {}", fields.join(" "));
                }
            }
        }
    }
}
