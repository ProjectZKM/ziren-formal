//! Runs inside a temporary copy of the pinned `zkm-picus` crate as an example.
//! It prints the Memory and Syscall messages of every module of the named chips after the
//! selector specialization of the extractor, and the syscall numbers of the precompiles. A base
//! field chip has an unmarked subtraction flag. Its module is the one of subtraction.rs.
use std::collections::BTreeMap;

use p3_air::{PairCol, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use zkm_core_executor::syscalls::SyscallCode;
use zkm_core_machine::MipsAir;
use zkm_pcs::{air::LookupScope, MachineAir};
use zkm_picus::{
    pcl::{set_field_modulus, Felt},
    picus_builder::build_selector_env,
};

const PRIME: u64 = 0x7f00_0001;

/// The number in the syscall messages of a code. A later `SyscallCode` has a method of this name,
/// which Rust prefers to the trait. Before that the messages carry `syscall_id`.
trait MessageNumber {
    fn lookup_id(self) -> u32;
}

impl MessageNumber for SyscallCode {
    fn lookup_id(self) -> u32 {
        self.syscall_id()
    }
}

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
        SyscallCode::U256_SHL,
        SyscallCode::U256_SHR,
        SyscallCode::U256_SAR,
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
        SyscallCode::BN254_FP_ADD,
        SyscallCode::BN254_FP_SUB,
        SyscallCode::BN254_FP_MUL,
        SyscallCode::BN254_FP2_ADD,
        SyscallCode::BN254_FP2_SUB,
        SyscallCode::BN254_FP2_MUL,
        SyscallCode::BLS12381_FP_ADD,
        SyscallCode::BLS12381_FP_SUB,
        SyscallCode::BLS12381_FP_MUL,
        SyscallCode::BLS12381_FP2_ADD,
        SyscallCode::BLS12381_FP2_SUB,
        SyscallCode::BLS12381_FP2_MUL,
    ] {
        let number = code.lookup_id();
        let source = if number == code.syscall_id() { "syscall_id" } else { "lookup_id" };
        println!("ID {code:?} {number} {source}");
    }
    let chips = MipsAir::<Felt>::chips();
    for name in &names {
        let chip = chips.iter().find(|c| c.name() == *name).expect("chip");
        let info = chip.picus_info();
        let mut modules = Vec::new();
        for (column, selector) in &info.selector_indices {
            // The extractor writes no module for a selector value that the chip excludes.
            if !chip.picus_selector_specialization_allowed(selector) {
                continue;
            }
            let env = build_selector_env(&info, Some(*column), true);
            modules.push((format!("{name}_{selector}"), env));
        }
        if name.ends_with("FpOpAssign") {
            let mut info = info.clone();
            assert!(info.selector_indices.iter().all(|(_, selector)| selector != "is_sub"));
            let column = info.name_to_colrange["is_sub"].0;
            info.selector_indices.push((column, "is_sub".to_string()));
            modules.push((format!("{name}_is_sub"), build_selector_env(&info, Some(column), true)));
        }
        if modules.is_empty() {
            modules.push((name.clone(), build_selector_env(&info, None, true)));
        }
        for (module, env) in modules {
            for (direction, lookups) in [("send", chip.sends()), ("receive", chip.receives())] {
                for lookup in lookups {
                    // By name, since later versions have a kind for the calls in 16-bit halves.
                    let kind = match lookup.kind.to_string().as_str() {
                        "Memory" => "memory",
                        "Syscall" | "SyscallHalves" => "syscall",
                        "Byte" => continue,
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
