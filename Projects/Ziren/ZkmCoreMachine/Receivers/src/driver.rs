//! Runs inside a temporary copy of the pinned `zkm-picus` crate as an example.
//! It prints every interaction of the SyscallCore, SyscallPrecompile and SysLinux rows outside
//! the Byte bus, with its scope, after the specialization of the extractor. For every other chip
//! that receives a call it prints the kind, the number of values, the identifier and the last
//! value, and it stops when another chip than SyscallInstrs uses the three buses in another way.
//! It also prints the codes that the executor accepts.
use std::collections::BTreeMap;

use p3_air::{PairCol, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use zkm_core_executor::syscalls::default_syscall_map;
use zkm_core_machine::MipsAir;
use zkm_pcs::{air::LookupScope, LookupKind, MachineAir};
use zkm_picus::{
    pcl::{set_field_modulus, Felt},
    picus_builder::build_selector_env,
};

const PRIME: u64 = 0x7f00_0001;
const CHIPS: [&str; 3] = ["SyscallCore", "SyscallPrecompile", "SysLinux"];

/// `constant;column*weight;...` after substituting the specialized columns.
fn affine(e: &VirtualPairCol<Felt>, env: &BTreeMap<usize, u64>) -> String {
    let mut constant = e.constant_term();
    let mut weights = BTreeMap::new();
    for (column, weight) in e.column_weights() {
        let PairCol::Main(i) = column else { panic!("preprocessed column in an interaction") };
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
    let _ = set_field_modulus(PRIME);
    let chips = MipsAir::<Felt>::chips();
    for name in CHIPS {
        let chip = chips.iter().find(|c| c.name() == name).expect("chip");
        let info = chip.picus_info();
        assert!(info.selector_indices.is_empty(), "selector in {name}");
        let env = build_selector_env(&info, None, true);
        assert_eq!(env.len(), 1, "expected the specialization of is_real alone");
        for (direction, lookups) in [("SEND", chip.sends()), ("RECV", chip.receives())] {
            for lookup in lookups {
                let kind = match lookup.kind {
                    LookupKind::Memory => "memory",
                    LookupKind::Syscall => "syscall",
                    LookupKind::SyscallHalves => "halves",
                    LookupKind::SyscallResult => "result",
                    LookupKind::Byte => continue,
                    _ => panic!("unexpected interaction of {name}"),
                };
                let scope = match lookup.scope {
                    LookupScope::Local => "local",
                    LookupScope::Global => "global",
                };
                let fields: Vec<_> = std::iter::once(&lookup.multiplicity)
                    .chain(&lookup.values)
                    .map(|e| affine(e, &env))
                    .collect();
                println!("{direction} {name} {scope} {kind} {}", fields.join(" "));
            }
        }
    }

    let raw = BTreeMap::new();
    for chip in chips.iter().filter(|c| !CHIPS.contains(&c.name().as_str())) {
        let name = chip.name();
        let calls = |k: LookupKind| matches!(k, LookupKind::Syscall | LookupKind::SyscallHalves);
        let on_bus = |k: LookupKind| calls(k) || matches!(k, LookupKind::SyscallResult);
        let chain = |k: LookupKind| matches!(k, LookupKind::CommitChain);
        let uses = chip.sends().iter().chain(chip.receives()).any(|l| chain(l.kind));
        assert_eq!(uses, name == "SyscallInstrs", "commit chain of {name}");
        if name == "SyscallInstrs" {
            assert!(!chip.receives().iter().any(|l| on_bus(l.kind)), "receive of {name}");
            continue;
        }
        assert!(!chip.sends().iter().any(|l| on_bus(l.kind)), "send of {name}");
        for lookup in chip.receives().iter().filter(|l| on_bus(l.kind)) {
            assert!(calls(lookup.kind), "result received by {name}");
            assert!(matches!(lookup.scope, LookupScope::Local), "global receive of {name}");
            let (id, last) = (&lookup.values[2], lookup.values.last().expect("value"));
            println!(
                "OTHER {name} {:?} {} {} {}",
                lookup.kind,
                lookup.values.len(),
                affine(id, &raw),
                affine(last, &raw)
            );
        }
    }

    let mut codes: Vec<_> = default_syscall_map().keys().copied().collect();
    codes.sort_by_key(|code| *code as u32);
    for code in codes {
        println!("CODE {} {} {}", code as u32, code.should_send(), code.lookup_id());
    }
}
