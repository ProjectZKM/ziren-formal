//! Runs inside a temporary copy of the pinned `zkm-picus` crate as an example.
//! It prints the Program, State and Memory interactions of every extracted module after the
//! same specialization, and the shape of the interaction of the Program chip.
use std::collections::BTreeMap;

use p3_air::{PairCol, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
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

/// One column with weight one and no constant, as `main:i` or `preprocessed:i`.
fn column(e: &VirtualPairCol<Felt>) -> String {
    assert_eq!(e.constant_term(), Felt::ZERO, "constant in the Program table");
    let [(column, weight)] = e.column_weights() else { panic!("expected one column") };
    assert_eq!(*weight, Felt::ONE, "weighted column in the Program table");
    match column {
        PairCol::Main(i) => format!("main:{i}"),
        PairCol::Preprocessed(i) => format!("preprocessed:{i}"),
    }
}

fn main() {
    let names: Vec<String> = std::env::args().skip(1).collect();
    let _ = set_field_modulus(PRIME);
    let chips = MipsAir::<Felt>::chips();

    let program = chips.iter().find(|c| c.name() == "Program").expect("Program chip");
    assert!(program.sends().is_empty(), "the Program chip sends");
    let [table] = program.receives() else { panic!("expected one Program receive") };
    assert!(matches!(table.kind, LookupKind::Program));
    assert!(matches!(table.scope, LookupScope::Local));
    let fields: Vec<_> =
        std::iter::once(&table.multiplicity).chain(&table.values).map(column).collect();
    println!("TABLE {}", fields.join(" "));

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
        if name == "CloClz" {
            // The CLO half has no selector. The Integer driver lowers it with this environment.
            let [(column, _)] = info.selector_indices[..] else { panic!("expected is_clz") };
            let mut env = build_selector_env(&info, None, true);
            assert_eq!(env.len(), 1, "expected is_real");
            assert!(env.insert(column, 0).is_none());
            modules.push(("CloClzClo_is_clo".to_string(), env));
        }
        for (module, env) in modules {
            for (direction, lookups) in [("SEND", chip.sends()), ("RECV", chip.receives())] {
                for lookup in lookups {
                    let kind = match lookup.kind {
                        LookupKind::Program => "program",
                        LookupKind::State => "state",
                        LookupKind::Memory => "memory",
                        LookupKind::Byte => continue,
                        _ => panic!("unexpected interaction of {name}"),
                    };
                    assert!(matches!(lookup.scope, LookupScope::Local));
                    let fields: Vec<_> = std::iter::once(&lookup.multiplicity)
                        .chain(&lookup.values)
                        .map(|e| affine(e, &env))
                        .collect();
                    println!("{direction} {module} {kind} {}", fields.join(" "));
                }
            }
        }
    }
}
