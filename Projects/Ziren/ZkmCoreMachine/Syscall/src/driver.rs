//! Runs inside a temporary copy of the pinned `zkm-picus` crate as an example.
//! It prints every interaction of the SyscallInstrs row outside the Byte bus after the
//! specialization of the extractor, the State interactions of `eval_public_values`, the
//! position of each public value and the variable that the extractor gives to the first one.
use std::borrow::Borrow;
use std::collections::BTreeMap;

use p3_air::symbolic::{BaseEntry, BaseLeaf, SymbolicExpression};
use p3_air::{BaseAir, PairCol, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use zkm_core_machine::MipsAir;
use zkm_pcs::{
    air::{eval_public_values, LookupScope, PublicValues, ZKM_PROOF_NUM_PV_ELTS},
    LookupKind, MachineAir, Word,
};
use zkm_picus::{
    pcl::{set_field_modulus, Felt},
    picus_builder::{build_selector_env, PicusBuilder},
};

const PRIME: u64 = 0x7f00_0001;
const CHIP: &str = "SyscallInstrs";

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

/// One public value or one constant.
fn public(e: &SymbolicExpression<Felt>) -> String {
    match e {
        SymbolicExpression::Leaf(BaseLeaf::Constant(c)) => c.as_canonical_u32().to_string(),
        SymbolicExpression::Leaf(BaseLeaf::Variable(v)) => {
            assert!(matches!(v.entry, BaseEntry::Public), "row variable in a public interaction");
            format!("pv:{}", v.index)
        }
        _ => panic!("compound expression in a State endpoint"),
    }
}

fn main() {
    let _ = set_field_modulus(PRIME);
    let chips = MipsAir::<Felt>::chips();
    let chip = chips.iter().find(|c| c.name() == CHIP).expect("chip");
    let info = chip.picus_info();
    assert!(info.selector_indices.is_empty(), "selector in {CHIP}");
    let env = build_selector_env(&info, None, true);
    assert_eq!(env.len(), 1, "expected the specialization of is_real alone");

    let layout = PicusBuilder::new(chip.air.width(), chip.preprocessed_width()).layout;
    println!("BASE {} {}", layout.public(0), layout.num_public);

    for (direction, lookups) in [("SEND", chip.sends()), ("RECV", chip.receives())] {
        for lookup in lookups {
            let kind = match lookup.kind {
                LookupKind::Program => "program",
                LookupKind::State => "state",
                LookupKind::Memory => "memory",
                LookupKind::SyscallHalves => "syscall",
                LookupKind::SyscallResult => "result",
                LookupKind::CommitChain => "chain",
                LookupKind::Byte => continue,
                _ => panic!("unexpected interaction of {CHIP}"),
            };
            assert!(matches!(lookup.scope, LookupScope::Local));
            let fields: Vec<_> = std::iter::once(&lookup.multiplicity)
                .chain(&lookup.values)
                .map(|e| affine(e, &env))
                .collect();
            println!("{direction} {CHIP} {kind} {}", fields.join(" "));
        }
    }

    let mut builder = PicusBuilder::new(1, 1);
    eval_public_values(&mut builder);
    assert!(builder.constraints.is_empty(), "constraint in eval_public_values");
    for (direction, lookups) in [("SEND", &builder.sends), ("RECV", &builder.receives)] {
        for (lookup, scope) in lookups {
            assert!(matches!(scope, LookupScope::Local));
            match lookup.kind {
                LookupKind::State => {}
                LookupKind::MemoryGlobalInitControl | LookupKind::MemoryGlobalFinalizeControl => {
                    continue
                }
                _ => panic!("unexpected interaction of eval_public_values"),
            }
            let fields: Vec<_> =
                std::iter::once(&lookup.multiplicity).chain(&lookup.values).map(public).collect();
            println!("ENDPOINT {direction} state {}", fields.join(" "));
        }
    }

    let index: [usize; ZKM_PROOF_NUM_PV_ELTS] = core::array::from_fn(|i| i);
    let pv: &PublicValues<Word<usize>, usize> = index.as_slice().borrow();
    let words: Vec<String> = pv
        .committed_value_digest
        .iter()
        .map(|w| w.0.iter().map(usize::to_string).collect::<Vec<_>>().join(","))
        .collect();
    println!("PUBLIC committed_value_digest {}", words.join(" "));
    let deferred: Vec<String> = pv.deferred_proofs_digest.iter().map(usize::to_string).collect();
    println!("PUBLIC deferred_proofs_digest {}", deferred.join(" "));
    for (name, i) in [
        ("start_pc", pv.start_pc),
        ("next_pc", pv.next_pc),
        ("exit_code", pv.exit_code),
        ("shard", pv.shard),
        ("execution_shard", pv.execution_shard),
        ("initial_timestamp", pv.initial_timestamp),
        ("last_timestamp", pv.last_timestamp),
        ("start_next_pc", pv.start_next_pc),
        ("next_next_pc", pv.next_next_pc),
    ] {
        println!("PUBLIC {name} {i}");
    }
}
