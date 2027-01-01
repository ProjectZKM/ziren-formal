//! Export the constraints and lookups of the SHA-256 and Keccak chips of the core machine.
//! The symbolic builders are the ones the pinned machine uses for its own chips.
use std::{collections::BTreeSet, sync::Arc};

mod symbolic;
use symbolic::{affine, Printer, F};

use zkm_core_machine::MipsAir;
use zkm_pcs::{
    air::{capture_machine_constraints, LookupScope, MachineAir},
    Lookup, LookupKind,
};

const CHIPS: [&str; 6] = [
    "ShaExtend",
    "ShaExtendControl",
    "ShaCompress",
    "ShaCompressControl",
    "KeccakSponge",
    "KeccakSpongeControl",
];

/// A Rust variant name as a Lean constructor.
fn constructor(name: String) -> String {
    let mut chars = name.chars();
    let first = chars.next().expect("empty name").to_ascii_lowercase();
    format!(".{first}{}", chars.as_str())
}

fn lookups(name: &str, lookups: &[Lookup<F>]) {
    println!("def {name} (p m : Nat → K) : List (Lookup K) := [");
    let rows: Vec<_> = lookups
        .iter()
        .map(|l| {
            let values: Vec<_> = l.values.iter().map(affine).collect();
            assert!(l.scope == LookupScope::Local, "unsupported scope");
            format!(
                "  ⟨{}, [{}], {}⟩",
                constructor(format!("{:?}", l.kind)),
                values.join(", "),
                affine(&l.multiplicity)
            )
        })
        .collect();
    println!("{}]\n", rows.join(",\n"));
}

fn main() {
    let chips = MipsAir::<F>::chips();
    let chained: BTreeSet<_> = chips
        .iter()
        .filter(|c| {
            let all = [&c.sends, &c.receives, &c.deferred_sends, &c.deferred_receives];
            all.iter().any(|ls| ls.iter().any(|l| l.kind == LookupKind::PrecompileChain))
        })
        .map(|c| c.name())
        .collect();
    assert_eq!(chained, CHIPS.iter().map(|n| n.to_string()).collect(), "chain users");
    for name in CHIPS {
        let mut found = chips.iter().filter(|c| c.name() == name);
        let (Some(chip), None) = (found.next(), found.next()) else {
            panic!("expected one {name} chip")
        };
        assert!(chip.deferred_sends.is_empty() && chip.deferred_receives.is_empty());
        let captured = capture_machine_constraints(&chip.air);
        assert!(captured.extension_constraints().is_empty());
        assert_eq!(p3_air::BaseAir::<F>::preprocessed_width(&chip.air), 0);
        let mut printer = Printer::new(true);
        let roots: Vec<_> = captured
            .base_constraints()
            .iter()
            .cloned()
            .map(Arc::new)
            .collect();
        let roots: Vec<_> = roots.iter().map(|e| printer.intern(e)).collect();
        let rows: Vec<_> = roots
            .into_iter()
            .map(|i| format!("  {}", printer.print(i)))
            .collect();
        println!("-- FILE {name}");
        println!(
            "/-- {} main columns and {} constraints. -/",
            p3_air::BaseAir::<F>::width(&chip.air),
            rows.len()
        );
        println!("def constraints (p m v : Nat → K) : List K :=");
        for line in &printer.lines {
            println!("  {line}");
        }
        println!("  [\n{}]\n", rows.join(",\n"));
        lookups("sends", &chip.sends);
        lookups("receives", &chip.receives);
    }
    eprintln!("PASS the six hash chips are the only users of the PrecompileChain bus");
    eprintln!("PASS the hash chips have main columns, base constraints and local lookups only");
}
