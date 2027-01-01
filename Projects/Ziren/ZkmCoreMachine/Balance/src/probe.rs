//! Runs inside a temporary copy of the pinned `zkm-picus` crate as an example.
//! It prints the kind, scope, direction and number of values of every lookup of the core
//! machine, of the lookups that `eval_public_values` adds for the public values of a shard,
//! and the seed dimension of the cross-shard challenge.
use p3_air::AirBuilder;
use p3_field::PrimeCharacteristicRing;
use p3_koala_bear::KoalaBear;
use zkm_core_machine::MipsAir;
use zkm_pcs::{
    air::{eval_public_values, AirLookup, LookupScope, MachineAir, MessageBuilder},
    koala_bear_poseidon2::KoalaBearPoseidon2,
    Lookup, PairWindow, ZKM_PROOF_NUM_PV_ELTS,
};

type F = KoalaBear;

fn scope(scope: LookupScope) -> &'static str {
    match scope {
        LookupScope::Local => "local",
        LookupScope::Global => "global",
    }
}

fn lookups(chip: &str, direction: &str, place: &str, lookups: &[Lookup<F>]) {
    for l in lookups {
        assert_eq!(l.argument_index(), l.kind as usize);
        println!(
            "LOOKUP {chip} {direction} {} {} {} {place} {}",
            l.kind as usize,
            l.kind,
            scope(l.scope),
            l.values.len()
        );
    }
}

/// Records the messages of `eval_public_values`. Every public value is one, so the
/// multiplicities are the constants the function passes.
struct Recorder {
    public_values: Vec<F>,
}

impl AirBuilder for Recorder {
    type F = F;
    type Expr = F;
    type Var = F;
    type PreprocessedWindow = PairWindow<'static, F>;
    type MainWindow = PairWindow<'static, F>;
    type PublicVar = F;
    type PeriodicVar = F;

    fn main(&self) -> Self::MainWindow {
        unimplemented!("no main trace")
    }

    fn preprocessed(&self) -> &Self::PreprocessedWindow {
        unimplemented!("no preprocessed trace")
    }

    fn is_first_row(&self) -> Self::Expr {
        unimplemented!("no rows")
    }

    fn is_last_row(&self) -> Self::Expr {
        unimplemented!("no rows")
    }

    fn is_transition(&self) -> Self::Expr {
        unimplemented!("no rows")
    }

    fn assert_zero<I: Into<Self::Expr>>(&mut self, _x: I) {
        panic!("eval_public_values asserts a constraint");
    }

    fn public_values(&self) -> &[Self::PublicVar] {
        &self.public_values
    }
}

impl Recorder {
    fn record(&self, direction: &str, message: AirLookup<F>, at: LookupScope) {
        assert_eq!(message.multiplicity, F::ONE, "a public lookup with another multiplicity");
        println!(
            "PUBLIC {direction} {} {} {} {}",
            message.kind as usize,
            message.kind,
            scope(at),
            message.values.len()
        );
    }
}

impl MessageBuilder<AirLookup<F>> for Recorder {
    fn send(&mut self, message: AirLookup<F>, scope: LookupScope) {
        self.record("send", message, scope);
    }

    fn receive(&mut self, message: AirLookup<F>, scope: LookupScope) {
        self.record("receive", message, scope);
    }
}

fn main() {
    let machine = MipsAir::<F>::machine(KoalaBearPoseidon2::default());
    assert!(!machine.has_global_lookups(), "a shard proof holds a global lookup");
    assert!(machine.defers_global_lookups());
    assert!(machine.has_public_value_buses());
    for chip in machine.chips() {
        let name = chip.name();
        assert!(!name.contains(' '));
        lookups(&name, "send", "shard", chip.sends());
        lookups(&name, "receive", "shard", chip.receives());
        lookups(&name, "send", "deferred", &chip.deferred_sends);
        lookups(&name, "receive", "deferred", &chip.deferred_receives);
        for l in chip.sends().iter().chain(chip.receives()) {
            assert!(!l.is_global());
        }
        for l in chip.deferred_sends.iter().chain(&chip.deferred_receives) {
            assert!(l.is_global());
        }
    }
    eval_public_values(&mut Recorder { public_values: vec![F::ONE; ZKM_PROOF_NUM_PV_ELTS] });
    println!("GLOBALDIM {}", machine.global_beta_seed_dim());
}
