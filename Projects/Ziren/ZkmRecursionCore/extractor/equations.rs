//! Build Normalize, Compose, Deferred and Shrink programs on dummy proofs with the recorded verifier,
//! and write for each shard proof that a program verifies the builder operations of the
//! LogUp and zerocheck phases, the registers that these phases read, and the tables of the
//! constraint folding of every chip.
use std::{collections::BTreeMap, fs, path::Path};

use p3_air::{AirBuilder, PairCol, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::KoalaBear;
use zkm_core_machine::{cluster::ShardClusters, MipsAir};
use zkm_pcs::{
    air::{
        eval_public_values, AirLookup, LookupScope, MachineAir, MessageBuilder,
        ZKM_PROOF_NUM_PV_ELTS,
    },
    folder::PairWindow,
    koala_bear_poseidon2::{KoalaBearPoseidon2, KoalaBearPoseidon2Compress},
    shape::OrderedShape,
    Chip, Lookup,
};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_circuit::{
    formal_log::take,
    machine::{
        verify_compress_jagged, verify_core_jagged, verify_deferred_jagged, verify_wrap_jagged,
        PublicValuesOutputDigest, ZKMCompressWithVkeyShape, ZKMCompressWitnessValues,
        ZKMCoreWitnessValues, ZKMDeferredShape, ZKMDeferredWitnessValues, ZKMWrapWitnessValues,
    },
    witness::Witnessable,
};
use zkm_recursion_compiler::{
    config::InnerConfig,
    ir::{Builder, DslIr},
};
use zkm_recursion_core::{
    machine::RecursionAir, shape::RecursionShapeConfig, VK_MERKLE_TREE_HEIGHT,
};

mod folders;
mod print;
mod shapes;
use print::{operation, Op, F};

type Air = RecursionAir<F, 3>;

/// The rows of each chip of the core shard that a Normalize program verifies.
const ROWS: usize = 32;

fn flat<'a>(ops: &'a [Op], out: &mut Vec<&'a Op>) {
    for op in ops {
        match op {
            DslIr::Parallel(blocks) => blocks.iter().for_each(|b| flat(&b.ops.vec, out)),
            _ => out.push(op),
        }
    }
}

/// The regions of a shard proof. The last one is the opening, which is not written. The
/// operations before the first region of a proof and after the opening of the previous one are
/// kept as its start, without the hints.
const REGIONS: [&str; 4] =
    ["verify_logup_gkr", "verify_zerocheck", "verify_trusted_evaluations", "whir_open"];

/// Write an operation to the region in which it lies.
fn mark(open: &[Option<usize>], op: &Op, start: &mut Vec<String>, out: &mut [[Vec<String>; 4]]) {
    match open.iter().flatten().next_back() {
        Some(k) if *k < 3 => operation(op, &mut out.last_mut().unwrap()[*k]),
        Some(_) => {}
        None => {
            if !matches!(op, DslIr::CircuitV2HintExts(_) | DslIr::CircuitV2HintFelts(_)) {
                operation(op, start)
            }
        }
    }
}

/// The operations of the first three regions of each proof, with the markers inside them.
fn phases(ops: &[Op]) -> Vec<[Vec<String>; 4]> {
    let mut all = vec![];
    flat(ops, &mut all);
    let mut open: Vec<Option<usize>> = vec![];
    let mut out: Vec<[Vec<String>; 4]> = vec![];
    let mut start: Vec<String> = vec![];
    for op in all {
        match op {
            DslIr::CycleTrackerV2Enter(name) => {
                mark(&open, op, &mut start, &mut out);
                open.push(REGIONS.iter().position(|x| x == name));
                if name == REGIONS[0] {
                    out.push(Default::default());
                    out.last_mut().unwrap()[3] = std::mem::take(&mut start);
                }
            }
            DslIr::CycleTrackerV2Exit => {
                open.pop().expect("an exit without a region");
                mark(&open, op, &mut start, &mut out);
            }
            _ => mark(&open, op, &mut start, &mut out),
        }
    }
    out
}

fn emit(dir: &Path, name: &str, b: Builder<InnerConfig>) {
    let ops = b.into_operations();
    let shards = phases(&ops.vec);
    let mut log = vec![];
    for line in take() {
        if line == "shard" {
            log.push(vec![]);
        }
        log.last_mut().expect("a record outside a shard").push(line);
    }
    assert_eq!(shards.len(), log.len(), "{name}: the records and the phases differ");
    for (i, ([logup, zero, jagged, start], log)) in shards.iter().zip(&log).enumerate() {
        let stem = format!("{name}.{}", i + 1);
        fs::write(dir.join(format!("{stem}.logup")), logup.join("\n") + "\n").unwrap();
        fs::write(dir.join(format!("{stem}.zero")), zero.join("\n") + "\n").unwrap();
        fs::write(dir.join(format!("{stem}.start")), start.join("\n") + "\n").unwrap();
        fs::write(dir.join(format!("{stem}.jagged")), jagged.join("\n") + "\n").unwrap();
        fs::write(dir.join(format!("{stem}.roles")), log.join("\n") + "\n").unwrap();
        eprintln!(
            "PASS {stem}: {} operations of LogUp, {} of the zerocheck and {} of the reduction",
            logup.len(),
            zero.len(),
            jagged.len()
        );
    }
}

fn children(arity: usize) -> ZKMCompressWithVkeyShape {
    let config = RecursionShapeConfig::<F, Air>::default();
    let mut shapes: Vec<OrderedShape> = config.get_all_shape_combinations(arity).next().unwrap();
    for s in shapes.iter_mut() {
        s.inner.sort();
    }
    ZKMCompressWithVkeyShape {
        compress_shape: shapes.into(),
        merkle_tree_height: VK_MERKLE_TREE_HEIGHT,
    }
}

/// The children of the pin classes `classes`, each at the dummy shape of its class, as the prover
/// enumerates them.
fn classes(classes: &[usize]) -> ZKMCompressWithVkeyShape {
    let config = RecursionShapeConfig::<F, Air>::default();
    let all: Vec<OrderedShape> =
        config.get_all_shape_combinations(1).map(|mut v| v.pop().unwrap()).collect();
    let mut shapes: Vec<OrderedShape> = classes.iter().map(|c| all[*c].clone()).collect();
    for s in shapes.iter_mut() {
        s.inner.sort();
    }
    ZKMCompressWithVkeyShape {
        compress_shape: shapes.into(),
        merkle_tree_height: VK_MERKLE_TREE_HEIGHT,
    }
}

fn compose(dir: &Path, arity: usize) {
    compose_shape(dir, &format!("compose{arity}"), &children(arity), false);
}

/// Compose, or with `root` the compose that closes the tree, whose flag is set.
fn compose_shape(dir: &Path, name: &str, shape: &ZKMCompressWithVkeyShape, root: bool) {
    let machine = Air::compress_machine(KoalaBearPoseidon2::default());
    let mut input = ZKMCompressWitnessValues::dummy::<Air>(&machine, shape);
    input.is_complete = root;
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let variable = input.read(&mut b);
    take();
    let rows = machine.max_log_row_count();
    verify_compress_jagged::<InnerConfig, KoalaBearPoseidon2, Air>(
        &mut b, variable, &machine, true, PublicValuesOutputDigest::Reduce, rows,
    );
    emit(dir, name, b);
}

fn deferred(dir: &Path, name: &str, shape: &ZKMCompressWithVkeyShape) {
    let machine = Air::compress_machine(KoalaBearPoseidon2Compress::default());
    let shape = ZKMDeferredShape::new(shape.compress_shape.clone(), VK_MERKLE_TREE_HEIGHT);
    let input = ZKMDeferredWitnessValues::dummy::<Air>(&machine, &shape);
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Deferred);
    let variable = input.read(&mut b);
    take();
    let rows = machine.max_log_row_count();
    verify_deferred_jagged::<InnerConfig, KoalaBearPoseidon2Compress, Air>(
        &mut b, variable, &machine, rows, true,
    );
    emit(dir, name, b);
}

fn shrink(dir: &Path) {
    let machine = Air::compress_machine(KoalaBearPoseidon2Compress::default());
    let input = ZKMWrapWitnessValues::dummy::<Air>(&machine, &children(1));
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Shrink);
    let variable = input.read(&mut b);
    take();
    let rows = machine.max_log_row_count();
    verify_wrap_jagged::<InnerConfig, KoalaBearPoseidon2Compress, Air>(
        &mut b, variable, &machine, true, rows, PublicValuesOutputDigest::Reduce,
    );
    emit(dir, "shrink", b);
}

fn normalize(dir: &Path, name: &str, chips: &[String]) {
    let machine = MipsAir::<F>::machine(KoalaBearPoseidon2::default());
    let rows: Vec<(String, usize)> = chips.iter().map(|c| (c.clone(), ROWS)).collect();
    let input = ZKMCoreWitnessValues::dummy_rows(&machine, &rows, false);
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Core);
    let variable = input.read(&mut b);
    take();
    let rows = machine.max_log_row_count();
    verify_core_jagged::<InnerConfig, KoalaBearPoseidon2, MipsAir<F>>(
        &mut b, variable, &machine, rows,
    );
    emit(dir, name, b);
}

/// A constant and weighted columns as numbers: the constant, the number of columns, and for
/// each column its trace (0 preprocessed, 1 main), its index and its weight.
fn form(f: &VirtualPairCol<F>) -> String {
    let n = |x: F| x.as_canonical_u32();
    let mut out = format!("{} {}", n(f.constant_term()), f.column_weights().len());
    for (column, weight) in f.column_weights() {
        let (side, i) = match column {
            PairCol::Preprocessed(i) => (0, i),
            PairCol::Main(i) => (1, i),
        };
        out += &format!(" {side} {i} {}", n(*weight));
    }
    out
}

/// The lookups of a chip, the sent ones first: direction, kind, number of values,
/// multiplicity and values.
fn lookups<A: MachineAir<F>>(chip: &Chip<F, A>) -> String {
    let line = |send: u32, l: &Lookup<F>| {
        assert!(!l.is_global(), "a shard proof holds a global lookup");
        let values: Vec<String> = l.values.iter().map(form).collect();
        let head = format!("{send} {} {}", l.argument_index(), values.len());
        format!("{head} {} {}\n", form(&l.multiplicity), values.join(" ")).trim_end().to_string()
    };
    let sent = chip.sends().iter().map(|l| line(1, l));
    sent.chain(chip.receives().iter().map(|l| line(0, l))).map(|x| x + "\n").collect()
}

/// Records the public lookups at given public values.
struct Recorder {
    publics: Vec<F>,
    messages: Vec<(u32, AirLookup<F>)>,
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

    fn is_first_row(&self) -> F {
        unimplemented!("no rows")
    }

    fn is_last_row(&self) -> F {
        unimplemented!("no rows")
    }

    fn is_transition(&self) -> F {
        unimplemented!("no rows")
    }

    fn assert_zero<I: Into<F>>(&mut self, _x: I) {
        panic!("eval_public_values asserts a constraint");
    }

    fn public_values(&self) -> &[F] {
        &self.publics
    }
}

impl MessageBuilder<AirLookup<F>> for Recorder {
    fn send(&mut self, message: AirLookup<F>, _scope: LookupScope) {
        self.messages.push((1, message));
    }

    fn receive(&mut self, message: AirLookup<F>, _scope: LookupScope) {
        self.messages.push((0, message));
    }
}

/// The lookups of the public values, whose values are affine: read from their values at zero
/// and at every unit vector. A public value is written as a main column.
fn public_lookups() -> String {
    let at = |one: Option<usize>| {
        let mut publics = vec![F::ZERO; ZKM_PROOF_NUM_PV_ELTS];
        if let Some(i) = one {
            publics[i] = F::ONE;
        }
        let mut b = Recorder { publics, messages: vec![] };
        eval_public_values(&mut b);
        b.messages
    };
    let origin = at(None);
    let units: Vec<_> = (0..ZKM_PROOF_NUM_PV_ELTS).map(|i| at(Some(i))).collect();
    let mut out = String::new();
    for (k, (send, message)) in origin.iter().enumerate() {
        out += &format!("{send} {} {}", message.kind as usize, message.values.len());
        let read = |m: &AirLookup<F>, j: usize| if j == 0 { m.multiplicity } else { m.values[j - 1] };
        for j in 0..=message.values.len() {
            let constant = read(message, j);
            let weights: Vec<String> = units
                .iter()
                .enumerate()
                .map(|(i, u)| (i, read(&u[k].1, j) - constant))
                .filter(|(_, w)| *w != F::ZERO)
                .map(|(i, w)| format!(" 1 {i} {}", w.as_canonical_u32()))
                .collect();
            out += &format!(" {} {}{}", constant.as_canonical_u32(), weights.len(), weights.concat());
        }
        out += "\n";
    }
    out
}

fn tables(dir: &Path) {
    fs::write(dir.join("public.lookups"), public_lookups()).unwrap();
    let mut all: BTreeMap<String, String> = BTreeMap::new();
    let core = MipsAir::<F>::machine(KoalaBearPoseidon2::default());
    for chip in core.chips() {
        let text =
            folders::folder::<InnerConfig, KoalaBearPoseidon2, _>(chip, RecursionProgramType::Core);
        all.insert(format!("core.{}", chip.name()), text);
        fs::write(dir.join(format!("core.{}.lookups", chip.name())), lookups(chip)).unwrap();
    }
    let compress = Air::compress_machine(KoalaBearPoseidon2::default());
    for chip in compress.chips() {
        let text = folders::folder::<InnerConfig, KoalaBearPoseidon2, _>(
            chip,
            RecursionProgramType::Compress,
        );
        all.insert(format!("compress.{}", chip.name()), text);
        fs::write(dir.join(format!("compress.{}.lookups", chip.name())), lookups(chip)).unwrap();
    }
    for (name, text) in all {
        fs::write(dir.join(format!("{name}.folder")), text).unwrap();
    }
}

/// Build one program. `compose_012` is Compose over children of the pin classes 0, 1 and 2,
/// `root_0` the compose that closes the tree over one child, `deferred_012` the Deferred program.
fn program(dir: &Path, name: &str) {
    let digits = |x: &str| -> Vec<usize> {
        x.chars().map(|c| c.to_digit(10).expect("a pin class") as usize).collect()
    };
    match name {
        "compose1" => compose(dir, 1),
        "compose2" => compose(dir, 2),
        "compose3" => compose(dir, 3),
        "shrink" => shrink(dir),
        _ if name.starts_with("compose_") => {
            compose_shape(dir, name, &classes(&digits(&name[8..])), false)
        }
        _ if name.starts_with("root_") => compose_shape(dir, name, &classes(&digits(&name[5..])), true),
        _ if name.starts_with("deferred_") => deferred(dir, name, &classes(&digits(&name[9..]))),
        _ => {
            let (name, chips) = name.split_once('=').expect("a program");
            let chips: Vec<String> = chips.split(',').map(str::to_string).collect();
            normalize(dir, name, &chips);
        }
    }
}

fn run() {
    let args: Vec<String> = std::env::args().collect();
    let dir = Path::new(&args[1]);
    let mut programs = vec![];
    for name in &args[2..] {
        match name.as_str() {
            "tables" => tables(dir),
            "shapes" => shapes::write(&dir.join("shapes"), ROWS),
            "sets" => {
                let core = MipsAir::<KoalaBear>::machine(KoalaBearPoseidon2::default());
                for set in ShardClusters::<KoalaBear>::new().committed_chip_sets(&core) {
                    println!("{}", set.into_iter().collect::<Vec<_>>().join(" "));
                }
            }
            _ => programs.push(name.clone()),
        }
    }
    // The records are kept per thread, so the programs are built in parallel.
    let next = std::sync::Mutex::new(0);
    let workers = std::env::var("EQUATION_THREADS").ok().and_then(|x| x.parse().ok()).unwrap_or(4);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn_scoped(scope, || loop {
                    let i = {
                        let mut next = next.lock().unwrap();
                        *next += 1;
                        *next - 1
                    };
                    match programs.get(i) {
                        Some(name) => program(dir, name),
                        None => break,
                    }
                })
                .unwrap();
        }
    });
}

/// The terms of a large chip are deep.
fn main() {
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap();
    thread.join().unwrap();
}
