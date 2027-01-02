//! Build the whole outer circuit on a dummy wrap proof with the pinned verifier and write its
//! builder operations. The verifier is a copy with the records of
//! `ZkmRecursionCore/extractor/equations_log.rs`, which say which registers hold the proof.
//! Built as a binary in a temporary copy of zkm-recursion-circuit.
use std::{fs, io::Write, path::Path};

use p3_bn254_fr::Bn254;
use p3_field::PrimeCharacteristicRing;
use p3_koala_bear::KoalaBear;
use p3_symmetric::MerkleCap;
use zkm_pcs::{
    air::MachineAir,
    jagged_pcs::{jagged::JaggedPcsProof, jagged::JaggedPcsProofGeneric, JaggedCommitGeneric},
    shard_level::shard_proof::{EvaluationProof, JaggedShardProof},
    whir::{
        merkle::{LeafOpening, MerkleOpening},
        proof::WhirProof,
        stacked::StackedWhirProof,
    },
    Chip, InnerChallenge, SerializableDomain, StarkVerifyingKey, WhirRing,
};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_circuit::{
    dummy::dummy_jagged_shard_proof,
    formal_log::{push, take},
    hash::FieldHasherVariable,
    machine::{verify_wrap_jagged_core, PublicValuesOutputDigest},
    witness::Witnessable,
};
use zkm_recursion_compiler::{
    config::OuterConfig,
    constraints::ConstraintCompiler,
    ir::{Builder, DslIr},
};
use zkm_recursion_core::{
    machine::RecursionAir,
    stark::{KoalaBearPoseidon2Outer as OuterSC, OuterValMmcs},
};

mod folders;
mod lookups;
mod print;
use print::{constraint, operation, Op, F};

/// `WrapAir` of `crates/prover/src/lib.rs`.
type Air = RecursionAir<F, 9>;
type Root = MerkleCap<KoalaBear, [Bn254; 1]>;

fn root() -> Root {
    MerkleCap::new(vec![[Bn254::ZERO]])
}

/// Values of the template key that are easy to find in the operations.
const KEY: (u64, u32) = (987654321, 12345);

/// The bundle of a dummy proof with digests of one BN254 element in the place of eight field
/// elements. Every list keeps its length.
fn outer_bundle(b: JaggedPcsProof) -> JaggedPcsProofGeneric<OuterValMmcs> {
    let w = b.whir_proof.whir_proof;
    let whir = WhirProof {
        round_sumcheck_polys: w.round_sumcheck_polys,
        round_ood_answers: w.round_ood_answers,
        round_commitments: w.round_commitments.iter().map(|_| root()).collect(),
        round_query_openings: w
            .round_query_openings
            .into_iter()
            .map(|o| MerkleOpening {
                leaves: o
                    .leaves
                    .into_iter()
                    .map(|l| LeafOpening {
                        values: l.values,
                        proof: l.proof.iter().map(|_| [Bn254::ZERO]).collect(),
                    })
                    .collect(),
            })
            .collect(),
        final_poly: w.final_poly,
        final_sumcheck_polys: w.final_sumcheck_polys,
        folding_pow: w.folding_pow,
        final_pow: w.final_pow,
    };
    JaggedPcsProofGeneric {
        reduction: b.reduction,
        whir_proof: StackedWhirProof {
            whir_proof: whir,
            batch_evaluations: b.whir_proof.batch_evaluations,
            batch_grinding_witness: b.whir_proof.batch_grinding_witness,
        },
        y_per_chip: b.y_per_chip,
        commit: JaggedCommitGeneric {
            original_commitment: root(),
            chip_dims: b.commit.chip_dims,
            area: b.commit.area,
            log_stacking_height: b.commit.log_stacking_height,
        },
        packing: b.packing,
        jagged_eval: b.jagged_eval,
        preceding_commits: b.preceding_commits.iter().map(|_| root()).collect(),
    }
}

type Input = (StarkVerifyingKey<OuterSC>, JaggedShardProof<F, InnerChallenge>);

/// A key and a proof of the wrap machine with `rows` rows in every chip and zero values.
fn dummy(rows: usize) -> Input {
    let machine = Air::wrap_machine(OuterSC::default());
    let mut heights: Vec<(String, usize)> =
        machine.chips().iter().map(|c| (c.name(), rows)).collect();
    heights.sort();
    let chips: Vec<&Chip<F, Air>> = heights
        .iter()
        .map(|(n, _)| machine.chips().iter().find(|c| c.name() == *n).unwrap())
        .collect();
    let mut proof = dummy_jagged_shard_proof::<F, InnerChallenge, Air>(
        &chips,
        &heights,
        machine.max_log_row_count(),
        machine.pins_for_rows(&heights),
        <OuterSC as WhirRing>::WHIR_PROFILE,
        machine.global_round(),
    );
    let EvaluationProof::Bundle(bundle) = std::mem::take(&mut proof.evaluation_proof) else {
        panic!("a dummy proof without a bundle")
    };
    proof.evaluation_proof = EvaluationProof::Bytes(outer_bundle(bundle).to_bytes());
    let chip_information = chips
        .iter()
        .filter(|c| p3_air::BaseAir::<F>::preprocessed_width(**c) > 0)
        .map(|c| {
            let width = p3_air::BaseAir::<F>::preprocessed_width(*c);
            let domain = SerializableDomain { shift: F::ONE, log_size: rows.ilog2() as usize };
            (c.name(), domain, (width, rows))
        })
        .collect();
    let vk = StarkVerifyingKey {
        commit: MerkleCap::new(vec![[Bn254::from_u64(KEY.0)]]),
        pc_start: F::from_u32(KEY.1),
        chip_information,
        chip_ordering: heights.iter().enumerate().map(|(i, (n, _))| (n.clone(), i)).collect(),
    };
    (vk, proof)
}

/// The body of `build_outer_circuit` in `crates/prover/src/build.rs` outside the mode with an
/// immutable key. The witness of that function also holds the unused path of the key.
fn circuit(rows: usize) -> Builder<OuterConfig> {
    let machine = Air::wrap_machine(OuterSC::default());
    let (template_vk, proof) = dummy(rows);
    let heights = proof.chip_heights.clone();
    let mut builder = Builder::<OuterConfig>::new(RecursionProgramType::Wrap);
    let vks_and_proofs = vec![(template_vk.clone(), proof)].read(&mut builder);
    let vk = &vks_and_proofs.first().unwrap().0;
    let cap: &[_] = template_vk.commit.as_ref();
    let expected_commitment = [builder.eval(cap[0][0])];
    OuterSC::assert_digest_eq(&mut builder, expected_commitment, vk.commitment);
    builder.assert_felt_eq(vk.pc_start, template_vk.pc_start);
    let [(vk, proof)] = vks_and_proofs.try_into().ok().unwrap();
    take();
    push(format!("key {} {}", vk.commitment[0].idx, vk.pc_start.idx));
    verify_wrap_jagged_core::<OuterConfig, OuterSC, Air>(
        &mut builder,
        vk,
        proof,
        vec![heights],
        &machine,
        machine.max_log_row_count(),
        PublicValuesOutputDigest::Root,
        None,
    );
    builder
}

fn flat<'a>(ops: &'a [Op], out: &mut Vec<&'a Op>) {
    for op in ops {
        match op {
            DslIr::Parallel(blocks) => blocks.iter().for_each(|b| flat(&b.ops.vec, out)),
            _ => out.push(op),
        }
    }
}

/// The constraint folding and the lookups of every chip of the wrap machine.
fn tables(dir: &Path) {
    let machine = Air::wrap_machine(OuterSC::default());
    for chip in machine.chips() {
        let text = folders::folder::<OuterConfig, OuterSC, _>(chip, RecursionProgramType::Wrap);
        fs::write(dir.join(format!("wrap.{}.folder", chip.name())), text).unwrap();
        fs::write(dir.join(format!("wrap.{}.lookups", chip.name())), lookups::lookups(chip)).unwrap();
    }
}

fn write(path: std::path::PathBuf, lines: impl Iterator<Item = String>) {
    let mut file = std::io::BufWriter::new(fs::File::create(path).unwrap());
    for line in lines {
        writeln!(file, "{line}").unwrap();
    }
}

fn run() {
    let args: Vec<String> = std::env::args().collect();
    let dir = Path::new(&args[1]);
    let operations = circuit(32).into_operations();
    let mut all = vec![];
    flat(&operations.vec, &mut all);
    let mut lines = vec![];
    for op in &all {
        operation(op, &mut lines);
    }
    assert_eq!(lines.len(), all.len());
    let regions = all.iter().enumerate().filter_map(|(i, op)| match op {
        DslIr::CycleTrackerV2Enter(name) => Some(format!("{i} {name}")),
        DslIr::CycleTrackerV2Exit => Some(format!("{i} end")),
        _ => None,
    });
    write(dir.join("outer.regions"), regions);
    fs::write(dir.join("outer.roles"), take().join("\n") + "\n").unwrap();
    let count = all.len();
    write(dir.join("outer.ops"), lines.into_iter());
    let mut backend = ConstraintCompiler::<OuterConfig>::default();
    let constraints = backend.emit(operations);
    write(dir.join("outer.constraints"), constraints.iter().map(constraint));
    fs::write(dir.join("outer.next"), format!("{}\n", backend.allocator)).unwrap();
    tables(dir);
    eprintln!("PASS the outer circuit on a dummy proof has {count} operations");
    eprintln!("PASS the pinned backend emits {} opcodes for them", constraints.len());
}

/// The terms of a large chip are deep.
fn main() {
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap();
    thread.join().unwrap();
}
