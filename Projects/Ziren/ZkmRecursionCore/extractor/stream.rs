//! Operations that the pinned recursive folder emits for one chip, their meaning on field
//! values, and the comparison with the folder of the native verifier on random rows.
//! Shared by the two exporters of the constraint folding.
use std::collections::HashMap;

use p3_air::{Air, BaseAir, SymbolicAirBuilder};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::KoalaBear;
use zkm_pcs::{
    air::MachineAir,
    shard_level::constraint_folder::{
        compute_padded_row_adjustment_shard_host, eval_constraints_shard_host,
        ShardConstraintFolder as NativeFolder,
    },
    AirOpenedValues, Chip, ChipOpenedValues, InnerChallenge, PROOF_MAX_NUM_PVS,
};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_circuit::{
    chip_opened_values::{JaggedAirOpenedValues, JaggedChipOpenedValues},
    constraint_folder::ShardConstraintFolder,
    zerocheck::ShardZerocheckVerifier,
    CircuitConfig, KoalaBearFriParametersVariable,
};
use zkm_recursion_compiler::ir::{Builder, Config, DslIr, Ext, Felt};

pub type F = KoalaBear;
pub type EF = InnerChallenge;
pub type E = Ext<F, EF>;

/// A register of the stream: extension or base.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reg {
    E(u32),
    F(u32),
}

pub fn number(x: F) -> String {
    x.as_canonical_u32().to_string()
}

/// A constant of the base field. No chip uses another constant.
fn base(k: &EF) -> F {
    let cs: &[F] = k.as_basis_coefficients_slice();
    assert!(cs[1..].iter().all(|c| *c == F::ZERO), "constant outside the base field");
    cs[0]
}

/// One operation as a node over registers and constants.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Arg {
    R(Reg),
    K(F),
}

pub fn decode<C: Config<F = F, EF = EF>>(op: &DslIr<C>) -> (Reg, &'static str, Vec<Arg>) {
    use Arg::{K, R};
    use DslIr::*;
    let e = |x: &E| R(Reg::E(x.idx));
    let f = |x: &Felt<F>| R(Reg::F(x.idx));
    match op {
        ImmE(z, k) => (Reg::E(z.idx), "imm", vec![K(base(k))]),
        ImmF(z, k) => (Reg::F(z.idx), "imm", vec![K(*k)]),
        AddE(z, x, y) => (Reg::E(z.idx), "+", vec![e(x), e(y)]),
        AddEI(z, x, k) => (Reg::E(z.idx), "+", vec![e(x), K(base(k))]),
        AddEF(z, x, y) => (Reg::E(z.idx), "+", vec![e(x), f(y)]),
        AddEFI(z, x, k) => (Reg::E(z.idx), "+", vec![e(x), K(*k)]),
        AddEFFI(z, x, k) => (Reg::E(z.idx), "+", vec![f(x), K(base(k))]),
        SubE(z, x, y) => (Reg::E(z.idx), "-", vec![e(x), e(y)]),
        SubEI(z, x, k) => (Reg::E(z.idx), "-", vec![e(x), K(base(k))]),
        SubEIN(z, k, x) => (Reg::E(z.idx), "-", vec![K(base(k)), e(x)]),
        SubEF(z, x, y) => (Reg::E(z.idx), "-", vec![e(x), f(y)]),
        SubEFI(z, x, k) => (Reg::E(z.idx), "-", vec![e(x), K(*k)]),
        MulE(z, x, y) => (Reg::E(z.idx), "*", vec![e(x), e(y)]),
        MulEI(z, x, k) => (Reg::E(z.idx), "*", vec![e(x), K(base(k))]),
        MulEF(z, x, y) => (Reg::E(z.idx), "*", vec![e(x), f(y)]),
        MulEFI(z, x, k) => (Reg::E(z.idx), "*", vec![e(x), K(*k)]),
        NegE(z, x) => (Reg::E(z.idx), "-", vec![e(x)]),
        AddF(z, x, y) => (Reg::F(z.idx), "+", vec![f(x), f(y)]),
        AddFI(z, x, k) => (Reg::F(z.idx), "+", vec![f(x), K(*k)]),
        SubF(z, x, y) => (Reg::F(z.idx), "-", vec![f(x), f(y)]),
        SubFI(z, x, k) => (Reg::F(z.idx), "-", vec![f(x), K(*k)]),
        SubFIN(z, k, x) => (Reg::F(z.idx), "-", vec![K(*k), f(x)]),
        MulF(z, x, y) => (Reg::F(z.idx), "*", vec![f(x), f(y)]),
        MulFI(z, x, k) => (Reg::F(z.idx), "*", vec![f(x), K(*k)]),
        NegF(z, x) => (Reg::F(z.idx), "-", vec![f(x)]),
        _ => panic!("unsupported operation {:?}", std::mem::discriminant(op)),
    }
}

/// The inputs of one run and the operations it emitted.
pub struct Run<C: Config<F = F, EF = EF>> {
    pub names: HashMap<Reg, String>,
    pub ops: Vec<DslIr<C>>,
    pub out: E,
}

/// An AIR that both verifiers can fold, with its symbolic constraints.
pub trait FoldedAir<C: Config<F = F, EF = EF>>:
    MachineAir<F>
    + for<'b> Air<ShardConstraintFolder<'b, C>>
    + for<'b> Air<NativeFolder<'b, F, EF, EF>>
    + Air<SymbolicAirBuilder<F>>
{
}

impl<C, A> FoldedAir<C> for A
where
    C: Config<F = F, EF = EF>,
    A: MachineAir<F>
        + for<'b> Air<ShardConstraintFolder<'b, C>>
        + for<'b> Air<NativeFolder<'b, F, EF, EF>>
        + Air<SymbolicAirBuilder<F>>,
{
}

/// Run one of the two pinned functions on fresh registers.
pub fn record<C, SC, A>(chip: &Chip<F, A>, stage: RecursionProgramType, padded: bool) -> Run<C>
where
    C: CircuitConfig<F = F, EF = EF>,
    SC: KoalaBearFriParametersVariable<C, Val = F>,
    A: FoldedAir<C>,
{
    let mut b = Builder::<C>::new(stage);
    let mut names = HashMap::new();
    let alpha: E = b.uninit();
    names.insert(Reg::E(alpha.idx), "a".to_string());
    let mut row = |b: &mut Builder<C>, name: &str, width: usize| -> Vec<E> {
        (0..width)
            .map(|i| {
                let x: E = b.uninit();
                names.insert(Reg::E(x.idx), format!("{name} {i}"));
                x
            })
            .collect()
    };
    let opening = JaggedChipOpenedValues {
        preprocessed: JaggedAirOpenedValues {
            local: row(&mut b, "p", chip.preprocessed_width()),
        },
        main: JaggedAirOpenedValues { local: row(&mut b, "m", chip.width()) },
        degree: vec![],
        local_cumulative_sum: b.uninit(),
        keccak_layers: Default::default(),
    };
    let public: Vec<Felt<F>> = (0..PROOF_MAX_NUM_PVS)
        .map(|i| {
            let x: Felt<F> = b.uninit();
            names.insert(Reg::F(x.idx), format!("v {i}"));
            x
        })
        .collect();
    let out = if padded {
        ShardZerocheckVerifier::<C, SC, A>::compute_padded_row_adjustment_jagged(&mut b, chip, &opening, alpha, &public)
    } else {
        ShardZerocheckVerifier::<C, SC, A>::eval_constraints_jagged(&mut b, chip, &opening, alpha, &public)
    };
    Run { names, ops: b.into_operations().vec, out }
}

/// Evaluate the recorded stream on field values.
pub fn interpret<C: Config<F = F, EF = EF>>(run: &Run<C>, input: &HashMap<String, EF>) -> EF {
    let mut values: HashMap<Reg, EF> =
        run.names.iter().map(|(r, name)| (*r, input[name])).collect();
    for op in &run.ops {
        let (z, head, args) = decode(op);
        let args: Vec<EF> = args
            .iter()
            .map(|a| match a {
                Arg::R(x) => values[x],
                Arg::K(k) => EF::from(*k),
            })
            .collect();
        let value = match (head, args.as_slice()) {
            ("imm", [k]) => *k,
            ("+", [x, y]) => *x + *y,
            ("-", [x, y]) => *x - *y,
            ("*", [x, y]) => *x * *y,
            ("-", [x]) => -*x,
            _ => unreachable!(),
        };
        values.insert(z, value);
    }
    values[&Reg::E(run.out.idx)]
}

/// A fixed pseudorandom sequence of base field elements.
pub struct Stream(pub u64);

impl Stream {
    pub fn base(&mut self) -> F {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        F::from_u32(((z ^ (z >> 31)) >> 33) as u32)
    }
    pub fn ext(&mut self) -> EF {
        let cs: Vec<F> = (0..5).map(|_| self.base()).collect();
        EF::from_basis_coefficients_slice(&cs).unwrap()
    }
}

/// Compare both streams with the native verifier's folder on random rows.
pub fn compare<C, A>(chip: &Chip<F, A>, air: &Run<C>, padding: &Run<C>, rounds: usize)
where
    C: Config<F = F, EF = EF>,
    A: FoldedAir<C>,
{
    let mut rng = Stream(chip.width() as u64 * 1_000_003 + 17);
    for _ in 0..rounds {
        let mut input = HashMap::new();
        let alpha = rng.ext();
        input.insert("a".to_string(), alpha);
        let mut row = |name: &str, width: usize, input: &mut HashMap<String, EF>| -> Vec<EF> {
            (0..width)
                .map(|i| {
                    let x = rng.ext();
                    input.insert(format!("{name} {i}"), x);
                    x
                })
                .collect()
        };
        let prep = row("p", chip.preprocessed_width(), &mut input);
        let main = row("m", chip.width(), &mut input);
        let public: Vec<F> = (0..PROOF_MAX_NUM_PVS).map(|_| rng.base()).collect();
        for (i, x) in public.iter().enumerate() {
            input.insert(format!("v {i}"), EF::from(*x));
        }
        let opening = ChipOpenedValues {
            preprocessed: AirOpenedValues { local: prep.clone(), next: prep },
            main: AirOpenedValues { local: main.clone(), next: main },
            keccak_layers: Default::default(),
            quotient: vec![],
            // The recursive folder supplies zero here. No chip reads it.
            local_cumulative_sum: rng.ext(),
            log_degree: 0,
        };
        assert_eq!(
            interpret(air, &input),
            eval_constraints_shard_host::<F, EF, A>(chip, &opening, alpha, &public),
            "the native folder differs on {}",
            chip.name()
        );
        assert_eq!(
            interpret(padding, &input),
            compute_padded_row_adjustment_shard_host::<F, EF, A>(chip, &opening, alpha, &public),
            "the native padding differs on {}",
            chip.name()
        );
    }
}
