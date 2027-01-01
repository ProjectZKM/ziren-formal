//! Export the value that the recursive zerocheck computes for each chip of the recursion
//! machine: the accumulator of the pinned `eval_constraints_jagged` and of
//! `compute_padded_row_adjustment_jagged`, as emitted into the operation stream of a
//! `Builder<InnerConfig>`. The native verifier's folder is compared on random inputs.
use std::{collections::HashMap, fmt::Write, sync::Arc};

use p3_air::{BaseAir, BaseLeaf, SymbolicExpression};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::KoalaBear;
use zkm_pcs::{
    air::{capture_machine_constraints, MachineAir},
    koala_bear_poseidon2::KoalaBearPoseidon2,
    shard_level::constraint_folder::{
        compute_padded_row_adjustment_shard_host, eval_constraints_shard_host,
    },
    AirOpenedValues, Chip, ChipOpenedValues, InnerChallenge, PROOF_MAX_NUM_PVS,
};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_circuit::{
    chip_opened_values::{JaggedAirOpenedValues, JaggedChipOpenedValues},
    zerocheck::ShardZerocheckVerifier,
};
use zkm_recursion_compiler::{
    config::InnerConfig,
    ir::{Builder, DslIr, Ext, Felt},
};
use zkm_recursion_core::machine::RecursionAir;

type F = KoalaBear;
type EF = InnerChallenge;
type C = InnerConfig;
type SC = KoalaBearPoseidon2;
type Air = RecursionAir<F, 3>;
type Verifier = ShardZerocheckVerifier<C, SC, Air>;
type E = Ext<F, EF>;

/// A register of the stream: extension or base.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Reg {
    E(u32),
    F(u32),
}

fn number(x: F) -> String {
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
enum Arg {
    R(Reg),
    K(F),
}

fn decode(op: &DslIr<C>) -> (Reg, &'static str, Vec<Arg>) {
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
        _ => panic!("unsupported operation {op:?}"),
    }
}

/// The inputs of one run and the operations it emitted.
struct Run {
    names: HashMap<Reg, String>,
    ops: Vec<DslIr<C>>,
    out: E,
}

/// Structurally equal terms receive one index. A shared term is bound once when
/// `share` is set. Every other term is printed in full.
struct Printer {
    share: bool,
    nodes: Vec<(String, Vec<usize>)>,
    index: HashMap<(String, Vec<usize>), usize>,
    uses: Vec<usize>,
    names: HashMap<usize, String>,
    lines: Vec<String>,
}

impl Printer {
    fn new(share: bool) -> Self {
        Self {
            share,
            nodes: vec![],
            index: HashMap::new(),
            uses: vec![],
            names: HashMap::new(),
            lines: vec![],
        }
    }

    fn node(&mut self, head: String, args: Vec<usize>) -> usize {
        let node = (head, args);
        let next = self.nodes.len();
        let id = *self.index.entry(node.clone()).or_insert(next);
        if id == next {
            for i in &node.1 {
                self.uses[*i] += 1;
            }
            self.nodes.push(node);
            self.uses.push(0);
        }
        id
    }

    /// The term of the output register. Operations it does not depend on are dropped.
    fn intern(&mut self, run: &Run) -> usize {
        let mut defs: HashMap<Reg, (&'static str, Vec<Arg>)> = HashMap::new();
        for op in &run.ops {
            let (z, head, args) = decode(op);
            assert!(!run.names.contains_key(&z), "an input is assigned");
            assert!(defs.insert(z, (head, args)).is_none(), "a register is assigned twice");
        }
        self.term(run, &defs, &mut HashMap::new(), Reg::E(run.out.idx))
    }

    fn term(
        &mut self,
        run: &Run,
        defs: &HashMap<Reg, (&'static str, Vec<Arg>)>,
        seen: &mut HashMap<Reg, usize>,
        r: Reg,
    ) -> usize {
        if let Some(i) = seen.get(&r) {
            return *i;
        }
        let id = if let Some(name) = run.names.get(&r) {
            self.node(name.clone(), vec![])
        } else {
            let (head, args) = defs.get(&r).unwrap_or_else(|| panic!("undefined register {r:?}"));
            let args: Vec<usize> = args
                .iter()
                .map(|a| match a {
                    Arg::R(x) => self.term(run, defs, seen, *x),
                    Arg::K(k) => self.node(number(*k), vec![]),
                })
                .collect();
            if *head == "imm" {
                args[0]
            } else {
                self.node(head.to_string(), args)
            }
        };
        seen.insert(r, id);
        id
    }

    fn print(&mut self, id: usize) -> String {
        if let Some(name) = self.names.get(&id) {
            return name.clone();
        }
        let (head, args) = self.nodes[id].clone();
        let args: Vec<_> = args.into_iter().map(|i| self.print(i)).collect();
        let text = match args.as_slice() {
            [] => return head,
            [x] => format!("({head}{x})"),
            [x, y] => format!("({x} {head} {y})"),
            _ => unreachable!(),
        };
        if !self.share || self.uses[id] < 2 {
            return text;
        }
        let name = format!("t{}", self.names.len());
        self.lines.push(format!("let {name} := {text}"));
        self.names.insert(id, name.clone());
        name
    }
}

/// Run one of the two pinned functions on fresh registers.
fn record(chip: &Chip<F, Air>, stage: RecursionProgramType, padded: bool) -> Run {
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
        Verifier::compute_padded_row_adjustment_jagged(&mut b, chip, &opening, alpha, &public)
    } else {
        Verifier::eval_constraints_jagged(&mut b, chip, &opening, alpha, &public)
    };
    Run { names, ops: b.into_operations().vec, out }
}

/// Evaluate the recorded stream on field values.
fn interpret(run: &Run, input: &HashMap<String, EF>) -> EF {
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
struct Stream(u64);

impl Stream {
    fn base(&mut self) -> F {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        F::from_u32(((z ^ (z >> 31)) >> 33) as u32)
    }
    fn ext(&mut self) -> EF {
        let cs: Vec<F> = (0..5).map(|_| self.base()).collect();
        EF::from_basis_coefficients_slice(&cs).unwrap()
    }
}

/// Compare both streams with the native verifier's folder on random rows.
fn compare(chip: &Chip<F, Air>, air: &Run, padding: &Run, rounds: usize) {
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
            // The recursive folder supplies zero here. No chip of this machine reads it.
            local_cumulative_sum: rng.ext(),
            log_degree: 0,
        };
        assert_eq!(
            interpret(air, &input),
            eval_constraints_shard_host::<F, EF, Air>(chip, &opening, alpha, &public),
            "the native folder differs on {}",
            chip.name()
        );
        assert_eq!(
            interpret(padding, &input),
            compute_padded_row_adjustment_shard_host::<F, EF, Air>(chip, &opening, alpha, &public),
            "the native padding differs on {}",
            chip.name()
        );
    }
}

/// A constraint of the machine's own symbolic form on the zero row.
fn at_zero(e: &Arc<SymbolicExpression<F>>, memo: &mut HashMap<*const SymbolicExpression<F>, F>) -> F {
    if let Some(x) = memo.get(&Arc::as_ptr(e)) {
        return *x;
    }
    use SymbolicExpression as Expr;
    let x = match &**e {
        Expr::Leaf(BaseLeaf::Constant(c)) => *c,
        Expr::Leaf(BaseLeaf::Variable(_)) => F::ZERO,
        Expr::Leaf(_) => panic!("unsupported row selector"),
        Expr::Add { x, y, .. } => at_zero(x, memo) + at_zero(y, memo),
        Expr::Sub { x, y, .. } => at_zero(x, memo) - at_zero(y, memo),
        Expr::Mul { x, y, .. } => at_zero(x, memo) * at_zero(y, memo),
        Expr::Neg { x, .. } => -at_zero(x, memo),
    };
    memo.insert(Arc::as_ptr(e), x);
    x
}

/// Values of the constraints on the zero row. Lean recomputes them from the generated
/// constraints, so this list is a hint.
fn zero_row(out: &mut String, air: &Air) {
    let captured = capture_machine_constraints(air);
    assert!(captured.extension_constraints().is_empty());
    let mut memo = HashMap::new();
    let roots: Vec<_> = captured.base_constraints().iter().cloned().map(Arc::new).collect();
    let values: Vec<_> = roots.iter().map(|e| number(at_zero(e, &mut memo))).collect();
    writeln!(
        out,
        "/-- The constraints on the zero row, in canonical form. -/\ndef zeroRow : List Nat := \
         [{}]\n",
        values.join(", ")
    )
    .unwrap();
}

fn definition(out: &mut String, run: &Run, share: bool, head: &str) {
    let mut printer = Printer::new(share);
    let root = printer.intern(run);
    let text = printer.print(root);
    writeln!(out, "{head} :=").unwrap();
    for line in &printer.lines {
        writeln!(out, "  {line}").unwrap();
    }
    writeln!(out, "  {text}\n").unwrap();
}

fn chip(air: Air, name: &str, share: bool) -> String {
    let mut hint = String::new();
    if share {
        zero_row(&mut hint, &air);
    }
    let chip = Chip::new(air);
    let [folded, padding] = [false, true].map(|padded| {
        let run = record(&chip, RecursionProgramType::Compress, padded);
        let other = record(&chip, RecursionProgramType::Shrink, padded);
        assert_eq!(
            run.ops.iter().map(decode).collect::<Vec<_>>(),
            other.ops.iter().map(decode).collect::<Vec<_>>(),
            "Compress and Shrink differ on {name}"
        );
        assert_eq!(run.out.idx, other.out.idx);
        run
    });
    compare(&chip, &folded, &padding, 8);
    let mut out = format!("namespace {name}\n\n");
    writeln!(
        out,
        "/-- Widths that the shape check of the recursive verifier requires of the opening. -/\n\
         def prepWidth : Nat := {}\n\ndef mainWidth : Nat := {}\n",
        chip.preprocessed_width(),
        chip.width()
    )
    .unwrap();
    writeln!(
        out,
        "/-- Result of `eval_constraints_jagged`, from {} operations on {} preprocessed and {} \
         main openings. -/",
        folded.ops.len(),
        chip.preprocessed_width(),
        chip.width()
    )
    .unwrap();
    definition(&mut out, &folded, share, "def air (a : K) (p m v : Nat → K) : K");
    writeln!(
        out,
        "/-- Result of `compute_padded_row_adjustment_jagged`, from {} operations. -/",
        padding.ops.len()
    )
    .unwrap();
    definition(&mut out, &padding, share, "def padding (a : K) (v : Nat → K) : K");
    out.push_str(&hint);
    writeln!(out, "end {name}\n").unwrap();
    out
}

fn main() {
    println!("-- @Folded");
    let chips: [(Air, &str, bool); 9] = [
        (Air::Ext2Felt(Default::default()), "Ext2Felt", false),
        (Air::BaseAlu(Default::default()), "BaseAlu", false),
        (Air::ExtAlu(Default::default()), "ExtAlu", false),
        (Air::Select(Default::default()), "Select", false),
        (Air::MemoryConst(Default::default()), "MemoryConst", false),
        (Air::MemoryVar(Default::default()), "MemoryVar", false),
        (Air::PublicValues(Default::default()), "PublicValues", false),
        (Air::PrefixSumChecks(Default::default()), "PrefixSumChecks", false),
        (Air::Poseidon2Wide(Default::default()), "Poseidon2Wide", true),
    ];
    for (air, name, share) in chips {
        print!("{}", chip(air, name, share));
    }
    eprintln!(
        "PASS the recursive folder emits the same operations in Compress and Shrink for the nine \
         chips, and the native folder agrees on 8 random rows of each"
    );
}
