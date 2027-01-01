//! Export the value that the recursive zerocheck computes for each chip of the recursion
//! machine: the accumulator of the pinned `eval_constraints_jagged` and of
//! `compute_padded_row_adjustment_jagged`, as emitted into the operation stream of a
//! `Builder<InnerConfig>`. The native verifier's folder is compared on random inputs.
mod stream;

use std::{collections::HashMap, fmt::Write, sync::Arc};

use p3_air::{BaseAir, BaseLeaf, SymbolicExpression};
use p3_field::PrimeCharacteristicRing;
use zkm_pcs::{air::capture_machine_constraints, koala_bear_poseidon2::KoalaBearPoseidon2, Chip};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::config::InnerConfig;
use zkm_recursion_core::machine::RecursionAir;

use stream::{compare, decode, number, record, Arg, Reg, Run, F};

type C = InnerConfig;
type SC = KoalaBearPoseidon2;
type Air = RecursionAir<F, 3>;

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
    fn intern(&mut self, run: &Run<C>) -> usize {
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
        run: &Run<C>,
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

fn definition(out: &mut String, run: &Run<C>, share: bool, head: &str) {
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
        let run = record::<C, SC, Air>(&chip, RecursionProgramType::Compress, padded);
        let other = record::<C, SC, Air>(&chip, RecursionProgramType::Shrink, padded);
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
