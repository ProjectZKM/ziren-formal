//! Export the constraint folding of every chip of the core machine, which the Normalize
//! program verifies, and of the wrap machine, which the outer circuit verifies, as tables
//! for the comparison in Lean.
//!
//! For each chip the tables hold the constraints in the machine's symbolic form, the
//! operations emitted by the pinned `eval_constraints_jagged` and by
//! `compute_padded_row_adjustment_jagged`, and hints: the steps of the native fold, its
//! values on the zero row, and the entry that each emitted operation equals. Lean checks
//! every hint. The native verifier's folder is compared on random inputs.
mod stream;

use std::{collections::HashMap, fmt::Write, sync::Arc};

use p3_air::{BaseAir, BaseEntry, BaseLeaf, SymbolicExpression};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use zkm_core_machine::MipsAir;
use zkm_pcs::{
    air::{capture_machine_constraints, MachineAir},
    koala_bear_poseidon2::KoalaBearPoseidon2,
    Chip, PROOF_MAX_NUM_PVS,
};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_circuit::{CircuitConfig, KoalaBearFriParametersVariable};
use zkm_recursion_compiler::config::{InnerConfig, OuterConfig};
use zkm_recursion_core::{machine::RecursionAir, stark::KoalaBearPoseidon2Outer};

use stream::{compare, decode, record, Arg, FoldedAir, Reg, Run, EF, F};

type Expr = SymbolicExpression<F>;

/// Codes of `Lib.StraightLine`: 0 the constant with an index, 1 the input with an index and
/// a kind, 2 to 5 the sum, difference, product and negation of entries.
type Node = (usize, usize, usize);
const CONST: usize = 0;
const INPUT: usize = 1;
const ADD: usize = 2;
const SUB: usize = 3;
const MUL: usize = 4;
const NEG: usize = 5;
/// Key of a sum with a constant.
const SHIFT: usize = 6;
/// Kinds of an input.
const ALPHA: usize = 0;
const PREP: usize = 1;
const MAIN: usize = 2;
const PUBLIC: usize = 3;

#[derive(Default)]
struct Consts {
    list: Vec<u32>,
    index: HashMap<u32, usize>,
}

impl Consts {
    fn node(&mut self, x: F) -> Node {
        let x = x.as_canonical_u32();
        let next = self.list.len();
        let id = *self.index.entry(x).or_insert(next);
        if id == next {
            self.list.push(x);
        }
        (CONST, id, 0)
    }
    fn value(&self, n: Node) -> Option<F> {
        (n.0 == CONST).then(|| F::from_u32(self.list[n.1]))
    }
}

/// Terms as printed by their source. Structurally equal terms receive one index.
#[derive(Default)]
struct Terms {
    nodes: Vec<Node>,
    index: HashMap<Node, usize>,
}

impl Terms {
    fn add(&mut self, n: Node) -> usize {
        let next = self.nodes.len();
        let id = *self.index.entry(n).or_insert(next);
        if id == next {
            self.nodes.push(n);
        }
        id
    }

    /// The term of the output register. Operations it does not depend on are dropped.
    fn recorded<C: CircuitConfig<F = F, EF = EF>>(run: &Run<C>, k: &mut Consts) -> (Self, usize) {
        let mut defs = HashMap::new();
        for op in &run.ops {
            let (z, head, args) = decode(op);
            assert!(!run.names.contains_key(&z), "an input is assigned");
            assert!(defs.insert(z, (head, args)).is_none(), "a register is assigned twice");
        }
        let mut terms = Self::default();
        let out = terms.register(run, &defs, k, &mut HashMap::new(), Reg::E(run.out.idx));
        (terms, out)
    }

    fn register<C: CircuitConfig<F = F, EF = EF>>(
        &mut self,
        run: &Run<C>,
        defs: &HashMap<Reg, (&'static str, Vec<Arg>)>,
        k: &mut Consts,
        seen: &mut HashMap<Reg, usize>,
        r: Reg,
    ) -> usize {
        if let Some(i) = seen.get(&r) {
            return *i;
        }
        let id = if let Some(name) = run.names.get(&r) {
            self.add(input(name))
        } else {
            let (head, args) = defs.get(&r).unwrap_or_else(|| panic!("undefined register {r:?}"));
            let args: Vec<usize> = args
                .iter()
                .map(|a| match a {
                    Arg::R(x) => self.register(run, defs, k, seen, *x),
                    Arg::K(c) => self.add(k.node(*c)),
                })
                .collect();
            match (*head, args.as_slice()) {
                ("imm", [x]) => *x,
                ("+", [x, y]) => self.add((ADD, *x, *y)),
                ("-", [x, y]) => self.add((SUB, *x, *y)),
                ("*", [x, y]) => self.add((MUL, *x, *y)),
                ("-", [x]) => self.add((NEG, *x, 0)),
                _ => unreachable!(),
            }
        };
        seen.insert(r, id);
        id
    }

    /// A constraint in the machine's symbolic form.
    fn symbolic(
        &mut self,
        k: &mut Consts,
        seen: &mut HashMap<*const Expr, usize>,
        e: &Arc<Expr>,
    ) -> usize {
        if let Some(i) = seen.get(&Arc::as_ptr(e)) {
            return *i;
        }
        let n = match &**e {
            Expr::Leaf(BaseLeaf::Constant(c)) => k.node(*c),
            Expr::Leaf(BaseLeaf::Variable(v)) => {
                let kind = match v.entry {
                    BaseEntry::Preprocessed { offset: 0 } => PREP,
                    BaseEntry::Main { offset: 0 } => MAIN,
                    BaseEntry::Public => PUBLIC,
                    _ => panic!("unsupported column {:?}", v.entry),
                };
                (INPUT, v.index, kind)
            }
            Expr::Leaf(_) => panic!("unsupported row selector"),
            Expr::Add { x, y, .. } => {
                (ADD, self.symbolic(k, seen, x), self.symbolic(k, seen, y))
            }
            Expr::Sub { x, y, .. } => {
                (SUB, self.symbolic(k, seen, x), self.symbolic(k, seen, y))
            }
            Expr::Mul { x, y, .. } => {
                (MUL, self.symbolic(k, seen, x), self.symbolic(k, seen, y))
            }
            Expr::Neg { x, .. } => (NEG, self.symbolic(k, seen, x), 0),
        };
        let id = self.add(n);
        seen.insert(Arc::as_ptr(e), id);
        id
    }
}

fn input(name: &str) -> Node {
    if name == "a" {
        return (INPUT, 0, ALPHA);
    }
    let (kind, i) = name.split_once(' ').unwrap();
    let kind = match kind {
        "p" => PREP,
        "m" => MAIN,
        "v" => PUBLIC,
        _ => unreachable!(),
    };
    (INPUT, i.parse().unwrap(), kind)
}

/// A table in which each value of a source has one entry, its representative.
#[derive(Default)]
struct Target {
    nodes: Vec<Node>,
    index: HashMap<Node, usize>,
}

/// Result of an operation on representatives.
enum Value {
    Entry(usize),
    Node(Node),
}

impl Target {
    /// Equal for both orders of a sum or product, and for a constant added or subtracted.
    fn key(&self, k: &mut Consts, n: Node) -> Node {
        let (op, x, y) = n;
        let shift = |k: &mut Consts, x: usize, c: F| (SHIFT, x, k.node(c).1);
        match op {
            ADD | MUL if op == MUL || k.value(self.nodes[x]).or(k.value(self.nodes[y])).is_none() => {
                (op, x.min(y), x.max(y))
            }
            ADD => match k.value(self.nodes[x]) {
                Some(c) => shift(k, y, c),
                None => {
                    let c = k.value(self.nodes[y]).unwrap();
                    shift(k, x, c)
                }
            },
            SUB => match k.value(self.nodes[y]) {
                Some(c) => shift(k, x, -c),
                None => n,
            },
            _ => n,
        }
    }

    fn put(&mut self, k: &mut Consts, n: Node) -> usize {
        let next = self.nodes.len();
        let key = self.key(k, n);
        let id = *self.index.entry(key).or_insert(next);
        if id == next {
            self.nodes.push(n);
        }
        id
    }

    /// The value of an operation after the simplifications that `rule` of
    /// `Lib.StraightLine` accepts.
    fn reduce(&self, k: &mut Consts, op: usize, x: usize, y: usize) -> Value {
        let (a, b) = (k.value(self.nodes[x]), k.value(self.nodes[y]));
        let (zero, one) = (Some(F::ZERO), Some(F::ONE));
        if let (Some(a), Some(b)) = (a, b) {
            return Value::Node(k.node(match op {
                ADD => a + b,
                SUB => a - b,
                MUL => a * b,
                NEG => -a,
                _ => unreachable!(),
            }));
        }
        let negated = |i: usize| (self.nodes[i].0 == NEG).then(|| self.nodes[i].1);
        match op {
            ADD | SUB if b == zero => Value::Entry(x),
            ADD if a == zero => Value::Entry(y),
            SUB if a == zero => Value::Node((NEG, y, 0)),
            MUL if a == zero || b == zero => Value::Node(k.node(F::ZERO)),
            MUL if b == one => Value::Entry(x),
            MUL if a == one => Value::Entry(y),
            NEG => Value::Node((NEG, x, 0)),
            ADD => match (negated(y), negated(x)) {
                (Some(z), _) => Value::Node((SUB, x, z)),
                (_, Some(z)) => Value::Node((SUB, y, z)),
                _ => Value::Node((ADD, x, y)),
            },
            _ => Value::Node((op, x, y)),
        }
    }

    fn apply(&mut self, k: &mut Consts, op: usize, x: usize, y: usize) -> usize {
        match self.reduce(k, op, x, y) {
            Value::Entry(i) => i,
            Value::Node(n) => self.put(k, n),
        }
    }

    /// The rule of `Lib.StraightLine` by which the entry `c` is the operation on `x` and `y`.
    fn rule(&self, k: &Consts, op: usize, x: usize, y: usize, c: usize) -> usize {
        let value = |i: usize| k.value(self.nodes[i]);
        let zero = Some(F::ZERO);
        let unit = Some(if op == MUL { F::ONE } else { F::ZERO });
        let opposite = |a: Option<F>, i: usize| a.is_some() && a == value(i).map(|b| -b);
        let n = self.nodes[c];
        let commutes = op == ADD || op == MUL;
        if value(c).is_some() && value(x).is_some() && (op == NEG || value(y).is_some()) {
            return 15;
        }
        if op == NEG {
            assert_eq!(n, (NEG, x, 0));
            return 0;
        }
        match n {
            _ if n == (op, x, y) => 0,
            _ if commutes && n == (op, y, x) => 1,
            _ if op == MUL && value(x) == zero && value(c) == zero => 4,
            _ if op == MUL && value(y) == zero && value(c) == zero => 5,
            _ if value(y) == unit && c == x => 2,
            _ if commutes && value(x) == unit && c == y => 3,
            (NEG, z, _) if op == SUB && value(x) == zero && z == y => 3,
            (ADD, z, e) if op == SUB && z == x && opposite(value(y), e) => 4,
            (SUB, z, e) if op == ADD && z == x && opposite(value(y), e) => 4,
            (SUB, z, e) if op == ADD && z == y && opposite(value(x), e) => 5,
            (SUB, z, w) if op == ADD && z == x && self.nodes[y] == (NEG, w, 0) => 6,
            (SUB, z, w) if op == ADD && z == y && self.nodes[x] == (NEG, w, 0) => 7,
            _ => panic!("no rule for {op} on {x} and {y} at {c}"),
        }
    }

    /// Start with the constraints as they are. Returns the representative of each of their
    /// terms. Terms in two forms get one representative, and a term over others that are not
    /// representatives gets a new entry.
    fn with_constraints(terms: &Terms, k: &mut Consts) -> (Self, Vec<usize>) {
        let mut t = Self { nodes: terms.nodes.clone(), index: HashMap::new() };
        let mut map: Vec<usize> = Vec::with_capacity(terms.nodes.len());
        for (i, &(op, x, y)) in terms.nodes.iter().enumerate() {
            let reduced = match op {
                CONST | INPUT => Value::Node((op, x, y)),
                NEG => t.reduce(k, op, map[x], map[x]),
                _ => t.reduce(k, op, map[x], map[y]),
            };
            map.push(match reduced {
                Value::Entry(j) => j,
                Value::Node(n) if n == (op, x, y) => {
                    let key = t.key(k, n);
                    *t.index.entry(key).or_insert(i)
                }
                Value::Node(n) => t.put(k, n),
            });
        }
        (t, map)
    }

    /// The entry that each term equals. Columns are zero on the zero row.
    fn map(&mut self, k: &mut Consts, terms: &Terms, zero_row: bool) -> Vec<usize> {
        let mut map: Vec<usize> = Vec::with_capacity(terms.nodes.len());
        for &(op, x, y) in &terms.nodes {
            let id = match op {
                INPUT if zero_row && (y == PREP || y == MAIN) => {
                    let n = k.node(F::ZERO);
                    self.put(k, n)
                }
                CONST | INPUT => self.put(k, (op, x, y)),
                NEG => self.apply(k, op, map[x], map[x]),
                _ => self.apply(k, op, map[x], map[y]),
            };
            map.push(id);
        }
        map
    }

    /// The steps of the native fold: the product of the accumulator with the folding
    /// challenge and the sum with the next constraint.
    fn fold(&mut self, k: &mut Consts, constraints: &[usize]) -> Fold {
        let alpha = self.put(k, (INPUT, 0, ALPHA));
        let zero = k.node(F::ZERO);
        let start = self.put(k, zero);
        let mut out = start;
        let mut steps = vec![];
        for c in constraints {
            let product = self.apply(k, MUL, out, alpha);
            let sum = self.apply(k, ADD, product, *c);
            let rules = [
                self.rule(k, MUL, out, alpha, product),
                self.rule(k, ADD, product, *c, sum),
            ];
            out = sum;
            steps.push((rules, product, sum));
        }
        Fold { alpha, start, out, steps }
    }
}

struct Fold {
    alpha: usize,
    start: usize,
    out: usize,
    /// Rules of the product and of the sum, and their entries.
    steps: Vec<([usize; 2], usize, usize)>,
}

fn width(n: usize) -> usize {
    (usize::BITS - n.leading_zeros()) as usize
}

/// Words of equally wide parts, 256 to a leaf, with the depth of their tree.
fn tree(parts: &[usize], words: &[Vec<usize>]) -> String {
    let word: usize = parts.iter().sum();
    let leaves = words.len().div_ceil(256).max(1);
    let depth = width(leaves - 1);
    let leaf = |j: usize| {
        let mut set = vec![false; 256 * word];
        for (i, w) in words.iter().skip(256 * j).take(256).enumerate() {
            assert_eq!(w.len(), parts.len());
            let mut at = i * word;
            for (x, n) in w.iter().zip(parts) {
                assert!(*x < 1 << n, "a field does not fit");
                for b in 0..*n {
                    set[at + b] = (x >> b) & 1 == 1;
                }
                at += n;
            }
        }
        let hex: String = set
            .chunks(4)
            .rev()
            .map(|c| {
                let digit = c.iter().enumerate().map(|(i, b)| u32::from(*b) << i).sum();
                char::from_digit(digit, 16).unwrap()
            })
            .collect();
        let hex = hex.trim_start_matches('0');
        format!("(.leaf 0x{})", if hex.is_empty() { "0" } else { hex })
    };
    fn node(leaf: &dyn Fn(usize) -> String, leaves: usize, j: usize, depth: usize) -> String {
        if j >= leaves {
            return "(.leaf 0)".to_string();
        }
        if depth == 0 {
            return leaf(j);
        }
        let half = 1 << (depth - 1);
        format!(
            "(.node {}\n{})",
            node(leaf, leaves, j, depth - 1),
            node(leaf, leaves, j + half, depth - 1)
        )
    }
    format!("{depth}, {}", node(&leaf, leaves, 0, depth))
}

/// Words of a code and a rule, of four bits each, and of equally wide fields.
fn table(bits: usize, words: &[Vec<usize>]) -> String {
    let fields = words.first().map_or(1, |w| w.len() - 2);
    let mut parts = vec![4, 4];
    parts.resize(2 + fields, bits);
    format!("⟨{bits}, {fields}, {}⟩", tree(&parts, words))
}

fn words(nodes: &[Node]) -> Vec<Vec<usize>> {
    nodes.iter().map(|n| vec![n.0, 0, n.1, n.2]).collect()
}

/// The terms of a source with the entry that each equals and the rule for it.
fn mapped(k: &Consts, target: &Target, nodes: &[Node], map: &[usize]) -> Vec<Vec<usize>> {
    nodes
        .iter()
        .zip(map)
        .map(|(n, i)| vec![n.0, chosen(k, target, map, *n, *i), n.1, n.2, *i])
        .collect()
}

fn chosen(k: &Consts, target: &Target, map: &[usize], n: Node, i: usize) -> usize {
    match n {
        (CONST | INPUT, _, _) => 0,
        (NEG, x, _) => target.rule(k, NEG, map[x], map[x], i),
        (op, x, y) => target.rule(k, op, map[x], map[y], i),
    }
}

fn folder<C, SC, A>(chip: &Chip<F, A>, stage: RecursionProgramType) -> String
where
    C: CircuitConfig<F = F, EF = EF>,
    SC: KoalaBearFriParametersVariable<C, Val = F>,
    A: FoldedAir<C>,
{
    let name = chip.name();
    let [opened, padded] = [false, true].map(|padded| record::<C, SC, A>(chip, stage, padded));
    compare(chip, &opened, &padded, 8);

    let captured = capture_machine_constraints(&chip.air);
    assert!(captured.extension_constraints().is_empty());
    let mut k = Consts::default();
    k.node(F::ZERO);
    k.node(F::ONE);
    let mut constraints = Terms::default();
    let mut seen = HashMap::new();
    let exprs: Vec<_> = captured.base_constraints().iter().cloned().map(Arc::new).collect();
    let roots: Vec<usize> =
        exprs.iter().map(|e| constraints.symbolic(&mut k, &mut seen, e)).collect();

    let (opened_terms, opened_out) = Terms::recorded(&opened, &mut k);
    let (padded_terms, padded_out) = Terms::recorded(&padded, &mut k);

    let (mut native, reps) = Target::with_constraints(&constraints, &mut k);
    let fold = native.fold(&mut k, &roots.iter().map(|r| reps[*r]).collect::<Vec<_>>());
    let opened_map = native.map(&mut k, &opened_terms, false);
    assert_eq!(opened_map[opened_out], fold.out, "{name}: unexpected fold of the opened row");

    let mut zero = Target::default();
    let zero_map = zero.map(&mut k, &constraints, true);
    let zero_roots: Vec<usize> = roots.iter().map(|r| zero_map[*r]).collect();
    let zero_fold = zero.fold(&mut k, &zero_roots);
    let padded_map = zero.map(&mut k, &padded_terms, false);
    assert_eq!(padded_map[padded_out], zero_fold.out, "{name}: unexpected fold of the zero row");

    let bits = width(
        [
            native.nodes.len(),
            zero.nodes.len(),
            opened_terms.nodes.len(),
            padded_terms.nodes.len(),
            k.list.len(),
            chip.width(),
            chip.preprocessed_width(),
            PROOF_MAX_NUM_PVS,
        ]
        .into_iter()
        .max()
        .unwrap(),
    );
    let mut out = String::new();
    let mut field = |name: &str, value: String| writeln!(out, "  {name} := {value}").unwrap();
    field("prepWidth", chip.preprocessed_width().to_string());
    field("mainWidth", chip.width().to_string());
    let consts: Vec<_> = k.list.iter().map(|c| vec![*c as usize]).collect();
    field("consts", format!("⟨{}⟩", tree(&[32], &consts)));
    field("native", table(bits, &words(&native.nodes)));
    field("size", constraints.nodes.len().to_string());
    let same = reps.iter().enumerate().all(|(i, j)| i == *j);
    let chosen_for = |target: &Target, map: &[usize]| -> Vec<Vec<usize>> {
        let rules = constraints.nodes.iter().zip(map);
        rules.map(|(n, i)| vec![0, chosen(&k, target, map, *n, *i), *i]).collect()
    };
    let map = chosen_for(&native, &reps);
    let reps = if same { "none".to_string() } else { format!("some {}", table(bits, &map)) };
    field("reps", reps);
    field("count", roots.len().to_string());
    let steps: Vec<_> =
        roots.iter().zip(&fold.steps).map(|(r, (c, m, a))| vec![c[0], c[1], *r, *m, *a]).collect();
    field("steps", table(bits, &steps));
    field("alpha", fold.alpha.to_string());
    field("start", fold.start.to_string());
    field("opened", table(bits, &mapped(&k, &native, &opened_terms.nodes, &opened_map)));
    field("openedSize", opened_terms.nodes.len().to_string());
    field("openedOut", opened_out.to_string());
    field("zero", table(bits, &words(&zero.nodes)));
    let map = chosen_for(&zero, &zero_map);
    field("zeroMap", table(bits, &map));
    let steps: Vec<_> = zero_fold.steps.iter().map(|(c, m, a)| vec![c[0], c[1], *m, *a]).collect();
    field("zeroSteps", table(bits, &steps));
    field("zeroAlpha", zero_fold.alpha.to_string());
    field("zeroStart", zero_fold.start.to_string());
    field("padded", table(bits, &mapped(&k, &zero, &padded_terms.nodes, &padded_map)));
    field("paddedSize", padded_terms.nodes.len().to_string());
    field("paddedOut", padded_out.to_string());
    eprintln!(
        "FOLDER {name} {} constraints, {} terms, {} and {} operations, {} bytes{}",
        roots.len(),
        constraints.nodes.len(),
        opened.ops.len(),
        padded.ops.len(),
        out.len(),
        if same { "" } else { ", with representatives" }
    );
    format!("-- @{name}\n{out}")
}

/// The terms of a large chip are deep.
fn main() {
    let run = std::thread::Builder::new().stack_size(1 << 30).spawn(export).unwrap();
    run.join().unwrap();
}

fn export() {
    println!("-- @@Core");
    let core = MipsAir::<F>::machine(KoalaBearPoseidon2::default());
    for chip in core.chips() {
        print!(
            "{}",
            folder::<InnerConfig, KoalaBearPoseidon2, _>(chip, RecursionProgramType::Core)
        );
    }
    println!("-- @@Wrap");
    let wrap = RecursionAir::<F, 9>::wrap_machine(KoalaBearPoseidon2Outer::default());
    for chip in wrap.chips() {
        print!(
            "{}",
            folder::<OuterConfig, KoalaBearPoseidon2Outer, _>(chip, RecursionProgramType::Wrap)
        );
    }
    eprintln!(
        "PASS the native folder agrees with the recorded operations on 8 random rows of each of \
         the {} chips of the core machine and the {} of the wrap machine",
        core.chips().len(),
        wrap.chips().len()
    );
}
