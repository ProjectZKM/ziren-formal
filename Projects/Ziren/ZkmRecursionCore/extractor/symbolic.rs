//! Printing of symbolic constraints and lookup values as Lean terms. Shared by the chip probes.
use std::{collections::HashMap, sync::Arc};

use p3_air::{BaseEntry, BaseLeaf, PairCol, SymbolicExpression, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::KoalaBear;

pub type F = KoalaBear;
type Expr = SymbolicExpression<F>;

pub fn number(x: F) -> String {
    x.as_canonical_u32().to_string()
}

/// Structurally equal terms receive one index. A shared term is bound once when
/// `share` is set. Every other term is printed in full.
pub struct Printer {
    share: bool,
    nodes: Vec<(String, Vec<usize>)>,
    index: HashMap<(String, Vec<usize>), usize>,
    seen: HashMap<*const Expr, usize>,
    uses: Vec<usize>,
    names: HashMap<usize, String>,
    pub lines: Vec<String>,
}

impl Printer {
    pub fn new(share: bool) -> Self {
        Self {
            share,
            nodes: vec![],
            index: HashMap::new(),
            seen: HashMap::new(),
            uses: vec![],
            names: HashMap::new(),
            lines: vec![],
        }
    }

    pub fn intern(&mut self, e: &Arc<Expr>) -> usize {
        if let Some(i) = self.seen.get(&Arc::as_ptr(e)) {
            return *i;
        }
        let (head, args) = match &**e {
            Expr::Leaf(BaseLeaf::Constant(c)) => (number(*c), vec![]),
            Expr::Leaf(BaseLeaf::Variable(v)) => {
                let name = match v.entry {
                    BaseEntry::Preprocessed { offset: 0 } => "p",
                    BaseEntry::Main { offset: 0 } => "m",
                    BaseEntry::Public => "v",
                    _ => panic!("unsupported column {:?}", v.entry),
                };
                (format!("{name} {}", v.index), vec![])
            }
            Expr::Leaf(_) => panic!("unsupported row selector"),
            Expr::Add { x, y, .. } => ("+".into(), vec![self.intern(x), self.intern(y)]),
            Expr::Sub { x, y, .. } => ("-".into(), vec![self.intern(x), self.intern(y)]),
            Expr::Mul { x, y, .. } => ("*".into(), vec![self.intern(x), self.intern(y)]),
            Expr::Neg { x, .. } => ("-".into(), vec![self.intern(x)]),
        };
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
        self.seen.insert(Arc::as_ptr(e), id);
        id
    }

    pub fn print(&mut self, id: usize) -> String {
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

/// The affine form that the lookup argument evaluates.
pub fn affine(e: &VirtualPairCol<F>) -> String {
    let mut terms: Vec<String> = e
        .column_weights()
        .iter()
        .map(|(col, w)| {
            let col = match col {
                PairCol::Preprocessed(i) => format!("p {i}"),
                PairCol::Main(i) => format!("m {i}"),
            };
            if *w == F::ONE {
                col
            } else {
                format!("{} * {col}", number(*w))
            }
        })
        .collect();
    let c = e.constant_term();
    if c != F::ZERO || terms.is_empty() {
        terms.push(number(c));
    }
    terms.join(" + ")
}
