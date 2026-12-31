//! Record every gate requested by the pinned KoalaBear gadgets and the zero test.
#![allow(dead_code)]

trait CircuitTrait {
    fn zero(&mut self) -> usize;
    fn one(&mut self) -> usize;
    fn xor_wire(&mut self, x: usize, y: usize) -> usize;
    fn or_wire(&mut self, x: usize, y: usize) -> usize;
    fn and_wire(&mut self, x: usize, y: usize) -> usize;
}

mod gates {
    use super::CircuitTrait;
    include!("gates.rs");
    pub fn upper(b: &mut impl CircuitTrait, xs: &[usize]) -> usize {
        is_zero(b, xs)
    }
}

/// The wire allocation and simplification rules of the upstream circuit builder.
mod upstream {
    #[derive(Debug, Clone)]
    pub enum GateOperation {
        Base(Operation<bool>),
    }
    include!("operation.rs");
    pub struct CircuitAdapter {
        pub next_wire: usize,
        pub zero: Option<usize>,
        pub one: Option<usize>,
        pub gates: Vec<GateOperation>,
    }
    include!("adapter.rs");
}
use upstream::{CircuitAdapter, GateOperation, Operation};

#[derive(Clone, Copy, Debug, PartialEq)]
enum Op {
    Xor,
    Or,
    And,
}

type Row = (Op, usize, usize, usize);

/// Give every request a fresh wire and keep the complete list.
struct Recorder {
    next: usize,
    rows: Vec<Row>,
}

impl Recorder {
    fn push(&mut self, op: Op, x: usize, y: usize) -> usize {
        assert!(x < self.next && y < self.next, "operand read before definition");
        let out = self.next;
        self.next += 1;
        self.rows.push((op, x, y, out));
        out
    }
}

impl CircuitTrait for Recorder {
    fn zero(&mut self) -> usize {
        0
    }
    fn one(&mut self) -> usize {
        1
    }
    fn xor_wire(&mut self, x: usize, y: usize) -> usize {
        self.push(Op::Xor, x, y)
    }
    fn or_wire(&mut self, x: usize, y: usize) -> usize {
        self.push(Op::Or, x, y)
    }
    fn and_wire(&mut self, x: usize, y: usize) -> usize {
        self.push(Op::And, x, y)
    }
}

/// Delegate each request to the upstream builder and log the wire it returns.
struct Host {
    inner: CircuitAdapter,
    rows: Vec<Row>,
}

impl CircuitTrait for Host {
    fn zero(&mut self) -> usize {
        self.inner.zero()
    }
    fn one(&mut self) -> usize {
        self.inner.one()
    }
    fn xor_wire(&mut self, x: usize, y: usize) -> usize {
        let out = self.inner.xor_wire(x, y);
        self.rows.push((Op::Xor, x, y, out));
        out
    }
    fn or_wire(&mut self, x: usize, y: usize) -> usize {
        let out = self.inner.or_wire(x, y);
        self.rows.push((Op::Or, x, y, out));
        out
    }
    fn and_wire(&mut self, x: usize, y: usize) -> usize {
        let out = self.inner.and_wire(x, y);
        self.rows.push((Op::And, x, y, out));
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Gadget {
    Zero,
    Canonical,
    Add,
    Sub,
    Mul,
}

const HIGH: usize = 128 - gates::BITS;

impl Gadget {
    fn inputs(self) -> usize {
        match self {
            Gadget::Zero => HIGH,
            Gadget::Canonical => gates::BITS,
            _ => 2 * gates::BITS,
        }
    }

    fn build(self, b: &mut impl CircuitTrait, w: &[usize]) -> Vec<usize> {
        let (x, y) = w.split_at(gates::BITS);
        let (x, y) = (x.to_vec(), y.to_vec());
        match self {
            Gadget::Zero => vec![gates::upper(b, w)],
            Gadget::Canonical => vec![gates::is_canonical(b, w)],
            Gadget::Add => gates::add(b, &x, &y),
            Gadget::Sub => gates::sub(b, &x, &y),
            Gadget::Mul => gates::mul(b, &x, &y),
        }
    }

    fn expected(self, w: u128) -> u128 {
        let p = gates::P as u128;
        let (x, y) = (w & ((1 << gates::BITS) - 1), w >> gates::BITS);
        match self {
            Gadget::Zero => (w == 0) as u128,
            Gadget::Canonical => (w < p) as u128,
            Gadget::Add => (x + y) % p,
            Gadget::Sub => (x + p - y) % p,
            Gadget::Mul => x * y % p,
        }
    }
}

fn bit(w: u128, i: usize) -> bool {
    w >> i & 1 == 1
}

/// Place the recorded list on the wires chosen by the upstream builder.
/// Every request must be the image of its row, and the evaluated host gates
/// must assign each returned wire the value of its request.
fn place(kind: Gadget, rows: &[Row], outs: &[usize], wiring: &[usize], fresh: usize, word: u128) {
    let inner = CircuitAdapter { next_wire: 2 + fresh, zero: Some(0), one: Some(1), gates: vec![] };
    let mut host = Host { inner, rows: vec![] };
    let result = kind.build(&mut host, wiring);
    let mut map = vec![0, 1];
    map.extend_from_slice(wiring);
    assert_eq!(host.rows.len(), rows.len(), "the number of requests depends on the wiring");
    for (row, seen) in rows.iter().zip(&host.rows) {
        assert_eq!((row.0, map[row.1], map[row.2]), (seen.0, seen.1, seen.2), "request differs");
        assert_eq!(row.3, map.len());
        map.push(seen.3);
    }
    assert_eq!(result, outs.iter().map(|&w| map[w]).collect::<Vec<_>>(), "outputs differ");

    let mut bits = vec![None; host.inner.next_wire];
    (bits[0], bits[1]) = (Some(false), Some(true));
    let mut seen = 0;
    for (i, &w) in wiring.iter().enumerate() {
        assert!(bits[w].replace(bit(word, i)).is_none_or(|b| b == bit(word, i)));
        seen |= (bit(word, i) as u128) << i;
    }
    assert_eq!(seen, word);
    for GateOperation::Base(op) in &host.inner.gates {
        let (out, v) = match *op {
            Operation::Add(d, x, y) => (d, bits[x].unwrap() ^ bits[y].unwrap()),
            Operation::Mul(d, x, y) => (d, bits[x].unwrap() & bits[y].unwrap()),
            Operation::Or(d, x, y) => (d, bits[x].unwrap() | bits[y].unwrap()),
            Operation::Const(..) => panic!("unexpected constant gate"),
        };
        assert!(bits[out].replace(v).is_none(), "wire driven twice");
    }
    for &(op, x, y, out) in &host.rows {
        let (x, y) = (bits[x].unwrap(), bits[y].unwrap());
        let v = match op {
            Op::Xor => x ^ y,
            Op::Or => x | y,
            Op::And => x & y,
        };
        assert_eq!(bits[out], Some(v), "simplification changed a value");
    }
    let got = result.iter().enumerate().fold(0, |a, (i, &w)| a | (bits[w].unwrap() as u128) << i);
    assert_eq!(got, kind.expected(word), "{kind:?} on {word:#x}");
}

fn words(kind: Gadget) -> Vec<u128> {
    let p = gates::P as u128;
    match kind {
        Gadget::Zero => (0..HIGH).map(|i| 1 << i).chain([0, 3, (1 << HIGH) - 1]).collect(),
        Gadget::Canonical => vec![0, 1, p - 1, p, p + 1, (1 << 31) - 1, 1 << 30, 0x1234_5678],
        _ => {
            let mut all = vec![];
            for x in [0, 1, 2, p / 2, p - 2, p - 1, 0x1234_5678] {
                for y in [0, 1, 7, p / 2 + 1, p - 1, 0x7654_3210] {
                    all.push(x | y << gates::BITS);
                }
            }
            all
        }
    }
}

fn main() {
    assert_eq!(gates::BITS, 31);
    // The mutation checks record altered sources without the value comparison.
    let native = match std::env::args().nth(1).as_deref() {
        None => true,
        Some("--record-only") => false,
        Some(arg) => panic!("unknown argument {arg}"),
    };
    let mut cases = 0;
    for kind in [Gadget::Zero, Gadget::Canonical, Gadget::Add, Gadget::Sub, Gadget::Mul] {
        let n = kind.inputs();
        let inputs: Vec<usize> = (2..2 + n).collect();
        let mut b = Recorder { next: 2 + n, rows: vec![] };
        let outs = kind.build(&mut b, &inputs);
        for word in words(kind).into_iter().filter(|_| native) {
            // Distinct wires, in order and reversed.
            place(kind, &b.rows, &outs, &inputs, n, word);
            let reversed: Vec<_> = inputs.iter().rev().copied().collect();
            place(kind, &b.rows, &outs, &reversed, n, word);
            // Literals, and literals on every other wire.
            let fixed: Vec<_> = (0..n).map(|i| bit(word, i) as usize).collect();
            place(kind, &b.rows, &outs, &fixed, 0, word);
            let mixed: Vec<_> =
                (0..n).map(|i| if i % 2 == 0 { inputs[i] } else { fixed[i] }).collect();
            place(kind, &b.rows, &outs, &mixed, n, word);
            // One wire for all equal bits, so operands and wires repeat.
            let shared: Vec<_> = (0..n).map(|i| 2 + fixed[i]).collect();
            place(kind, &b.rows, &outs, &shared, 2, word);
            cases += 5;
        }
        println!("{kind:?} {n} {}", outs.iter().map(usize::to_string).collect::<Vec<_>>().join(" "));
        for (op, x, y, out) in &b.rows {
            println!("{op:?} {x} {y} {out}");
        }
    }
    println!("Cases {cases}");
}
