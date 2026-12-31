//! Record which wire each pinned circuit builder returns for a gate request.
#![allow(dead_code)]

trait CircuitTrait {
    fn zero(&mut self) -> usize;
    fn one(&mut self) -> usize;
    fn xor_wire(&mut self, x: usize, y: usize) -> usize;
    fn or_wire(&mut self, x: usize, y: usize) -> usize;
    fn and_wire(&mut self, x: usize, y: usize) -> usize;
}

/// `CircuitAdapter` of builder.rs with its own gate list.
mod adapter {
    use super::CircuitTrait;
    #[derive(Debug, Clone)]
    pub enum GateOperation {
        Base(Operation<bool>),
    }
    include!("operation.rs");
    #[derive(Default)]
    pub struct Templates;
    pub struct CircuitAdapter {
        pub next_wire: usize,
        pub zero: Option<usize>,
        pub one: Option<usize>,
        pub gates: Vec<GateOperation>,
        pub templates: Templates,
    }
    include!("adapter.rs");
}

/// The gate counters of the other builders.
#[derive(Default)]
struct Counts {
    direct_xor: usize,
    direct_or: usize,
    direct_and: usize,
}

/// `Count` and `Eval` of ziren.rs share the pinned folding macro.
mod counting {
    use super::CircuitTrait;
    include!("fold.rs");
    #[derive(Default)]
    pub struct Count {
        pub next: usize,
        pub xor: usize,
        pub or: usize,
        pub and: usize,
    }
    impl Count {
        fold_rules!();
        fn fresh_one(&mut self) -> usize {
            self.next += 1;
            self.next - 1
        }
    }
    include!("count.rs");
    #[derive(Default)]
    pub struct Eval {
        pub bits: Vec<bool>,
        pub xor: usize,
        pub or: usize,
        pub and: usize,
    }
    impl Eval {
        fold_rules!();
        fn get(&self, w: usize) -> bool {
            self.bits[w]
        }
        fn alloc(&mut self, v: bool) -> usize {
            self.bits.push(v);
            self.bits.len() - 1
        }
    }
    include!("eval.rs");
}

/// `Plan` and `Streaming` of stream.rs. Labels are opaque here, and every wire
/// is pinned, so no slot is reused.
mod streaming {
    use super::{CircuitTrait, Counts};
    #[derive(Default)]
    pub struct Plan {
        pub next: usize,
        pub counts: Counts,
    }
    impl Plan {
        fn used(&mut self, _: usize) {}
        fn alloc(&mut self) -> usize {
            self.next += 1;
            self.next - 1
        }
    }
    include!("plan.rs");
    #[derive(Default)]
    pub struct Streaming {
        pub value: Vec<bool>,
        pub label0: Vec<u128>,
        pub counts: Counts,
    }
    impl Streaming {
        fn consume(&mut self, _: usize) {}
        fn alloc_with(&mut self, value: bool, label: u128) -> usize {
            self.value.push(value);
            self.label0.push(label);
            self.value.len() - 1
        }
        fn non_free(&mut self, x: usize, y: usize, is_or: bool) -> usize {
            let (a, b) = (self.value[x], self.value[y]);
            self.alloc_with(if is_or { a | b } else { a & b }, 0)
        }
    }
    include!("streaming.rs");
}

use adapter::{CircuitAdapter, GateOperation, Operation};
use counting::{Count, Eval};
use streaming::{Plan, Streaming};

const NEXT: usize = 40;

/// A builder with `NEXT` wires and the gates it has emitted, by kind.
trait Backend: CircuitTrait {
    fn new(bits: &[bool]) -> Self;
    /// Emitted XOR, OR and AND gates.
    fn emitted(&self) -> [usize; 3];
    /// The value of a wire, where the builder keeps one.
    fn value(&self, _: usize) -> Option<bool> {
        None
    }
}

impl Backend for CircuitAdapter {
    fn new(_: &[bool]) -> Self {
        let b = CircuitAdapter::default();
        assert_eq!((b.next_wire, b.zero, b.one, b.gates.len()), (2, Some(0), Some(1), 0));
        CircuitAdapter { next_wire: NEXT, ..b }
    }
    fn emitted(&self) -> [usize; 3] {
        let mut n = [0; 3];
        for GateOperation::Base(op) in &self.gates {
            match op {
                Operation::Add(..) => n[0] += 1,
                Operation::Or(..) => n[1] += 1,
                Operation::Mul(..) => n[2] += 1,
                Operation::Const(..) => panic!("unexpected constant gate"),
            }
        }
        n
    }
}
impl Backend for Count {
    fn new(_: &[bool]) -> Self {
        Count { next: NEXT, ..Default::default() }
    }
    fn emitted(&self) -> [usize; 3] {
        [self.xor, self.or, self.and]
    }
}
impl Backend for Eval {
    fn new(bits: &[bool]) -> Self {
        Eval { bits: bits.to_vec(), ..Default::default() }
    }
    fn emitted(&self) -> [usize; 3] {
        [self.xor, self.or, self.and]
    }
    fn value(&self, w: usize) -> Option<bool> {
        Some(self.bits[w])
    }
}
impl Backend for Plan {
    fn new(_: &[bool]) -> Self {
        Plan { next: NEXT, ..Default::default() }
    }
    fn emitted(&self) -> [usize; 3] {
        [self.counts.direct_xor, self.counts.direct_or, self.counts.direct_and]
    }
}
impl Backend for Streaming {
    fn new(bits: &[bool]) -> Self {
        Streaming { value: bits.to_vec(), label0: vec![0; bits.len()], ..Default::default() }
    }
    fn emitted(&self) -> [usize; 3] {
        [self.counts.direct_xor, self.counts.direct_or, self.counts.direct_and]
    }
    fn value(&self, w: usize) -> Option<bool> {
        Some(self.value[w])
    }
}

fn class(x: usize, y: usize) -> &'static str {
    match (x, y) {
        (0, 0) => "zeroZero",
        (0, 1) => "zeroOne",
        (1, 0) => "oneZero",
        (1, 1) => "oneOne",
        (0, _) => "zeroWire",
        (1, _) => "oneWire",
        (_, 0) => "wireZero",
        (_, 1) => "wireOne",
        _ if x == y => "same",
        _ => "distinct",
    }
}

fn probe<B: Backend>(name: &str) {
    for (k, op) in ["xor", "or", "and"].into_iter().enumerate() {
        for x in 0..NEXT {
            for y in 0..NEXT {
                for (a, c) in [(false, false), (false, true), (true, false), (true, true)] {
                    if x == y && a != c {
                        continue;
                    }
                    let mut bits = [false; NEXT];
                    (bits[x], bits[y]) = (a, c);
                    (bits[0], bits[1]) = (false, true);
                    let (a, c) = (bits[x], bits[y]);
                    let mut b = B::new(&bits);
                    assert_eq!((b.zero(), b.one()), (0, 1));
                    let out = match k {
                        0 => b.xor_wire(x, y),
                        1 => b.or_wire(x, y),
                        _ => b.and_wire(x, y),
                    };
                    let mut gates = [0; 3];
                    // The two constants take precedence over an operand.
                    let result = if out == NEXT {
                        gates[k] = 1;
                        if let Some(v) = b.value(out) {
                            assert_eq!(v, [a ^ c, a | c, a & c][k], "{name} gate value");
                        }
                        "gate"
                    } else if out == 0 {
                        "zero"
                    } else if out == 1 {
                        "one"
                    } else if out == x {
                        "left"
                    } else if out == y {
                        "right"
                    } else {
                        panic!("{name} returns an unrelated wire")
                    };
                    assert_eq!(b.emitted(), gates, "{name} emits an unexpected gate");
                    println!("{name} {op} {} {result}", class(x, y));
                }
            }
        }
    }
}

fn main() {
    probe::<CircuitAdapter>("CircuitAdapter");
    probe::<Count>("Count");
    probe::<Eval>("Eval");
    probe::<Plan>("Plan");
    probe::<Streaming>("Streaming");
}
