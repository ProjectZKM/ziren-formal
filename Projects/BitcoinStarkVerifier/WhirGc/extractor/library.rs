//! Record the binary-tower and Blake3 gadgets of the tape.
//!
//! The 128-bit product, the square and the Blake3 mixing function are recorded
//! gate by gate. The inversion chain and the compression function are recorded
//! as calls to them, with opaque words.
#![allow(dead_code, unused, clippy::all)]

trait CircuitTrait {
    fn zero(&mut self) -> usize;
    fn one(&mut self) -> usize;
    fn xor_wire(&mut self, x: usize, y: usize) -> usize;
    fn or_wire(&mut self, x: usize, y: usize) -> usize;
    fn and_wire(&mut self, x: usize, y: usize) -> usize;
}

mod tower {
    use super::CircuitTrait;
    include!("tower.rs");
}

mod blake3 {
    use super::CircuitTrait;
    include!("mix.rs");
    pub fn mix(b: &mut impl CircuitTrait, w: &[usize]) -> Vec<usize> {
        let mut state = [[0; 32]; 16];
        for i in 0..4 {
            state[i].copy_from_slice(&w[32 * i..32 * i + 32]);
        }
        let x = w[128..160].try_into().unwrap();
        let y = w[160..192].try_into().unwrap();
        g(b, &mut state, 0, 1, 2, 3, x, y);
        assert!(state[4..].iter().flatten().all(|&w| w == 0));
        state[..4].concat()
    }
}

/// The inversion chain over opaque words.
mod chain {
    use super::{CircuitTrait, Recorder};
    pub const W: usize = 128;
    pub mod tower {
        use super::super::Recorder;
        pub fn square(b: &mut Recorder, x: &[usize]) -> Vec<usize> {
            let i = b.word(x);
            let (k, out) = b.block(super::W);
            println!("Square {i} {k}");
            out
        }
        pub fn mul(b: &mut Recorder, x: &[usize], y: &[usize]) -> Vec<usize> {
            let (i, j) = (b.word(x), b.word(y));
            let (k, out) = b.block(super::W);
            println!("Product {i} {j} {k}");
            out
        }
    }
    include!("inverse.rs");
}

/// The compression function over opaque words.
mod compression {
    use super::Recorder;
    pub const W: usize = 32;
    include!("compress.rs");

    /// A word as a literal or by its number.
    fn name(b: &Recorder, w: &U32) -> String {
        if w.iter().all(|&x| x < 2) {
            format!("k{}", w.iter().enumerate().fold(0u32, |a, (i, &x)| a | (x as u32) << i))
        } else {
            format!("w{}", b.word(w))
        }
    }

    fn xor_u32(b: &mut Recorder, x: U32, y: U32) -> U32 {
        let (i, j) = (name(b, &x), name(b, &y));
        let (k, out) = b.block(W);
        println!("Xor {i} {j} w{k}");
        out.try_into().unwrap()
    }

    /// The calls change only the four named state words, so their positions
    /// determine the data flow.
    fn g(b: &mut Recorder, state: &mut [U32; 16], i: usize, j: usize, k: usize, l: usize, x: U32, y: U32) {
        let row = state.iter().map(|w| name(b, w)).collect::<Vec<_>>().join(" ");
        println!("Mix {i} {j} {k} {l} {} {} {row}", name(b, &x), name(b, &y));
        for i in [i, j, k, l] {
            state[i] = b.block(W).1.try_into().unwrap();
        }
    }

    pub fn run(counter: u64) {
        let b = &mut Recorder { next: W, rows: vec![] };
        let mut word = || -> U32 { b.block(W).1.try_into().unwrap() };
        let cv: [U32; 8] = core::array::from_fn(|_| word());
        let block: [U32; 16] = core::array::from_fn(|_| word());
        let (len, flags) = (word(), word());
        println!("Compress {counter}");
        let out = compress(b, &cv, &block, counter, len, flags);
        println!("Return {}", out.iter().map(|w| name(b, w)).collect::<Vec<_>>().join(" "));
    }
}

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
        self.next += 1;
        self.rows.push((op, x, y, self.next - 1));
        self.next - 1
    }

    /// A fresh word and its number.
    fn block(&mut self, n: usize) -> (usize, Vec<usize>) {
        assert_eq!(self.next % n, 0);
        self.next += n;
        (self.next / n - 1, (self.next - n..self.next).collect())
    }

    fn word(&self, w: &[usize]) -> usize {
        let k = w[0] / w.len();
        assert!(w.iter().enumerate().all(|(i, &x)| x == k * w.len() + i), "a word was taken apart");
        k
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

#[derive(Clone, Copy, Debug)]
enum Gadget {
    Multiply,
    Double,
    Mixer,
}

/// The product at the level of `n` bits by the defining relation of the tower.
fn product(n: usize, x: u128, y: u128) -> u128 {
    if n == 1 {
        return x & y;
    }
    let (h, mask) = (n / 2, (1u128 << (n / 2)) - 1);
    let (a, b, c, d) = (x & mask, x >> h, y & mask, y >> h);
    let bd = product(h, b, d);
    let generator = if h == 1 { 1 } else { 1 << (h / 2) };
    let low = product(h, a, c) ^ bd;
    let high = product(h, a, d) ^ product(h, b, c) ^ product(h, generator, bd);
    low | high << h
}

impl Gadget {
    fn inputs(self) -> usize {
        match self {
            Gadget::Multiply => 256,
            Gadget::Double => 128,
            Gadget::Mixer => 192,
        }
    }

    fn build(self, b: &mut impl CircuitTrait, w: &[usize]) -> Vec<usize> {
        match self {
            Gadget::Multiply => tower::mul(b, &w[..128], &w[128..]),
            Gadget::Double => tower::square(b, w),
            Gadget::Mixer => blake3::mix(b, w),
        }
    }

    fn expected(self, w: &[bool]) -> Vec<bool> {
        let read = |w: &[bool]| w.iter().enumerate().fold(0u128, |a, (i, &b)| a | (b as u128) << i);
        let bits = |x: u128, n: usize| (0..n).map(|i| x >> i & 1 == 1).collect::<Vec<_>>();
        match self {
            Gadget::Multiply => bits(product(128, read(&w[..128]), read(&w[128..])), 128),
            Gadget::Double => bits(product(128, read(w), read(w)), 128),
            Gadget::Mixer => {
                let v: Vec<u32> = w.chunks(32).map(|c| read(c) as u32).collect();
                let (mut a, mut b, mut c, mut d) = (v[0], v[1], v[2], v[3]);
                for (m, r, s) in [(v[4], 16, 12), (v[5], 8, 7)] {
                    a = a.wrapping_add(b).wrapping_add(m);
                    d = (d ^ a).rotate_right(r);
                    c = c.wrapping_add(d);
                    b = (b ^ c).rotate_right(s);
                }
                [a, b, c, d].iter().flat_map(|&x| bits(x as u128, 32)).collect()
            }
        }
    }
}

/// Every request on the chosen host wires must be the image of its row, and
/// the host gates must compute the gadget.
fn place(kind: Gadget, rows: &[Row], outs: &[usize], wiring: &[usize], fresh: usize, word: &[bool]) {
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
    let mut bits = vec![false; host.inner.next_wire];
    bits[1] = true;
    for (&w, &b) in wiring.iter().zip(word) {
        bits[w] = b;
    }
    for GateOperation::Base(op) in &host.inner.gates {
        match *op {
            Operation::Add(d, x, y) => bits[d] = bits[x] ^ bits[y],
            Operation::Mul(d, x, y) => bits[d] = bits[x] & bits[y],
            Operation::Or(d, x, y) => bits[d] = bits[x] | bits[y],
            Operation::Const(..) => panic!("unexpected constant gate"),
        }
    }
    let got: Vec<bool> = result.iter().map(|&w| bits[w]).collect();
    assert_eq!(got, kind.expected(word), "{kind:?}");
}

fn main() {
    let native = match std::env::args().nth(1).as_deref() {
        None => true,
        Some("--record-only") => false,
        Some(arg) => panic!("unknown argument {arg}"),
    };
    let mut cases = 0;
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    for kind in [Gadget::Multiply, Gadget::Double, Gadget::Mixer] {
        let n = kind.inputs();
        let inputs: Vec<usize> = (2..2 + n).collect();
        let mut b = Recorder { next: 2 + n, rows: vec![] };
        let outs = kind.build(&mut b, &inputs);
        for case in 0..if native { 24 } else { 0 } {
            let word: Vec<bool> = (0..n)
                .map(|i| {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    match case {
                        0 => false,
                        1 => true,
                        2 => i == 0,
                        3 => i == n - 1,
                        _ => seed >> 33 & 1 == 1,
                    }
                })
                .collect();
            let fixed: Vec<_> = word.iter().map(|&b| b as usize).collect();
            let reversed: Vec<_> = inputs.iter().rev().copied().collect();
            let mixed: Vec<_> = (0..n).map(|i| if i % 2 == 0 { inputs[i] } else { fixed[i] }).collect();
            let shared: Vec<_> = fixed.iter().map(|b| 2 + b).collect();
            for (wiring, fresh) in [(&inputs, n), (&reversed, n), (&fixed, 0), (&mixed, n), (&shared, 2)] {
                place(kind, &b.rows, &outs, wiring, fresh, &word);
                cases += 1;
            }
        }
        println!("{kind:?} {n} {}", outs.iter().map(usize::to_string).collect::<Vec<_>>().join(" "));
        for (op, x, y, out) in &b.rows {
            println!("{op:?} {x} {y} {out}");
        }
    }
    let mut b = Recorder { next: chain::W, rows: vec![] };
    let x = b.block(chain::W).1;
    println!("Inverse {}", b.word(&x));
    let y = chain::inverse(&mut b, &x);
    println!("Return {}", b.word(&y));
    compression::run(0x0102_0304_0506_0708);
    compression::run(0xfffe_fdfc_fbfa_f9f8);
    println!("Cases {cases}");
}
