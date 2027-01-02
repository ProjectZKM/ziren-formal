//! Row-level tests of the extraction.
//!
//! `--columns` writes, for every module, the variable layout, the fields of the witness
//! structure and where each conjunct and port comes from.  `--rows` executes the programs of
//! [`programs`], traces every shard with the machine's own `generate_trace`, and writes for
//! every module
//!
//! - `<Chip>.<Module>.rows`: one witness per line, in the order of the fields of `W`, for the
//!   real rows the module's specialization covers and for single-cell perturbations of them;
//! - `<Chip>.<Module>.main` (selected CPU, memory and SHA chips): the complete main row, including
//!   columns a specialization omits from its witness, with the same tag as the Rust reference.
//! - `<Chip>.<Module>.rust`: for the same rows, every value the chip's `eval` passes to
//!   `assert_zero` and every message it sends or receives, from [`RowBuilder`].
//!
//! [`RowBuilder`] is an `AirBuilder` over field elements.  It shares no code with the
//! extraction.  The fresh variables of a witness are solved from the module's own constraints
//! ([`complete`]); the Lean side checks every constraint on the result, so that step is not
//! trusted.

use std::{
    cell::Cell,
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fmt::Write as _,
    fs,
    io::{BufWriter, Write},
    panic::{catch_unwind, AssertUnwindSafe},
    path::Path,
    rc::Rc,
};

use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use zkm_core_executor::{syscalls::SyscallCode, Instruction, Program};
use zkm_core_machine::{io::ZKMStdin, utils::shard_records, MipsAir};
use zkm_pcs::{
    koala_bear_poseidon2::KoalaBearPoseidon2, AirLookup, Chip, CpuProver, LookupScope, MachineAir,
    MachineProver,
    MachineRecord, MessageBuilder, ZKMCoreOpts, PROOF_MAX_NUM_PVS,
};
use zkm_picus::{
    lean,
    lower::VarLayout,
    pcl::{Felt, PicusConstraint, PicusExpr, PicusModule, PicusProgram},
    picus_builder::{ModuleTrace, MODULE_TRACES},
};

use crate::Args;

const P: u64 = 0x7f00_0001;

// ---------------------------------------------------------------------------------------------
// The chip's own `eval` on one concrete row.
// ---------------------------------------------------------------------------------------------

/// An `AirBuilder` whose variables and expressions are field elements.
pub struct RowBuilder {
    preprocessed: RowMajorMatrix<Felt>,
    main: RowMajorMatrix<Felt>,
    public_values: Vec<Felt>,
    pub asserts: Vec<Felt>,
    pub sends: Vec<(AirLookup<Felt>, LookupScope)>,
    pub receives: Vec<(AirLookup<Felt>, LookupScope)>,
    /// How often `eval` asked for a row-position flag.
    pub position_flags: Cell<usize>,
}

impl AirBuilder for RowBuilder {
    type F = Felt;
    type Expr = Felt;
    type Var = Felt;
    type PreprocessedWindow = RowMajorMatrix<Felt>;
    type MainWindow = RowMajorMatrix<Felt>;
    type PublicVar = Felt;
    type PeriodicVar = Felt;

    fn main(&self) -> Self::MainWindow {
        self.main.clone()
    }

    fn preprocessed(&self) -> &Self::PreprocessedWindow {
        &self.preprocessed
    }

    // The extraction reads a row as both the first and the last one.
    fn is_first_row(&self) -> Self::Expr {
        self.position_flags.set(self.position_flags.get() + 1);
        Felt::ONE
    }

    fn is_last_row(&self) -> Self::Expr {
        self.position_flags.set(self.position_flags.get() + 1);
        Felt::ONE
    }

    fn is_transition(&self) -> Self::Expr {
        self.position_flags.set(self.position_flags.get() + 1);
        Felt::ZERO
    }

    fn assert_zero<I: Into<Self::Expr>>(&mut self, x: I) {
        self.asserts.push(x.into());
    }

    fn public_values(&self) -> &[Self::PublicVar] {
        &self.public_values
    }
}

impl MessageBuilder<AirLookup<Felt>> for RowBuilder {
    fn send(&mut self, message: AirLookup<Felt>, scope: LookupScope) {
        self.sends.push((message, scope));
    }

    fn receive(&mut self, message: AirLookup<Felt>, scope: LookupScope) {
        self.receives.push((message, scope));
    }
}

#[derive(Clone)]
struct Message {
    is_send: bool,
    kind: String,
    global: bool,
    multiplicity: u32,
    values: Vec<u32>,
}

struct Evaluation {
    asserts: Vec<u32>,
    messages: Vec<Message>,
    position_flags: usize,
}

type MipsChip = Chip<Felt, MipsAir<Felt>>;

fn felts(values: &[u32]) -> Vec<Felt> {
    values.iter().map(|v| Felt::from_u32(*v)).collect()
}

fn evaluate(chip: &MipsChip, row: &Row) -> Evaluation {
    let width = row.main.len();
    let prep_width = row.prep.len().max(1);
    let mut main = felts(&row.main);
    main.extend(std::iter::repeat_n(Felt::ZERO, width));
    let mut prep = felts(&row.prep);
    prep.resize(2 * prep_width, Felt::ZERO);
    let mut builder = RowBuilder {
        preprocessed: RowMajorMatrix::new(prep, prep_width),
        main: RowMajorMatrix::new(main, width),
        public_values: felts(&row.public),
        asserts: Vec::new(),
        sends: Vec::new(),
        receives: Vec::new(),
        position_flags: Cell::new(0),
    };
    chip.air.eval(&mut builder);
    let message = |is_send: bool, (l, scope): &(AirLookup<Felt>, LookupScope)| Message {
        is_send,
        kind: format!("{:?}", l.kind),
        global: *scope == LookupScope::Global,
        multiplicity: l.multiplicity.as_canonical_u32(),
        values: l.values.iter().map(|v| v.as_canonical_u32()).collect(),
    };
    let messages = builder
        .sends
        .iter()
        .map(|m| message(true, m))
        .chain(builder.receives.iter().map(|m| message(false, m)))
        .collect();
    Evaluation {
        asserts: builder.asserts.iter().map(|v| v.as_canonical_u32()).collect(),
        messages,
        position_flags: builder.position_flags.get(),
    }
}

/// The messages of the lookup columns the prover commits to, on the same row.
fn committed(chip: &MipsChip, row: &Row) -> Vec<(bool, String, bool, u32, Vec<u32>)> {
    let main = felts(&row.main);
    let prep = felts(&row.prep);
    let mut out = Vec::new();
    for (is_send, lookups) in [(true, chip.sends()), (false, chip.receives())] {
        for l in lookups {
            let m: Felt = l.multiplicity.apply::<Felt, Felt>(&prep, &main);
            let values =
                l.values.iter().map(|v| v.apply::<Felt, Felt>(&prep, &main).as_canonical_u32());
            out.push((
                is_send,
                format!("{:?}", l.kind),
                l.scope == LookupScope::Global,
                m.as_canonical_u32(),
                values.collect(),
            ));
        }
    }
    out.sort();
    out
}

// ---------------------------------------------------------------------------------------------
// Extracted modules and witness completion.
// ---------------------------------------------------------------------------------------------

struct ModuleInfo {
    name: String,
    module: PicusModule,
    trace: ModuleTrace,
    vars: Vec<usize>,
    /// The equations that mention a fresh variable, with those variables.
    solvable: Vec<(usize, Vec<usize>)>,
    opaque: bool,
}

pub(crate) struct ChipInfo {
    layout: VarLayout,
    has_preprocessed: bool,
    modules: Vec<ModuleInfo>,
}

fn add(a: u64, b: u64) -> u64 {
    (a + b) % P
}

fn sub(a: u64, b: u64) -> u64 {
    (a + P - b) % P
}

fn mul(a: u64, b: u64) -> u64 {
    a * b % P
}

fn pow(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul(acc, base);
        }
        base = mul(base, base);
        exp >>= 1;
    }
    acc
}

fn value(e: &PicusExpr, env: &[u64]) -> u64 {
    match e {
        PicusExpr::Const(c) => c % P,
        PicusExpr::Var(v) => env[*v],
        PicusExpr::Add(a, b) => add(value(a, env), value(b, env)),
        PicusExpr::Sub(a, b) => sub(value(a, env), value(b, env)),
        PicusExpr::Mul(a, b) => mul(value(a, env), value(b, env)),
        PicusExpr::Div(a, b) => mul(value(a, env), pow(value(b, env), P - 2)),
        PicusExpr::Neg(a) => sub(0, value(a, env)),
        PicusExpr::Pow(k, a) => pow(value(a, env), *k),
    }
}

fn expr_vars(e: &PicusExpr, out: &mut BTreeSet<usize>) {
    match e {
        PicusExpr::Const(_) => {}
        PicusExpr::Var(v) => {
            out.insert(*v);
        }
        PicusExpr::Add(a, b)
        | PicusExpr::Sub(a, b)
        | PicusExpr::Mul(a, b)
        | PicusExpr::Div(a, b) => {
            expr_vars(a, out);
            expr_vars(b, out);
        }
        PicusExpr::Neg(a) | PicusExpr::Pow(_, a) => expr_vars(a, out),
    }
}

fn module_info(m: &PicusModule, trace: ModuleTrace, layout: &VarLayout) -> ModuleInfo {
    let vars: Vec<usize> = lean::witness_vars(m).into_iter().collect();
    let fresh = layout.fresh_base();
    let mut solvable = Vec::new();
    for (i, c) in m.constraints.iter().enumerate() {
        if let PicusConstraint::Eq(e) = c {
            let mut used = BTreeSet::new();
            expr_vars(e, &mut used);
            let used: Vec<usize> = used.into_iter().filter(|v| *v >= fresh).collect();
            if !used.is_empty() {
                solvable.push((i, used));
            }
        }
    }
    ModuleInfo {
        name: m.name.clone(),
        module: m.clone(),
        trace,
        vars,
        solvable,
        opaque: lean::is_opaque(m),
    }
}

/// The witness of `row`: columns and public values by the layout, and every fresh variable
/// solved from its binding if it has one, and otherwise from the first equation that is linear
/// in it once the others are known.  A variable
/// no equation determines is zero.
fn complete(chip: &ChipInfo, m: &ModuleInfo, row: &Row) -> Vec<u32> {
    let layout = &chip.layout;
    let size = m.vars.last().map_or(0, |v| v + 1).max(layout.fresh_base());
    let mut env = vec![0u64; size];
    for (col, v) in row.main.iter().enumerate() {
        env[layout.main(0, col)] = *v as u64;
    }
    for (col, v) in row.prep.iter().enumerate() {
        env[layout.preprocessed(0, col)] = *v as u64;
    }
    for (i, v) in row.public.iter().enumerate() {
        env[layout.public(i)] = *v as u64;
    }
    let mut known = vec![true; size];
    for v in &m.vars {
        if *v >= layout.fresh_base() {
            known[*v] = false;
        }
    }
    // A reified variable is defined by its binding, so the bindings are solved to a fixed
    // point before any other equation may determine a variable.
    let (first, last) = m.trace.bindings;
    let mut bound = true;
    loop {
        let mut progress = false;
        for (i, used) in &m.solvable {
            if bound && !(first..last).contains(i) {
                continue;
            }
            let unknown: Vec<usize> = used.iter().copied().filter(|v| !known[*v]).collect();
            let [x] = unknown[..] else { continue };
            let PicusConstraint::Eq(e) = &m.module.constraints[*i] else { unreachable!() };
            let at = |env: &mut Vec<u64>, v: u64| {
                env[x] = v;
                value(e, env)
            };
            let (p0, p1, p2) = (at(&mut env, 0), at(&mut env, 1), at(&mut env, 2));
            let slope = sub(p1, p0);
            if slope != 0 && add(p2, p0) == add(p1, p1) {
                env[x] = mul(sub(0, p0), pow(slope, P - 2));
                known[x] = true;
                progress = true;
            } else {
                env[x] = 0;
            }
        }
        if !progress && !bound {
            break;
        }
        bound &= progress;
    }
    m.vars.iter().map(|v| env[*v] as u32).collect()
}

// ---------------------------------------------------------------------------------------------
// `--columns`.
// ---------------------------------------------------------------------------------------------

fn quoted(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

fn list<T>(items: impl IntoIterator<Item = T>, f: impl Fn(T) -> String) -> String {
    format!("[{}]", items.into_iter().map(f).collect::<Vec<_>>().join(","))
}

fn optional(v: Option<impl ToString>) -> String {
    v.map_or("null".to_string(), |v| v.to_string())
}

fn module_json(m: &ModuleInfo, origins: Option<&(Vec<String>, Vec<String>)>) -> String {
    let t = &m.trace;
    let lookups = list(&t.lookups, |l| {
        let ports = list(&l.ports, |p| {
            format!(
                "{{\"origin\":{},\"input\":{},\"slot\":{},\"constant\":{}}}",
                quoted(&p.origin),
                p.input,
                optional(p.slot),
                optional(p.constant)
            )
        });
        format!(
            "{{\"send\":{},\"index\":{},\"kind\":{},\"global\":{},\"multiplicity\":{},\
             \"constraints\":[{},{}],\"calls\":[{},{}],\"ports\":{}}}",
            l.is_send,
            l.index,
            quoted(&l.kind),
            l.global,
            optional(l.multiplicity),
            l.constraints.0,
            l.constraints.1,
            l.calls.0,
            l.calls.1,
            ports
        )
    });
    let empty = (Vec::new(), Vec::new());
    let (ins, outs) = origins.unwrap_or(&empty);
    format!(
        "{{\"name\":{},\"lean\":{},\"opaque\":{},\"vars\":{},\"constraints\":{},\"calls\":{},\
         \"callees\":{},\"inputs\":{},\"outputs\":{},\"input_origins\":{},\"output_origins\":{},\
         \"env\":{},\"lookups_ignored\":{},\"air\":{},\"bindings\":[{},{}],\"lookups\":{}}}",
        quoted(&m.name),
        quoted(&lean::lean_ident(&m.name)),
        m.opaque,
        list(&m.vars, |v| v.to_string()),
        m.module.constraints.len(),
        m.module.calls.len(),
        list(&m.module.calls, |c| quoted(&c.mod_name)),
        m.module.inputs.len(),
        m.module.outputs.len(),
        list(ins, |o| quoted(o)),
        list(outs, |o| quoted(o)),
        list(&t.env, |(k, v)| format!("[{k},{v}]")),
        t.lookups_ignored,
        list(&t.air, |i| optional(*i)),
        t.bindings.0,
        t.bindings.1,
        lookups
    )
}

fn chip_info(chip: &MipsChip, program: &PicusProgram) -> ChipInfo {
    let layout = VarLayout {
        main_width: chip.air.width(),
        prep_width: chip.preprocessed_width().max(1),
        num_public: PROOF_MAX_NUM_PVS,
    };
    let traces = MODULE_TRACES.lock().unwrap();
    let modules = program
        .modules()
        .values()
        .map(|m| module_info(m, traces.get(&m.name).cloned().unwrap_or_default(), &layout))
        .collect();
    ChipInfo { layout, has_preprocessed: chip.preprocessed_width() > 0, modules }
}

fn columns_json(chip: &MipsChip, info: &ChipInfo, names: &HashMap<usize, String>) -> String {
    let origins = zkm_picus::picus_builder::PORT_ORIGINS.lock().unwrap();
    let l = &info.layout;
    let named: BTreeMap<usize, &String> =
        names.iter().filter(|(k, _)| **k < l.main_width).map(|(k, v)| (*k, v)).collect();
    format!(
        "{{\"chip\":{},\"lean\":{},\"main_width\":{},\"preprocessed_width\":{},\
         \"has_preprocessed\":{},\"public_values\":{},\"main\":{},\"next\":{},\
         \"preprocessed\":{},\"next_preprocessed\":{},\"public\":{},\"fresh\":{},\
         \"names\":{{{}}},\"modules\":{}}}\n",
        quoted(&chip.name()),
        quoted(&lean::lean_ident(&chip.name())),
        l.main_width,
        l.prep_width,
        info.has_preprocessed,
        l.num_public,
        l.main(0, 0),
        l.main(1, 0),
        l.preprocessed(0, 0),
        l.preprocessed(1, 0),
        l.public(0),
        l.fresh_base(),
        named.iter().map(|(k, v)| format!("\"{k}\":{}", quoted(v))).collect::<Vec<_>>().join(","),
        list(&info.modules, |m| module_json(m, origins.get(&m.name)))
    )
}

/// Writes `<dir>/<Chip>.json` for a chip that was just extracted.
pub(crate) fn write_columns(
    chip: &MipsChip,
    program: &PicusProgram,
    names: &HashMap<usize, String>,
    dir: &Path,
) -> ChipInfo {
    fs::create_dir_all(dir).expect("columns directory");
    let info = chip_info(chip, program);
    let path = dir.join(format!("{}.json", lean::lean_ident(&chip.name())));
    fs::write(&path, columns_json(chip, &info, names)).expect("write columns");
    info
}

// ---------------------------------------------------------------------------------------------
// Programs.
// ---------------------------------------------------------------------------------------------

/// A program assembled from MIPS32 machine words, decoded by the executor's own decoder.
#[derive(Default)]
struct Asm(Vec<u32>);

const ZERO: u32 = 0;
const V0: u32 = 2;
const A0: u32 = 4;
const A1: u32 = 5;

impl Asm {
    fn word(&mut self, w: u32) {
        self.0.push(w);
    }

    /// `SPECIAL` with the given function code.
    fn r(&mut self, funct: u32, rs: u32, rt: u32, rd: u32, sa: u32) {
        self.word(rs << 21 | rt << 16 | rd << 11 | sa << 6 | funct);
    }

    fn special2(&mut self, funct: u32, rs: u32, rt: u32, rd: u32) {
        self.word(0x1c << 26 | rs << 21 | rt << 16 | rd << 11 | funct);
    }

    fn special3(&mut self, funct: u32, rs: u32, rt: u32, rd: u32, sa: u32) {
        self.word(0x1f << 26 | rs << 21 | rt << 16 | rd << 11 | sa << 6 | funct);
    }

    fn i(&mut self, op: u32, rs: u32, rt: u32, imm: u32) {
        self.word(op << 26 | rs << 21 | rt << 16 | (imm & 0xffff));
    }

    /// `reg := value` with `lui` and `ori`.
    fn li(&mut self, reg: u32, value: u32) {
        self.i(0x0f, 0, reg, value >> 16);
        self.i(0x0d, reg, reg, value);
    }

    fn sw(&mut self, rt: u32, base: u32, offset: u32) {
        self.i(0x2b, base, rt, offset);
    }

    /// Stores `words` at `addr` through register 28.
    fn store(&mut self, addr: u32, words: &[u32]) {
        for (i, w) in words.iter().enumerate() {
            if i % 64 == 0 {
                self.li(28, addr + 4 * i as u32);
            }
            self.li(8, *w);
            self.sw(8, 28, 4 * (i % 64) as u32);
        }
    }

    fn syscall(&mut self, code: u32, a0: u32, a1: u32) {
        self.li(V0, code);
        self.li(A0, a0);
        self.li(A1, a1);
        self.word(0x0000_000c);
    }

    /// Commit the eight words of both digests, which the executor requires before a halt.
    fn commit(&mut self) {
        for (code, seed) in [(SyscallCode::COMMIT, 11), (SyscallCode::COMMIT_DEFERRED_PROOFS, 12)] {
            for (i, w) in words(seed, 8).into_iter().enumerate() {
                // An element of the deferred digest is below the modulus.
                let w = if code == SyscallCode::COMMIT { w } else { w % 0x7f00_0001 };
                self.syscall(code as u32, i as u32, w);
            }
        }
    }

    fn program(self) -> Program {
        let instructions =
            self.0.iter().map(|w| Instruction::decode_from(*w).expect("decode")).collect();
        Program::new(instructions, 0, 0)
    }
}

const EDGES: [u32; 10] =
    [0, 1, 2, 0x7f, 0xff, 0x1234_5678, 0x7fff_ffff, 0x8000_0000, 0xffff_fffe, 0xffff_ffff];

fn pairs() -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    for (i, b) in EDGES.iter().enumerate() {
        out.push((*b, EDGES[(i * 3 + 1) % EDGES.len()]));
        out.push((*b, EDGES[(i * 7 + 4) % EDGES.len()]));
    }
    out.extend([(0x89ab_cdef, 5), (0x0123_4567, 31), (0xdead_beef, 0x21), (17, 0x8000_0003)]);
    out
}

/// A destination register, sometimes `$zero`.
fn dest(k: usize) -> u32 {
    if k % 7 == 3 {
        ZERO
    } else {
        11 + (k % 8) as u32
    }
}

/// `add`, `sub`, the comparisons, the bitwise operations, the shifts and `mul`, on registers
/// and on immediates.
fn alu() -> Program {
    let mut asm = Asm::default();
    for (n, (b, c)) in pairs().into_iter().enumerate() {
        asm.li(9, b);
        asm.li(10, c);
        // add addu sub subu and or xor nor slt sltu
        for (k, funct) in
            [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x2a, 0x2b].into_iter().enumerate()
        {
            asm.r(funct, 9, 10, dest(n + k), 0);
        }
        // sllv srlv srav rotrv
        for (k, (funct, sa)) in [(0x04, 0), (0x06, 0), (0x07, 0), (0x06, 1)].into_iter().enumerate()
        {
            asm.r(funct, 10, 9, dest(n + k + 1), sa);
        }
        // sll srl sra rotr
        for (k, (funct, rs)) in [(0x00, 0), (0x02, 0), (0x03, 0), (0x02, 1)].into_iter().enumerate()
        {
            asm.r(funct, rs, 9, dest(n + k + 2), c & 31);
        }
        // addi addiu slti sltiu andi ori xori
        for (k, op) in [0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e].into_iter().enumerate() {
            asm.i(op, 9, dest(n + k), c ^ (c >> 16));
        }
        asm.special2(0x02, 9, 10, dest(n));
    }
    asm.program()
}

/// `mult`, `multu`, `div`, `divu`, `mod`, `modu`, the multiply-accumulate family and the
/// moves through `hi` and `lo`.
fn muldiv() -> Program {
    let mut asm = Asm::default();
    for (n, (b, c)) in pairs().into_iter().enumerate() {
        asm.li(9, b);
        asm.li(10, c);
        asm.r(0x18, 9, 10, 0, 0);
        asm.r(0x19, 9, 10, 0, 0);
        asm.r(0x10, 0, 0, dest(n), 0);
        asm.r(0x12, 0, 0, dest(n + 1), 0);
        if c != 0 {
            asm.r(0x1a, 9, 10, 0, 0);
            asm.r(0x1b, 9, 10, 0, 0);
            asm.r(0x1a, 9, 10, dest(n), 3);
            asm.r(0x1b, 9, 10, dest(n + 1), 3);
        }
        for funct in [0x00, 0x01, 0x04, 0x05] {
            asm.special2(funct, 9, 10, 0);
        }
        asm.r(0x11, 9, 0, 0, 0);
        asm.r(0x13, 10, 0, 0, 0);
    }
    asm.program()
}

/// `clz`, `clo`, `movz`, `movn`, `seb`, `seh`, `wsbh`, `ext`, `ins` and an untaken `teq`.
fn misc() -> Program {
    let mut asm = Asm::default();
    for (n, (b, c)) in pairs().into_iter().enumerate() {
        asm.li(9, b);
        asm.li(10, c);
        asm.special2(0x20, 9, 0, dest(n));
        asm.special2(0x21, 9, 0, dest(n + 1));
        asm.r(0x0a, 9, 10, dest(n + 2), 0);
        asm.r(0x0b, 9, 10, dest(n + 4), 0);
        asm.special3(0x20, 0, 9, dest(n + 5), 0x10);
        asm.special3(0x20, 0, 9, dest(n + 6), 0x18);
        asm.special3(0x20, 0, 9, dest(n + 7), 0x02);
        let lsb = c & 31;
        let size = 1 + (b >> 8) % (32 - lsb);
        asm.special3(0x00, 9, 11 + (n % 5) as u32, size - 1, lsb);
        asm.special3(0x04, 9, 11 + (n % 5) as u32, lsb + size - 1, lsb);
        if b != c {
            asm.r(0x34, 9, 10, 0, 0);
        }
    }
    asm.program()
}

fn branches() -> Program {
    let mut asm = Asm::default();
    for (b, c) in [(1u32, 1u32), (1, 2), (0, 0), (0x8000_0000, 1), (0x7fff_ffff, 0xffff_ffff)] {
        asm.li(9, b);
        asm.li(10, c);
        // beq bne blez bgtz bltz bgez: a taken branch skips the instruction after its delay slot.
        for (op, rt) in [(0x04, 10), (0x05, 10), (0x06, 0), (0x07, 0), (0x01, 0), (0x01, 1)] {
            asm.i(op, 9, rt, 2);
            asm.i(0x09, 11, 11, 1);
            asm.i(0x09, 12, 12, 1);
        }
    }
    asm.program()
}

fn jumps() -> Program {
    let mut asm = Asm::default();
    for round in 0..3u32 {
        // j and jal over one instruction, with their delay slots.
        for op in [0x02, 0x03] {
            let at = asm.0.len() as u32;
            asm.word(op << 26 | (at + 3));
            asm.i(0x09, 11, 11, 1);
            asm.i(0x09, 12, 12, 1);
        }
        // jr and jalr.
        for (funct, rd) in [(0x08, 0), (0x09, 31), (0x09, 7 + round), (0x09, 0)] {
            let at = asm.0.len() as u32;
            asm.li(13, 4 * (at + 5));
            asm.r(funct, 13, 0, rd, 0);
            asm.i(0x09, 11, 11, 1);
            asm.i(0x09, 12, 12, 1);
        }
        // bal.
        asm.i(0x01, 0, 0x11, 2);
        asm.i(0x09, 11, 11, 1);
        asm.i(0x09, 12, 12, 1);
    }
    asm.program()
}

fn memory() -> Program {
    let mut asm = Asm::default();
    let base = 0x2765_4320;
    asm.li(27, base);
    asm.li(29, 0x1234_8765);
    asm.li(17, 0x8827_65a5);
    asm.sw(29, 27, 0);
    asm.sw(17, 27, 4);
    // lb lbu lh lhu lw
    for (k, (op, step)) in
        [(0x20, 1), (0x24, 1), (0x21, 2), (0x25, 2), (0x23, 4)].into_iter().enumerate()
    {
        for offset in (0..8).step_by(step) {
            asm.i(op, 27, if offset == 3 { ZERO } else { 18 + k as u32 }, offset as u32);
        }
    }
    for offset in 0..4 {
        asm.i(0x22, 27, 23, offset);
        asm.i(0x26, 27, 24, 4 + offset);
        asm.i(0x28, 27, 17, 8 + offset);
        asm.i(0x23, 27, 16, 8);
        asm.i(0x2a, 27, 29, 12 + offset);
        asm.i(0x2e, 27, 17, 16 + offset);
        asm.i(0x23, 27, 15, 12);
        asm.i(0x23, 27, 14, 16);
    }
    for offset in [0, 2] {
        asm.i(0x29, 27, 17, 20 + offset);
        asm.i(0x23, 27, 15, 20);
    }
    asm.i(0x30, 27, 25, 0);
    asm.i(0x38, 27, 29, 0);
    asm.i(0x23, 27, 14, 0xfffc);
    asm.sw(14, 27, 24);
    asm.program()
}

/// Loads from words of the initial memory image.
fn image() -> Program {
    let base = 0x0020_0000;
    let mut asm = Asm::default();
    asm.li(27, base);
    for i in 0..6 {
        asm.i(0x23, 27, 9 + i, 4 * i);
    }
    asm.sw(9, 27, 8);
    let mut program = asm.program();
    for (i, w) in words(6, 6).into_iter().enumerate() {
        program.image.insert(base + 4 * i as u32, w);
    }
    program
}

fn linux() -> Program {
    let mut asm = Asm::default();
    for (code, a0, a1) in [
        (SyscallCode::SYS_BRK, 0, 1000),
        (SyscallCode::SYS_MMAP, 0, 1000),
        (SyscallCode::SYS_MMAP2, 0x100, 1000),
        (SyscallCode::SYS_CLONE, 0, 1000),
        (SyscallCode::SYS_FCNTL, 0, 3),
        (SyscallCode::SYS_FCNTL, 1, 3),
        (SyscallCode::SYS_FCNTL, 2, 1),
        (SyscallCode::SYS_FCNTL, 0xff, 1),
        (SyscallCode::SYS_CLOCK_GETTIME, 1, 1),
        (SyscallCode::SYS_OPEN, 1, 1),
        (SyscallCode::SYS_CLOSE, 1, 1),
        (SyscallCode::SYS_RT_SIGACTION, 1, 1),
    ] {
        asm.syscall(code as u32, a0, a1);
    }
    asm.commit();
    asm.syscall(SyscallCode::SYS_EXT_GROUP as u32, 0, 0);
    asm.program()
}

fn halt() -> Program {
    let mut asm = Asm::default();
    asm.li(9, 7);
    asm.commit();
    asm.syscall(SyscallCode::HALT as u32, 0, 0);
    asm.program()
}

fn words(seed: u32, n: usize) -> Vec<u32> {
    let mut x = seed as u64 | 1 << 40;
    (0..n)
        .map(|_| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (x >> 32) as u32
        })
        .collect()
}

const SLOT_X: u32 = 0x0010_0000;
const SLOT_Y: u32 = 0x0010_1000;

/// A call of `code` on two slots that hold `x` and `y`.
fn precompile(code: SyscallCode, x: &[u32], y: &[u32], second: Option<u32>) -> Program {
    let mut asm = Asm::default();
    asm.store(SLOT_X, x);
    asm.store(SLOT_Y, y);
    asm.syscall(code as u32, SLOT_X, second.unwrap_or(SLOT_Y));
    asm.li(27, SLOT_X);
    asm.i(0x23, 27, 9, 0);
    asm.program()
}

fn sha_extend() -> Program {
    let mut asm = Asm::default();
    asm.store(SLOT_X, &words(1, 16));
    asm.syscall(SyscallCode::SHA_EXTEND as u32, SLOT_X, 0);
    asm.program()
}

fn sha_compress() -> Program {
    let mut asm = Asm::default();
    asm.store(SLOT_X, &words(2, 64));
    asm.store(SLOT_Y, &words(3, 8));
    asm.syscall(SyscallCode::SHA_COMPRESS as u32, SLOT_X, SLOT_Y);
    asm.program()
}

fn keccak(blocks: u32) -> Program {
    let result = 0x0010_2000;
    let mut asm = Asm::default();
    asm.store(SLOT_X, &words(4, 36 * blocks as usize));
    asm.store(result + 64, &[36 * blocks]);
    asm.syscall(SyscallCode::KECCAK_SPONGE as u32, SLOT_X, result);
    asm.program()
}

fn poseidon2() -> Program {
    let mut asm = Asm::default();
    asm.store(SLOT_X, &words(5, 16).iter().map(|w| w % (P as u32)).collect::<Vec<_>>());
    asm.syscall(SyscallCode::POSEIDON2_PERMUTE as u32, SLOT_X, 0);
    asm.program()
}

fn u256_words() -> Program {
    let (x, y, z) = (SLOT_X, SLOT_X + 0x40, SLOT_X + 0x80);
    let mut asm = Asm::default();
    let mut min = [0u32; 8];
    min[7] = 1 << 31;
    let values: [[u32; 8]; 4] = [
        [0x89ab_cdef, 0x0123_4567, 0xdead_beef, 0, 0xffff_0000, 0x0000_ffff, 7, 0x8000_0001],
        [0x0123_4567, 0x89ab_cdef, 0, 0xdead_beef, 0x0000_ffff, 0xffff_0000, 0x7fff_ffff, 3],
        [u32::MAX; 8],
        min,
    ];
    for (i, a) in values.iter().enumerate() {
        let b = &values[(i + 1) % values.len()];
        for code in [
            SyscallCode::U256_ADD,
            SyscallCode::U256_SUB,
            SyscallCode::U256_AND,
            SyscallCode::U256_OR,
            SyscallCode::U256_XOR,
            SyscallCode::U256_LT,
            SyscallCode::U256_GT,
            SyscallCode::U256_SLT,
            SyscallCode::U256_SGT,
            SyscallCode::U256_EQ,
            SyscallCode::U256_COPY,
            SyscallCode::U256_REVCOPY,
            SyscallCode::U256_SWAP,
        ] {
            asm.store(x, a);
            asm.store(y, b);
            asm.syscall(code as u32, x, y);
        }
        asm.store(x, a);
        asm.store(y, a);
        asm.syscall(SyscallCode::U256_EQ as u32, x, y);
        for code in [SyscallCode::U256_NOT, SyscallCode::U256_ISZERO] {
            asm.store(x, a);
            asm.syscall(code as u32, x, 0);
        }
        for shift in [0u32, 1, 31, 32, 77, 255, 256, 0x7f00_0000] {
            for code in [SyscallCode::U256_SHL, SyscallCode::U256_SHR, SyscallCode::U256_SAR] {
                asm.store(x, a);
                asm.store(y, &[shift, 0, 0, 0, 0, 0, 0, (shift >> 24) & 1]);
                asm.syscall(code as u32, x, y);
            }
        }
        asm.syscall(SyscallCode::U256_SET as u32, z, 5 + i as u32);
    }
    asm.store(x, &[0; 8]);
    asm.syscall(SyscallCode::U256_ISZERO as u32, x, 0);
    asm.program()
}

fn below(modulus_top: u32, n: usize, seed: u32) -> Vec<u32> {
    let mut w = words(seed, n);
    w[n - 1] %= modulus_top;
    w
}

/// The programs: every instruction family, the Linux syscalls and the precompiles.
fn programs() -> Vec<(String, Program)> {
    use SyscallCode as S;
    let mut out: Vec<(String, Program)> = Vec::new();
    let mut put = |name: &str, p: Program| out.push((name.to_string(), p));
    put("alu", alu());
    put("muldiv", muldiv());
    put("misc", misc());
    put("branches", branches());
    put("jumps", jumps());
    put("memory", memory());
    put("image", image());
    put("linux", linux());
    put("halt", halt());
    put("sha_extend", sha_extend());
    put("sha_compress", sha_compress());
    put("keccak1", keccak(1));
    put("keccak3", keccak(3));
    put("poseidon2", poseidon2());
    put("u256_words", u256_words());

    // Each field and curve operation on three sets of operands.
    for (salt, suffix) in [(0u32, ""), (100, "_b"), (200, "_c")] {
        let x8 = below(0x3000_0000, 8, 11 + salt);
        let y8 = below(0x3000_0000, 8, 12 + salt);
        let mut ym = y8.clone();
        ym.extend(below(0x7000_0000, 8, 13 + salt).iter().map(|w| w | 1));
        put(&format!("uint256_mul{suffix}"), precompile(S::UINT256_MUL, &x8, &ym, None));
        let mut zero_modulus = y8.clone();
        zero_modulus.extend([0u32; 8]);
        put(&format!("uint256_mul_zero{suffix}"), precompile(S::UINT256_MUL, &x8, &zero_modulus, None));
        for (name, code) in [
            ("bn254_fp_add", S::BN254_FP_ADD),
            ("bn254_fp_sub", S::BN254_FP_SUB),
            ("bn254_fp_mul", S::BN254_FP_MUL),
        ] {
            put(&format!("{name}{suffix}"), precompile(code, &x8, &y8, None));
        }
        let (x16, y16) = ([x8.clone(), y8.clone()].concat(), [y8.clone(), x8.clone()].concat());
        for (name, code) in [
            ("bn254_fp2_add", S::BN254_FP2_ADD),
            ("bn254_fp2_sub", S::BN254_FP2_SUB),
            ("bn254_fp2_mul", S::BN254_FP2_MUL),
        ] {
            put(&format!("{name}{suffix}"), precompile(code, &x16, &y16, None));
        }
        let x12 = below(0x1000_0000, 12, 14 + salt);
        let y12 = below(0x1000_0000, 12, 15 + salt);
        for (name, code) in [
            ("bls12381_fp_add", S::BLS12381_FP_ADD),
            ("bls12381_fp_sub", S::BLS12381_FP_SUB),
            ("bls12381_fp_mul", S::BLS12381_FP_MUL),
        ] {
            put(&format!("{name}{suffix}"), precompile(code, &x12, &y12, None));
        }
        let (x24, y24) = ([x12.clone(), y12.clone()].concat(), [y12.clone(), x12.clone()].concat());
        for (name, code) in [
            ("bls12381_fp2_add", S::BLS12381_FP2_ADD),
            ("bls12381_fp2_sub", S::BLS12381_FP2_SUB),
            ("bls12381_fp2_mul", S::BLS12381_FP2_MUL),
        ] {
            put(&format!("{name}{suffix}"), precompile(code, &x24, &y24, None));
        }
        // The curve chips constrain the group formulas on field elements; they do not ask for
        // points on the curve.
        for (name, add_code, double_code, top, n) in [
            ("secp256k1", S::SECP256K1_ADD, S::SECP256K1_DOUBLE, 0x7000_0000u32, 8usize),
            ("secp256r1", S::SECP256R1_ADD, S::SECP256R1_DOUBLE, 0x7000_0000, 8),
            ("bn254", S::BN254_ADD, S::BN254_DOUBLE, 0x3000_0000, 8),
            ("bls12381", S::BLS12381_ADD, S::BLS12381_DOUBLE, 0x1000_0000, 12),
        ] {
            let p = [below(top, n, 21 + salt), below(top, n, 22 + salt)].concat();
            let q = [below(top, n, 23 + salt), below(top, n, 24 + salt)].concat();
            put(&format!("{name}_add{suffix}"), precompile(add_code, &p, &q, None));
            put(&format!("{name}_double{suffix}"), precompile(double_code, &p, &q, Some(0)));
        }
        let p = [below(0x7000_0000, 8, 25 + salt), below(0x7000_0000, 8, 26 + salt)].concat();
        let q = [below(0x7000_0000, 8, 27 + salt), below(0x7000_0000, 8, 28 + salt)].concat();
        put(&format!("ed_add{suffix}"), precompile(S::ED_ADD, &p, &q, None));
    }
    // A decompression succeeds only when the coordinate has a square root, so try a few.
    for candidate in 1..6u32 {
        let mut y = vec![0u32; 8];
        y[0] = candidate;
        let mut asm = Asm::default();
        asm.store(SLOT_X + 32, &y);
        asm.syscall(S::ED_DECOMPRESS as u32, SLOT_X, 0);
        put(&format!("ed_decompress{candidate}"), asm.program());
        for (name, code, n) in [
            ("secp256k1_decompress", S::SECP256K1_DECOMPRESS, 8u32),
            ("secp256r1_decompress", S::SECP256R1_DECOMPRESS, 8),
            ("bls12381_decompress", S::BLS12381_DECOMPRESS, 12),
        ] {
            // The syscall reads the big-endian `x` from the second half of the slice.
            let mut asm = Asm::default();
            let mut x = vec![0u32; n as usize];
            x[n as usize - 1] = candidate << 24;
            asm.store(SLOT_X + 4 * n, &x);
            asm.syscall(code as u32, SLOT_X, candidate & 1);
            put(&format!("{name}{candidate}"), asm.program());
        }
    }
    {
        let (lo, hi) = (0x0010_2000u32, 0x0010_3000u32);
        let mut asm = Asm::default();
        asm.store(SLOT_X, &words(31, 8));
        asm.store(SLOT_Y, &words(32, 64));
        asm.li(6, lo);
        asm.li(7, hi);
        asm.syscall(S::U256XU2048_MUL as u32, SLOT_X, SLOT_Y);
        put("u256xu2048_mul", asm.program());
    }
    out
}

// ---------------------------------------------------------------------------------------------
// `--rows`.
// ---------------------------------------------------------------------------------------------

#[derive(Clone)]
struct Row {
    main: Vec<u32>,
    prep: Vec<u32>,
    public: Rc<Vec<u32>>,
    /// `<program> <shard> <row>`.
    source: String,
}

struct SplitMix(u64);

impl SplitMix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn perturbed(old: u32, rng: &mut SplitMix) -> u32 {
    let old = old as u64;
    loop {
        let new = match rng.below(10) {
            0 => add(old, 1),
            1 => sub(old, 1),
            2 => 0,
            3 => 1,
            4 => rng.below(256),
            5 => rng.below(65536),
            6 => add(old, 256),
            7 => sub(0, old),
            8 => add(old, 1 << rng.below(31)),
            _ => rng.below(P),
        };
        if new != old {
            return new as u32;
        }
    }
}

fn numbers(values: &[u32]) -> String {
    let mut out = String::with_capacity(values.len() * 6);
    for (i, v) in values.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        let _ = write!(out, "{v}");
    }
    out
}

fn rust_line(tag: &str, e: &Evaluation) -> String {
    let mut out = String::from(tag);
    out.push_str(" |");
    for (i, v) in e.asserts.iter().enumerate() {
        if *v != 0 {
            let _ = write!(out, " {i}:{v}");
        }
    }
    out.push_str(" |");
    for m in &e.messages {
        let _ = write!(out, "{} {};", m.multiplicity, numbers(&m.values));
    }
    out
}

fn shape(e: &Evaluation) -> String {
    let messages = e
        .messages
        .iter()
        .map(|m| {
            format!(
                "{}:{}:{}:{}",
                if m.is_send { "send" } else { "receive" },
                m.kind,
                if m.global { "global" } else { "local" },
                m.values.len()
            )
        })
        .collect::<Vec<_>>()
        .join(" ");
    format!("{} {} | {messages}", e.asserts.len(), e.position_flags)
}

fn in_env(m: &ModuleInfo, row: &Row) -> bool {
    m.trace.env.iter().all(|(col, v)| row.main[*col] as u64 == *v)
}

/// Runs the programs and writes the rows of every selected chip.
pub(crate) fn run(
    args: &Args,
    selected: &[&MipsChip],
    dir: &Path,
    extracted: Option<BTreeMap<String, ChipInfo>>,
) {
    fs::create_dir_all(dir).expect("rows directory");
    let mut summary = String::new();

    let requested: BTreeSet<_> = args.row_chips.iter().cloned().collect();
    if !requested.is_empty() {
        let known: BTreeSet<_> = selected.iter().map(|c| lean::lean_ident(&c.name())).collect();
        assert!(requested.is_subset(&known), "unknown row chip");
        fs::write(dir.join("selected"), args.row_chips.join("\n")).expect("chip selection");
    }

    // The combined exporter passes the exact metadata used to write columns.
    // Standalone --rows remains available as the independent two-pass control.
    if let Some(infos) = &extracted {
        eprintln!("Using {} extracted column maps for rows", infos.len());
    }
    let infos = extracted.unwrap_or_else(|| {
        selected.iter().map(|chip| {
            let (program, _) = crate::extract_chip(chip, args);
            (chip.name(), chip_info(chip, &program))
        }).collect()
    });

    // The Byte and Range tables: every tuple their rows receive.
    let table_program = halt();
    let all = MipsAir::<Felt>::chips();
    let mut table = BufWriter::new(fs::File::create(dir.join("byte_table")).unwrap());
    for chip in all.iter().filter(|c| ["Byte", "Range"].contains(&c.name().as_str())) {
        let prep = chip.generate_preprocessed_trace(&table_program).expect("preprocessed table");
        let public = Rc::new(vec![0u32; PROOF_MAX_NUM_PVS]);
        for i in 0..prep.height() {
            let row = Row {
                main: vec![0; chip.air.width()],
                prep: prep.row_slice(i).unwrap().iter().map(|v| v.as_canonical_u32()).collect(),
                public: public.clone(),
                source: String::new(),
            };
            for m in evaluate(chip, &row).messages {
                if !m.is_send && m.kind == "Byte" {
                    writeln!(table, "{}", numbers(&m.values)).unwrap();
                }
            }
        }
    }
    table.flush().unwrap();

    // The Byte and Range modules are opaque to Picus. Capture the active
    // committed lookup columns before either the opacity filter or row dedup.
    let mut lookup = std::env::var_os("ZF_TRACE_LOOKUP").map(|_| {
        BufWriter::new(fs::File::create(dir.join("lookup_bus")).expect("lookup trace"))
    });

    // Real rows.
    let prover = CpuProver::new(MipsAir::machine(KoalaBearPoseidon2::new()));
    let mut rows: BTreeMap<String, Vec<Row>> = BTreeMap::new();
    let mut seen: HashSet<(String, Vec<u32>, Vec<u32>, Vec<u32>)> = HashSet::new();
    let mut totals: BTreeMap<String, usize> = BTreeMap::new();
    for (name, program) in programs() {
        let records = catch_unwind(AssertUnwindSafe(|| {
            shard_records::<KoalaBearPoseidon2, _>(
                &prover,
                &program,
                &ZKMStdin::new(),
                ZKMCoreOpts::default(),
            )
        }));
        let records = match records {
            Ok(Ok(records)) => records,
            Ok(Err(e)) => {
                let _ = writeln!(summary, "program {name} failed {e:?}");
                continue;
            }
            Err(_) => {
                let _ = writeln!(summary, "program {name} panicked");
                continue;
            }
        };
        let _ = writeln!(summary, "program {name} shards {}", records.len());
        for (shard, record) in records.iter().enumerate() {
            let mut public: Vec<u32> = record
                .public_values::<Felt>()
                .iter()
                .map(|v: &Felt| v.as_canonical_u32())
                .collect();
            public.resize(PROOF_MAX_NUM_PVS, 0);
            let public = Rc::new(public);
            for chip in prover.machine().shard_chips(record) {
                let chip_name = chip.name();
                let trace = chip
                    .generate_trace(record, &mut zkm_core_executor::ExecutionRecord::default())
                    .expect("trace");
                *totals.entry(chip_name.clone()).or_default() += trace.height();
                let _ = writeln!(summary, "trace {name} {shard} {chip_name} {}", trace.height());
                // Keep all main trace heights. Only materialize preprocessed columns
                // for a Picus witness or a recorded bus (including opaque tables).
                let needs_rows = infos.get(&chip_name)
                    .is_some_and(|info| info.modules.iter().any(|m| !m.opaque));
                let bus = lookup.as_mut().filter(|_| matches!(
                    name.as_str(), "alu" | "muldiv" | "memory" | "branches" | "jumps" |
                        "sha_extend" | "sha_compress"
                ));
                if !needs_rows && bus.is_none() {
                    continue;
                }
                let prep = chip.generate_preprocessed_trace(&program);
                if let Some(out) = bus {
                    let mut count = 0usize;
                    for (send, columns) in [(1, chip.sends()), (0, chip.receives())] {
                        for (slot, l) in columns.iter().enumerate() {
                            if format!("{:?}", l.kind) != "Byte" {
                                continue;
                            }
                            let global = u8::from(l.scope == LookupScope::Global);
                            assert_eq!(l.values.len(), 5);
                            for i in 0..trace.height() {
                                let main = trace.row_slice(i).unwrap();
                                let pre = prep.as_ref().and_then(|p| p.row_slice(i));
                                let pre: &[Felt] = pre.as_deref().unwrap_or(&[]);
                                let mult = l.multiplicity.apply::<Felt, Felt>(pre, &main).as_canonical_u32();
                                if mult == 0 {
                                    continue;
                                }
                                write!(out, "item {name} {shard} {chip_name} {i} {slot} {send} {global} {mult}").unwrap();
                                for v in l.values.iter() {
                                    write!(out, " {}", v.apply::<Felt, Felt>(pre, &main).as_canonical_u32()).unwrap();
                                }
                                writeln!(out).unwrap();
                                count += 1;
                            }
                        }
                    }
                    writeln!(out, "chip {name} {shard} {chip_name} {} {count}", trace.height()).unwrap();
                }
                // A chip that is extracted as an opaque relation has no row to check.
                if !needs_rows {
                    continue;
                }
                for i in 0..trace.height() {
                    let main: Vec<u32> =
                        trace.row_slice(i).unwrap().iter().map(|v| v.as_canonical_u32()).collect();
                    let prep: Vec<u32> = match &prep {
                        Some(p) if i < p.height() => {
                            p.row_slice(i).unwrap().iter().map(|v| v.as_canonical_u32()).collect()
                        }
                        Some(p) => vec![0; p.width()],
                        None => Vec::new(),
                    };
                    let key = (chip_name.clone(), main.clone(), prep.clone(), (*public).clone());
                    if seen.insert(key) {
                        rows.entry(chip_name.clone()).or_default().push(Row {
                            main,
                            prep,
                            public: public.clone(),
                            source: format!("{name} {shard} {i}"),
                        });
                    }
                }
            }
        }
    }
    if let Some(mut out) = lookup {
        out.flush().unwrap();
    }
    drop(seen);

    // The all-zero row, which no trace need contain: the two sides must agree on it.
    for chip in selected {
        let prep_width = chip.preprocessed_width();
        rows.entry(chip.name()).or_default().push(Row {
            main: vec![0; chip.air.width()],
            prep: vec![0; prep_width],
            public: Rc::new(vec![0; PROOF_MAX_NUM_PVS]),
            source: "zero 0 0".to_string(),
        });
    }

    for chip in selected {
        let name = chip.name();
        let info = &infos[&name];
        let chip_rows = &rows[&name];
        let _ = writeln!(
            summary,
            "chip {name} traced {} distinct {}",
            totals.get(&name).copied().unwrap_or(0),
            chip_rows.len() - 1
        );
        let evaluations: Vec<Evaluation> = chip_rows.iter().map(|r| evaluate(chip, r)).collect();
        let mut differing = 0;
        for (row, e) in chip_rows.iter().zip(&evaluations) {
            let mut ours: Vec<_> = e
                .messages
                .iter()
                .map(|m| (m.is_send, m.kind.clone(), m.global, m.multiplicity, m.values.clone()))
                .collect();
            ours.sort();
            if ours != committed(chip, row) {
                differing += 1;
            }
        }
        let _ = writeln!(summary, "committed {name} rows {} differing {differing}", chip_rows.len());
        // Cross-chip message checks above run on every real and zero row. Only
        // the witness files and per-module mutation streams are chip-local.
        if !requested.is_empty() && !requested.contains(&lean::lean_ident(&name)) {
            continue;
        }
        for m in info.modules.iter().filter(|m| !m.opaque) {
            let stem = format!("{}.{}", lean::lean_ident(&name), lean::lean_ident(&m.name));
            let mut witness = BufWriter::new(fs::File::create(dir.join(format!("{stem}.rows"))).unwrap());
            let mut rust = BufWriter::new(fs::File::create(dir.join(format!("{stem}.rust"))).unwrap());
            let mut main = matches!(
                lean::lean_ident(&name).as_str(),
                "ShaExtend" | "ShaCompress" | "Jump" | "Branch" | "MemoryLocal" | "MemoryBump"
            )
                .then(|| BufWriter::new(fs::File::create(dir.join(format!("{stem}.main"))).unwrap()));
            let covered: Vec<usize> = (0..chip_rows.len()).filter(|i| in_env(m, &chip_rows[*i])).collect();
            let kept: Vec<usize> = if covered.len() > args.rows_cap {
                // Keep the zero row and an even sample of the rest.
                let step = covered.len() as f64 / args.rows_cap as f64;
                let mut kept: BTreeSet<usize> =
                    (0..args.rows_cap).map(|k| covered[(k as f64 * step) as usize]).collect();
                kept.insert(*covered.last().unwrap());
                kept.into_iter().collect()
            } else {
                covered.clone()
            };
            let header = evaluations.first().map(shape).unwrap_or_default();
            writeln!(rust, "{header}").unwrap();
            for i in &kept {
                let row = &chip_rows[*i];
                let tag = match row.source.starts_with("zero") {
                    true => row.source.clone(),
                    false => format!("real {}", row.source),
                };
                if let Some(out) = &mut main {
                    writeln!(out, "{tag} | {}", numbers(&row.main)).unwrap();
                }
                writeln!(witness, "{}", numbers(&complete(info, m, row))).unwrap();
                writeln!(rust, "{}", rust_line(&tag, &evaluations[*i])).unwrap();
            }
            let fixed: BTreeSet<usize> = m.trace.env.iter().map(|(col, _)| *col).collect();
            let free: Vec<usize> = (0..info.layout.main_width).filter(|c| !fixed.contains(c)).collect();
            let mut rng = SplitMix(args.seed ^ stem.bytes().fold(0u64, |h, b| h.wrapping_mul(131) ^ b as u64));
            let mut written = 0;
            // Perturb real rows; the zero row only when it is all the module covers.
            let bases: Vec<usize> = match kept.len() {
                0 => Vec::new(),
                1 => kept.clone(),
                n => kept[..n - usize::from(chip_rows[kept[n - 1]].source.starts_with("zero"))].to_vec(),
            };
            while !bases.is_empty() && !free.is_empty() && written < args.mutations {
                let base = bases[rng.below(bases.len() as u64) as usize];
                let mut row = chip_rows[base].clone();
                let prep_cell = !row.prep.is_empty() && rng.below(10) == 0;
                let (place, col, old, new) = if prep_cell {
                    let col = rng.below(row.prep.len() as u64) as usize;
                    let (old, new) = (row.prep[col], perturbed(row.prep[col], &mut rng));
                    row.prep[col] = new;
                    ("preprocessed", col, old, new)
                } else {
                    let col = free[rng.below(free.len() as u64) as usize];
                    let (old, new) = (row.main[col], perturbed(row.main[col], &mut rng));
                    row.main[col] = new;
                    ("main", col, old, new)
                };
                let tag = format!("mutated {} {place} {col} {old} {new}", row.source);
                if let Some(out) = &mut main {
                    writeln!(out, "{tag} | {}", numbers(&row.main)).unwrap();
                }
                writeln!(witness, "{}", numbers(&complete(info, m, &row))).unwrap();
                writeln!(rust, "{}", rust_line(&tag, &evaluate(chip, &row))).unwrap();
                written += 1;
            }
            if let Some(out) = &mut main {
                out.flush().unwrap();
            }
            let _ = writeln!(
                summary,
                "module {stem} covered {} kept {} mutated {written}",
                covered.len(),
                kept.len()
            );
            witness.flush().unwrap();
            rust.flush().unwrap();
        }
    }
    fs::write(dir.join("summary"), summary).expect("write summary");
}
