//! Replay the reference records written by trace_rows.rs and Eval.lean.
//!
//! The expected row is built from the native reference, extracted lookup table
//! and port bounds. Loading never calls the evaluator under test.
use crate::air::{Chip, Kind, Message, MODULUS};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::Path;

type Res<T> = Result<T, String>;
type Table = HashSet<[u32; 5]>;

macro_rules! ensure {
    ($ok:expr, $($arg:tt)*) => {
        if !$ok { return Err(format!($($arg)*)); }
    }
}

#[derive(Debug, Clone)]
pub struct Row {
    pub stem: String,
    pub tag: String,
    pub main: Vec<u32>,
    pub fixed: Vec<(usize, u32)>,
    pub expected: Vec<u32>,
    chip: Chip,
    ports: usize,
    pub(crate) port_values: [Vec<u32>; 2],
    projected: bool,
}

#[derive(Debug)]
pub struct Batch {
    pub chip: Chip,
    pub rows: Vec<Row>,
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Stats {
    pub rows: usize,
    pub real: usize,
    pub unique_real: usize,
    pub zero: usize,
    pub mutated: usize,
    pub accepted: usize,
    pub rejected: usize,
    pub constraints: usize,
    pub messages: usize,
    pub bytes: usize,
    pub ports: usize,
    /// Rows for which the Lean module only checks the projected constraints.
    pub projected: usize,
    /// Accepted by the selector module alone, rejected by the full native checks.
    pub projection_only: usize,
}

fn label(chip: Chip, pos: usize) -> String {
    let shape = chip.layout();
    if pos < shape.constraints {
        return format!("assert_zero[{pos}]");
    }
    if pos == shape.output_width - 1 {
        return "verdict".into();
    }
    if pos >= shape.byte_offset() {
        return format!("Byte check[{}]", pos - shape.byte_offset());
    }
    for (i, m) in chip.messages().iter().enumerate() {
        if (m.offset..=m.offset + m.arity).contains(&pos) {
            let slot = if pos == m.offset {
                "multiplicity".into()
            } else {
                format!("value[{}]", pos - m.offset - 1)
            };
            return format!("message[{i}] {:?} {slot}", m.kind);
        }
    }
    format!("output[{pos}]")
}

impl Row {
    pub fn check(&self, output: &[u32]) -> Res<()> {
        ensure!(
            output.len() == self.expected.len(),
            "{} [{}] output width {} != {}",
            self.stem,
            self.tag,
            output.len(),
            self.expected.len()
        );
        if let Some(i) = output.iter().zip(&self.expected).position(|(a, b)| a != b) {
            return Err(format!(
                "{} [{}] {} expected {}, got {}",
                self.stem,
                self.tag,
                label(self.chip, i),
                self.expected[i],
                output[i]
            ));
        }
        Ok(())
    }
}

impl Batch {
    pub fn inputs(&self) -> Vec<u32> {
        self.rows
            .iter()
            .flat_map(|r| r.main.iter().copied())
            .collect()
    }

    pub fn check(&self, outputs: &[u32]) -> Res<Stats> {
        let shape = self.chip.layout();
        let n = self.rows.len();
        ensure!(
            n > 0 && outputs.len() == n * shape.output_width,
            "{}: wrong batch size {}",
            self.chip.name(),
            outputs.len()
        );
        let mut stats = Stats::default();
        let mut real = HashSet::new();
        for (index, (row, out)) in self
            .rows
            .iter()
            .zip(outputs.chunks_exact(shape.output_width))
            .enumerate()
        {
            row.check(out).map_err(|e| format!("row {index}: {e}"))?;
            if row.tag.starts_with("real ") {
                stats.real += 1;
                real.insert(&row.tag);
            } else if row.tag.starts_with("mutated ") {
                stats.mutated += 1;
            } else {
                stats.zero += 1;
            }
            stats.ports += row.ports;
            stats.projected += usize::from(row.projected);
            if row.projected
                && out[shape.output_width - 1] == 0
                && out[..shape.constraints].iter().all(|&v| v == 0)
            {
                stats.projection_only += 1;
            }
            stats.accepted += usize::from(out[shape.output_width - 1] == 1);
        }
        stats.unique_real = real.len();
        stats.rows = n;
        stats.rejected = n - stats.accepted;
        stats.constraints = n * shape.constraints;
        stats.messages = n * self.chip.messages().len();
        stats.bytes = n * shape.byte_checks;
        Ok(stats)
    }
}

// Only the JSON subset emitted by columns_json: objects with unique keys,
// arrays, plain strings, unsigned integers, booleans and null.
#[derive(Debug)]
enum Value<'a> {
    Object(BTreeMap<&'a str, Value<'a>>),
    List(Vec<Value<'a>>),
    Str(&'a str),
    Number(usize),
    Bool(bool),
    Null,
}

fn decimal(t: &str) -> Res<usize> {
    ensure!(
        !t.is_empty()
            && t.bytes().all(|c| c.is_ascii_digit())
            && (t.len() == 1 || !t.starts_with('0')),
        "bad unsigned integer {t:?}"
    );
    t.parse().map_err(|_| format!("integer overflow: {t}"))
}

fn string<'a>(s: &mut &'a str) -> Res<&'a str> {
    let (item, rest) = s
        .trim_start()
        .strip_prefix('"')
        .and_then(|r| r.split_once('"'))
        .ok_or("expected string")?;
    ensure!(
        !item.contains('\\') && !item.chars().any(char::is_control),
        "unsupported column string"
    );
    *s = rest;
    Ok(item)
}

fn take(s: &mut &str, token: &str) -> bool {
    if let Some(rest) = s.trim_start().strip_prefix(token) {
        *s = rest;
        true
    } else {
        false
    }
}

fn parse<'a>(s: &mut &'a str, depth: u8) -> Res<Value<'a>> {
    ensure!(depth < 20, "column metadata nested too deeply");
    if take(s, "{") {
        let mut map = BTreeMap::new();
        if !take(s, "}") {
            loop {
                let key = string(s)?;
                ensure!(take(s, ":"), "missing colon after {key}");
                ensure!(
                    map.insert(key, parse(s, depth + 1)?).is_none(),
                    "duplicate key {key}"
                );
                if take(s, "}") {
                    break;
                }
                ensure!(take(s, ","), "expected object separator");
            }
        }
        Ok(Value::Object(map))
    } else if take(s, "[") {
        let mut list = Vec::new();
        if !take(s, "]") {
            loop {
                list.push(parse(s, depth + 1)?);
                if take(s, "]") {
                    break;
                }
                ensure!(take(s, ","), "expected array separator");
            }
        }
        Ok(Value::List(list))
    } else if take(s, "null") {
        Ok(Value::Null)
    } else if take(s, "false") {
        Ok(Value::Bool(false))
    } else if take(s, "true") {
        Ok(Value::Bool(true))
    } else if s.trim_start().starts_with('"') {
        string(s).map(Value::Str)
    } else {
        let t = s.trim_start();
        let n = t.bytes().take_while(u8::is_ascii_digit).count();
        *s = &t[n..];
        decimal(&t[..n]).map(Value::Number)
    }
}

impl Value<'_> {
    fn get(&self, key: &str) -> Res<&Self> {
        if let Self::Object(obj) = self {
            if let Some(item) = obj.get(key) {
                return Ok(item);
            }
        }
        Err(format!("missing field {key}"))
    }
    fn list(&self) -> Res<&[Self]> {
        match self {
            Self::List(v) => Ok(v),
            _ => Err("expected array".into()),
        }
    }
    fn pair(&self) -> Res<(usize, usize)> {
        let [a, b] = self.list()? else {
            return Err("expected pair".into());
        };
        Ok((a.num()?, b.num()?))
    }
    fn num(&self) -> Res<usize> {
        match self {
            Self::Number(n) => Ok(*n),
            _ => Err("expected number".into()),
        }
    }
    fn opt(&self) -> Res<Option<usize>> {
        if matches!(self, Self::Null) {
            Ok(None)
        } else {
            self.num().map(Some)
        }
    }
    fn text(&self) -> Res<&str> {
        match self {
            Self::Str(t) => Ok(t),
            _ => Err("expected text".into()),
        }
    }
    fn flag(&self) -> Res<bool> {
        match self {
            Self::Bool(b) => Ok(*b),
            _ => Err("expected boolean".into()),
        }
    }
}

fn field(t: &str) -> Res<u32> {
    let v = decimal(t)?;
    ensure!(v < MODULUS as usize, "noncanonical field element {v}");
    Ok(v as u32)
}

fn numbers(t: &str, n: usize) -> Res<Vec<u32>> {
    let v = t.split_whitespace().map(field).collect::<Res<Vec<_>>>()?;
    ensure!(v.len() == n, "expected {n} values, found {}", v.len());
    Ok(v)
}

fn sparse(t: &str, n: usize) -> Res<Vec<u32>> {
    let mut v = vec![0; n];
    let mut next = 0;
    for pair in t.split_whitespace() {
        let (i, val) = pair.split_once(':').ok_or("bad sparse entry")?;
        let (i, val) = (decimal(i)?, field(val)?);
        ensure!(
            next <= i && i < n && val != 0,
            "invalid sparse entry {pair}"
        );
        v[i] = val;
        next = i + 1;
    }
    Ok(v)
}

fn sections<const N: usize>(line: &str) -> Res<[&str; N]> {
    line.split('|')
        .map(str::trim)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| format!("expected {N} columns separated by |"))
}

fn check_native_header(chip: Chip, line: &str) -> Res<()> {
    let [counts, shape] = sections(line)?;
    let layout = chip.layout();
    ensure!(
        counts == format!("{} 0", layout.constraints),
        "unexpected native counts or row-position flags: {counts}"
    );
    let fields: Vec<_> = shape.split_whitespace().collect();
    ensure!(fields.len() == chip.messages().len(), "native lookup count");
    let mut offset = layout.constraints;
    for (i, (msg, text)) in chip.messages().iter().zip(fields).enumerate() {
        let direction = if msg.send { "send" } else { "receive" };
        let expected = format!("{direction}:{:?}:local:{}", msg.kind, msg.arity);
        ensure!(
            text == expected && msg.offset == offset && msg.send == (i < layout.sends),
            "native lookup {i}: {text}, expected {expected} at {offset}"
        );
        offset += 1 + msg.arity;
    }
    ensure!(
        offset == layout.byte_offset(),
        "inconsistent native result layout"
    );
    Ok(())
}

fn indexed(text: &str, prefix: &str) -> Res<usize> {
    decimal(
        text.strip_prefix(prefix)
            .and_then(|t| t.strip_prefix('['))
            .and_then(|t| t.strip_suffix(']'))
            .ok_or_else(|| format!("unexpected port {text}"))?,
    )
}

fn port_field(m: &Message, origin: &str, access: usize) -> Res<usize> {
    let field = match m.kind {
        Kind::Memory => {
            let base = if m.send { "mem_read" } else { "mem_write" };
            let rest = origin
                .strip_prefix(&format!("{base}[{access}]."))
                .ok_or_else(|| format!("wrong access {origin}"))?;
            if rest == "addr" {
                2
            } else {
                let limb = indexed(rest, "val")?;
                ensure!(limb < 4, "invalid memory limb {origin}");
                3 + limb
            }
        }
        Kind::State => indexed(origin, if m.send { "state_send" } else { "state_recv" })?,
        Kind::Program => {
            ensure!(m.send, "unexpected program receive");
            const LABELS: [&str; 14] = [
                "program.pc",
                "program.opcode",
                "program.op_a",
                "program.op_b[0]",
                "program.op_b[1]",
                "program.op_b[2]",
                "program.op_b[3]",
                "program.op_c[0]",
                "program.op_c[1]",
                "program.op_c[2]",
                "program.op_c[3]",
                "program.op_a_0",
                "program.imm_b",
                "program.imm_c",
            ];
            match LABELS.iter().position(|&s| s == origin) {
                Some(col) => col,
                None => indexed(origin, "program")?,
            }
        }
        Kind::PrecompileChain => indexed(
            origin,
            if m.send {
                "precompilechain_send"
            } else {
                "precompilechain_recv"
            },
        )?,
        Kind::Byte => return Err("unexpected Byte port".into()),
    };
    ensure!(field < m.arity, "field {origin} exceeds arity");
    Ok(field)
}

fn gated(value: u32, multiplicity: u32) -> u32 {
    ((value as u64 * multiplicity as u64) % MODULUS as u64) as u32
}

struct Port {
    field: usize,
    side: usize,
    slot: Option<usize>,
    constant: Option<usize>,
}

struct Lookup {
    index: usize,
    multiplicity: Option<usize>,
    checks: Vec<usize>,
    ports: Vec<Port>,
}

struct Module {
    fixed: Vec<(usize, u32)>,
    vars: Vec<usize>,
    air: Vec<Option<usize>>,
    bindings: std::ops::Range<usize>,
    kinds: Vec<u8>,
    projected: bool,
    widths: [usize; 2],
    direct: Vec<(usize, usize, usize)>,
    lookups: Vec<Lookup>,
}

impl Module {
    fn read(chip: Chip, info: &Value, module: &Value, header: &str) -> Res<Self> {
        let layout = chip.layout();
        let vars = module
            .get("vars")?
            .list()?
            .iter()
            .map(Value::num)
            .collect::<Res<Vec<_>>>()?;
        let parts: Vec<_> = header.split_whitespace().collect();
        ensure!(
            parts.len() == 2
                && decimal(parts[0])? == vars.len()
                && vars.windows(2).all(|w| w[0] < w[1]),
            "witness width or order"
        );
        let kinds = parts[1].as_bytes().to_vec();
        let constraints = module.get("constraints")?.num()?;
        let calls = module.get("calls")?.num()?;
        ensure!(
            constraints.checked_add(calls) == Some(kinds.len())
                && kinds.iter().all(|c| matches!(c, b'e' | b'p')),
            "Lean header"
        );
        let mut fixed = Vec::new();
        for pair in module.get("env")?.list()? {
            let (col, val) = pair.pair()?;
            ensure!(
                col < layout.width
                    && val < MODULUS as usize
                    && !fixed.iter().any(|(c, _)| *c == col),
                "invalid fixed column"
            );
            fixed.push((col, val as u32));
        }
        let air = module
            .get("air")?
            .list()?
            .iter()
            .map(Value::opt)
            .collect::<Res<Vec<_>>>()?;
        let (start, end) = module.get("bindings")?.pair()?;
        ensure!(
            air.len() == layout.constraints
                && start <= end
                && end <= constraints
                && air.iter().flatten().copied().eq(0..start),
            "invalid AIR slots or bindings"
        );
        let projected = module.get("lookups_ignored")?.flag()?;
        let origins = [
            module.get("input_origins")?.list()?,
            module.get("output_origins")?.list()?,
        ];
        let widths = [module.get("inputs")?.num()?, module.get("outputs")?.num()?];
        // Picus clears the original outputs after recording the origins and
        // emits the three selectors instead (fv/picus/src/main.rs:145-152).
        // Order follows the respective Rust column structs.
        let top =
            matches!(chip, Chip::ShaCompress | Chip::Jump) && module.get("lean")?.text()? == "top";
        ensure!(projected == top, "unexpected lookup projection");
        let mut direct = Vec::new();
        if top {
            ensure!(
                widths == [0, 3] && origins.iter().all(|o| o.is_empty()),
                "unexpected selector outputs"
            );
            let (offset, labels) = match chip {
                Chip::ShaCompress => (245, ["is_initialize", "is_compression", "is_finalize"]),
                Chip::Jump => (46, ["is_jump", "is_jumpi", "is_jumpdirect"]),
                _ => return Err("unknown selector module".into()),
            };
            for (slot, name) in labels.iter().enumerate() {
                let col = offset + slot;
                ensure!(
                    info.get("names")?.get(&col.to_string())?.text()? == format!("{name}_{col}")
                        && vars.contains(&col),
                    "missing selector {name}"
                );
                direct.push((1, slot, col));
            }
        } else {
            ensure!(
                widths == [origins[0].len(), origins[1].len()],
                "port counts or origins"
            );
        }
        let mut seen = HashSet::new();
        let mut named = HashSet::new();
        let mut accesses = [0; 2];
        let mut lookups = Vec::new();
        for lookup in module.get("lookups")?.list()? {
            let send = lookup.get("send")?.flag()?;
            let i = lookup.get("index")?.num()?;
            ensure!(
                i < if send { layout.sends } else { layout.receives },
                "lookup index"
            );
            let index = if send { i } else { layout.sends + i };
            let msg = &chip.messages()[index];
            ensure!(
                seen.insert(index)
                    && !lookup.get("global")?.flag()?
                    && lookup.get("kind")?.text()? == format!("{:?}", msg.kind),
                "bus, scope or duplicate lookup {index}"
            );
            let (lo, hi) = lookup.get("constraints")?.pair()?;
            let (a, b) = lookup.get("calls")?.pair()?;
            ensure!(
                lo <= hi && hi <= constraints && a <= b && b <= calls,
                "lookup conjunct range"
            );
            let checks = (lo..hi)
                .chain((constraints + a)..(constraints + b))
                .collect();
            let mut ports = Vec::new();
            for port in lookup.get("ports")?.list()? {
                let origin = port.get("origin")?.text()?;
                let field = port_field(msg, origin, accesses[send as usize])?;
                let side = usize::from(!port.get("input")?.flag()?);
                let slot = port.get("slot")?.opt()?;
                let constant = port.get("constant")?.opt()?;
                ensure!(
                    slot.is_some() != constant.is_some(),
                    "constant or slot required for {origin}"
                );
                if let Some(k) = slot {
                    ensure!(k < widths[side], "port slot {k}");
                    if named.insert((side, k)) {
                        ensure!(
                            origins[side][k].text()? == origin,
                            "wrong port origin {origin}"
                        );
                    }
                }
                ports.push(Port {
                    field,
                    side,
                    slot,
                    constant,
                });
            }
            if msg.kind == Kind::Memory && !ports.is_empty() {
                accesses[send as usize] += 1;
            }
            lookups.push(Lookup {
                index,
                multiplicity: lookup.get("multiplicity")?.opt()?,
                checks,
                ports,
            });
        }
        ensure!(
            seen.len() == chip.messages().len(),
            "incomplete lookup mapping"
        );
        for (side, items) in origins.iter().enumerate() {
            for (slot, item) in items.iter().enumerate() {
                if named.contains(&(side, slot)) {
                    continue;
                }
                let origin = item.text()?;
                let label = origin
                    .strip_prefix("column.")
                    .ok_or_else(|| format!("unmapped port {origin}"))?;
                let names = info.get("names")?;
                let mut found = None;
                for col in 0..layout.width {
                    if let Ok(text) = names.get(&col.to_string()) {
                        let name = text.text()?;
                        if name == label || name == format!("{label}_{col}") {
                            found = Some(col);
                            break;
                        }
                    }
                }
                direct.push((
                    side,
                    slot,
                    found.ok_or_else(|| format!("unknown column {origin}"))?,
                ));
            }
        }
        Ok(Module {
            fixed,
            vars,
            air,
            bindings: start..end,
            kinds,
            projected,
            widths,
            direct,
            lookups,
        })
    }
}

// Decode the original eval independently of the generated AIR. Every raw
// lookup value is retained, even for zero multiplicity and non-port fields.
fn reference(chip: Chip, asserts: &str, messages: &str, table: &Table) -> Res<Vec<u32>> {
    let layout = chip.layout();
    let mut out = sparse(asserts, layout.constraints)?;
    let mut ok = out.iter().all(|v| *v == 0);
    let mut bytes = Vec::new();
    let mut raw = messages
        .strip_suffix(';')
        .ok_or("unterminated lookup")?
        .split(';');
    for m in chip.messages() {
        let v = numbers(raw.next().ok_or("missing lookup")?, m.arity + 1)?;
        let (mult, fields) = (v[0], &v[1..]);
        match m.kind {
            Kind::Byte if m.send => {
                let tuple: &[u32; 5] = fields.try_into().map_err(|_| "Byte arity")?;
                let member = mult == 0 || table.contains(tuple);
                bytes.push(u32::from(member));
                ok &= member;
            }
            Kind::Memory if m.send => {
                ensure!(fields.len() == 7, "memory arity");
                ok &= fields[3..].iter().all(|&val| gated(val, mult) <= 255);
            }
            _ => {}
        }
        out.extend(v);
    }
    ensure!(
        raw.next().is_none() && bytes.len() == layout.byte_checks,
        "lookup count mismatch"
    );
    out.extend(bytes);
    out.push(u32::from(ok));
    Ok(out)
}

impl Module {
    fn row(&self, chip: Chip, stem: &str, lines: [&str; 4], table: &Table) -> Res<Row> {
        let [raw, witness, native, lean] = lines;
        let [tag, asserts, messages] = sections(native)?;
        let [source, columns] = sections(raw)?;
        ensure!(source == tag, "main and reference tags differ");
        let main = numbers(columns, chip.layout().width)?;
        let vars = numbers(witness, self.vars.len())?;
        for (&id, val) in self.vars.iter().zip(vars) {
            if id < main.len() {
                ensure!(main[id] == val, "witness disagrees with main column {id}");
            }
        }
        for &(col, val) in &self.fixed {
            ensure!(main[col] == val, "selector column {col} is not {val}");
        }
        let expected = reference(chip, asserts, messages, table)?;
        let [verdict, values, inputs, outputs] = sections(lean)?;
        let vals = sparse(values, self.kinds.len())?;
        let ports = [
            numbers(inputs, self.widths[0])?,
            numbers(outputs, self.widths[1])?,
        ];
        let constraints_ok = expected[..self.air.len()].iter().all(|&v| v == 0);
        let accepted = expected.last() == Some(&1);
        ensure!(
            matches!(verdict, "0" | "1") && (verdict == "1") == vals.iter().all(|&v| v == 0),
            "Lean decision disagrees with conjuncts"
        );
        for (i, slot) in self.air.iter().enumerate() {
            ensure!(
                expected[i] == slot.map_or(0, |k| vals[k]),
                "assert_zero[{i}] and Lean disagree"
            );
        }
        ensure!(
            vals[self.bindings.clone()].iter().all(|&v| v == 0),
            "Lean binding not solved"
        );
        let mut count = 0;
        let mut projected_accepts = constraints_ok;
        if !self.projected {
            for lookup in &self.lookups {
                let m = &chip.messages()[lookup.index];
                let mult = expected[m.offset];
                let fields = &expected[m.offset + 1..=m.offset + m.arity];
                if let Some(fixed) = lookup.multiplicity {
                    ensure!(
                        fixed == mult as usize,
                        "message {} multiplicity",
                        lookup.index
                    );
                }
                let holds = lookup.checks.iter().all(|&i| vals[i] == 0);
                if m.kind == Kind::Byte {
                    let tuple: &[u32; 5] = fields.try_into().map_err(|_| "Byte arity")?;
                    let member = mult == 0 || table.contains(tuple);
                    // The extractor's conditional Byte checks require the
                    // other assert_zero predicates. See compare.py.
                    ensure!(
                        !constraints_ok || holds == member,
                        "Lean Byte lookup {}",
                        lookup.index
                    );
                    projected_accepts &= member;
                    continue;
                }
                let mut bounded = true;
                for p in &lookup.ports {
                    let val = fields[p.field];
                    if let Some(constant) = p.constant {
                        ensure!(
                            mult == 0 || constant == val as usize,
                            "constant port at message {}",
                            lookup.index
                        );
                    } else if let Some(slot) = p.slot {
                        let sent = gated(val, mult);
                        ensure!(
                            ports[p.side][slot] == sent,
                            "Lean port side {} slot {slot} at message {}",
                            p.side,
                            lookup.index
                        );
                        count += 1;
                        if m.kind == Kind::Memory && m.send && p.field >= 3 {
                            bounded &= sent <= 255;
                        }
                    }
                }
                for &i in &lookup.checks {
                    ensure!(
                        self.kinds[i] != b'e' || vals[i] == 0,
                        "unsolved port binding {i}"
                    );
                }
                ensure!(
                    bounded == holds,
                    "Lean interface bound at message {}",
                    lookup.index
                );
                projected_accepts &= bounded;
            }
            ensure!(
                projected_accepts == accepted,
                "full native and port verdicts differ"
            );
        }
        for &(side, slot, col) in &self.direct {
            ensure!(
                ports[side][slot] == main[col],
                "Lean annotated column {col}"
            );
            count += 1;
        }
        ensure!(
            (verdict == "1") == projected_accepts,
            "Lean verdict disagrees with native projection"
        );
        ensure!(
            !tag.starts_with("real ") || accepted,
            "real row rejected by native reference"
        );
        Ok(Row {
            stem: stem.into(),
            tag: tag.into(),
            main,
            fixed: self.fixed.clone(),
            expected,
            chip,
            ports: count,
            port_values: ports,
            projected: self.projected,
        })
    }
}

fn read(path: &Path) -> Res<String> {
    fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn validate_tag(row: &Row, real: &mut BTreeMap<String, Vec<u32>>, mutated: bool) -> Res<()> {
    let parts: Vec<_> = row.tag.split_whitespace().collect();
    match parts.as_slice() {
        ["real", name, shard, index] if !mutated => {
            decimal(shard)?;
            decimal(index)?;
            let key = format!("{name} {shard} {index}");
            ensure!(
                real.insert(key, row.main.clone()).is_none(),
                "duplicate real tag"
            );
        }
        ["zero", "0", "0"] if !mutated => {
            ensure!(
                row.main.iter().all(|&x| x == 0)
                    && real.insert(row.tag.clone(), row.main.clone()).is_none(),
                "invalid zero row"
            );
        }
        ["mutated", name, shard, index, "main", col, old, new] if mutated => {
            let base = real
                .get(&format!("{name} {shard} {index}"))
                .ok_or("unknown mutation source")?;
            let (col, old, new) = (decimal(col)?, field(old)?, field(new)?);
            ensure!(
                base.get(col) == Some(&old)
                    && old != new
                    && !row.fixed.iter().any(|(k, _)| *k == col),
                "invalid mutation column or old value"
            );
            ensure!(
                row.main
                    .iter()
                    .enumerate()
                    .all(|(i, v)| *v == if i == col { new } else { base[i] }),
                "mutation tag disagrees with raw columns"
            );
        }
        _ => return Err(format!("bad or out-of-order tag {}", row.tag)),
    }
    Ok(())
}

fn module_counts(summary: &str, chip: Chip) -> Res<BTreeMap<String, (usize, usize)>> {
    let prefix = format!("{}.", chip.name());
    let mut counts = BTreeMap::new();
    for line in summary.lines() {
        let parts: Vec<_> = line.split_whitespace().collect();
        if let ["module", stem, "covered", covered, "kept", kept, "mutated", mutated] =
            parts.as_slice()
        {
            if stem.starts_with(&prefix) {
                let (kept, mutated) = (decimal(kept)?, decimal(mutated)?);
                ensure!(
                    kept <= decimal(covered)?
                        && counts.insert(stem.to_string(), (kept, mutated)).is_none(),
                    "invalid summary count for {stem}"
                );
            }
        }
    }
    Ok(counts)
}

/// Read all nonopaque chip modules in the stage, including their perturbations.
/// Both references are checked before publishing a batch to a benchmark.
pub fn load(stage: &Path, chip: Chip) -> Res<Batch> {
    let dir = stage.join("rows");
    let table = read(&dir.join("byte_table"))?
        .lines()
        .map(|line| {
            numbers(line, 5)?
                .try_into()
                .map_err(|_| "Byte table width".to_string())
        })
        .collect::<Res<Table>>()?;
    ensure!(!table.is_empty(), "empty Byte table");
    let mut counts = module_counts(&read(&dir.join("summary"))?, chip)?;
    let modules: &[&str] = match chip {
        Chip::ShaExtend => &["ShaExtend"],
        Chip::Jump => &["Jump_is_jump", "Jump_is_jumpi", "Jump_is_jumpdirect", "top"],
        Chip::MemoryBump => &["MemoryBump"],
        Chip::Lookup => return Err("lookup groups use the lookup subcommand".into()),
        Chip::ShaCompress => &[
            "ShaCompress_is_initialize",
            "ShaCompress_is_compression",
            "ShaCompress_is_finalize",
            "top",
        ],
    };
    ensure!(
        counts.len() == modules.len()
            && modules
                .iter()
                .all(|m| counts.contains_key(&format!("{}.{m}", chip.name()))),
        "expected all chip modules in the stage summary"
    );
    let text = read(&stage.join("columns").join(format!("{}.json", chip.name())))?;
    let mut json = text.as_str();
    let info = parse(&mut json, 0)?;
    ensure!(
        json.trim().is_empty()
            && info.get("chip")?.text()? == chip.name()
            && info.get("lean")?.text()? == chip.name()
            && info.get("main_width")?.num()? == chip.layout().width
            && info.get("main")?.num()? == 0
            && !info.get("has_preprocessed")?.flag()?,
        "unsupported chip column layout"
    );
    let mut rows = Vec::new();
    let mut sources = BTreeMap::new();
    for m in info.get("modules")?.list()? {
        if m.get("opaque")?.flag()? {
            continue;
        }
        let stem = format!("{}.{}", chip.name(), m.get("lean")?.text()?);
        ensure!(
            stem.chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.'),
            "unsafe module name"
        );
        let (kept, mutated) = counts
            .remove(&stem)
            .ok_or_else(|| format!("summary missing {stem}"))?;
        let total = kept.checked_add(mutated).ok_or("row count overflow")?;
        let data = |ext: &str| read(&dir.join(format!("{stem}.{ext}")));
        let (main, witness, native) = (data("main")?, data("rows")?, data("rust")?);
        let mut native = native.lines();
        check_native_header(chip, native.next().ok_or("empty native header")?)
            .map_err(|e| format!("{stem}: {e}"))?;
        let (mut main, mut witness) = (main.lines(), witness.lines());
        if total == 0 {
            ensure!(
                main.next().is_none() && witness.next().is_none() && native.next().is_none(),
                "{stem}: expected empty rows"
            );
            continue;
        }
        let lean = data("lean")?;
        let mut lean = lean.lines();
        let schema = Module::read(chip, &info, m, lean.next().ok_or("empty Lean header")?)
            .map_err(|e| format!("{stem}: {e}"))?;
        let mut bases = BTreeMap::new();
        for i in 0..total {
            let (Some(raw), Some(w), Some(r), Some(l)) =
                (main.next(), witness.next(), native.next(), lean.next())
            else {
                return Err(format!("{stem}: missing row {i} of {total}"));
            };
            let context = |e: String| {
                format!(
                    "{stem} row {i} [{}]: {e}",
                    r.split('|').next().unwrap_or_default().trim()
                )
            };
            let row = schema
                .row(chip, &stem, [raw, w, r, l], &table)
                .map_err(context)?;
            validate_tag(&row, &mut bases, i >= kept).map_err(context)?;
            if row.tag.starts_with("real ") {
                let first = sources
                    .entry(row.tag.clone())
                    .or_insert_with(|| row.main.clone());
                ensure!(first == &row.main, "inconsistent raw row for {}", row.tag);
            }
            rows.push(row);
        }
        ensure!(
            main.next().is_none()
                && witness.next().is_none()
                && native.next().is_none()
                && lean.next().is_none(),
            "{stem}: extra rows beyond summary"
        );
    }
    ensure!(
        counts.is_empty() && !sources.is_empty(),
        "missing modules or no real rows for {}",
        chip.name()
    );
    Ok(Batch { chip, rows })
}

#[cfg(test)]
mod tests {
    use super::*;

    // Synthetic parser controls, independent of evaluate(). Production replay
    // uses the complete native and Lean records from native.py --stage.
    fn messages(chip: Chip, first_byte: &str, first_read: &str) -> String {
        let mut text = String::new();
        let (mut byte, mut read) = (Some(first_byte), Some(first_read));
        for item in chip.messages() {
            let special = match (item.send, item.kind) {
                (true, Kind::Byte) => byte.take(),
                (true, Kind::Memory) => read.take(),
                _ => None,
            };
            if let Some(value) = special {
                text.push_str(value);
            } else {
                text.push_str(&"0 ".repeat(item.arity + 1));
            }
            text.push(';');
        }
        text
    }

    #[test]
    fn table_and_gated_bound_are_independent_of_asserts() {
        let table = Table::from([[4, 0, 0, 22, 33]]);
        for chip in [Chip::ShaExtend, Chip::ShaCompress] {
            let active = "1 4 0 0 22 33";
            let read = "1 0 0 9 255 0 0 0";
            let width = chip.layout().output_width;
            let bit = chip.layout().byte_offset();
            for (msg, memory, asserts, member, ok) in [
                (active, read, "", 1, 1),
                (active, read, "2:17", 1, 0),
                ("1 4 0 0 22 34", read, "", 0, 0),
                ("0 4 0 0 22 34", read, "", 1, 1),
                (active, "2 0 0 9 128 0 0 0", "", 1, 0),
                (active, "0 0 0 9 256 0 0 0", "", 1, 1),
            ] {
                let out = reference(chip, asserts, &messages(chip, msg, memory), &table).unwrap();
                assert_eq!(out.len(), width);
                assert_eq!((out[bit], out[width - 1]), (member, ok));
            }
        }
    }

    #[test]
    fn reject_malformed_fields_and_inconsistent_headers() {
        for t in ["0:1 0:2", "1:0", "2:1", "1:2130706433", "-1:4", "1:3 0:1"] {
            assert!(sparse(t, 2).is_err(), "{t}");
        }
        assert!(parse(&mut r#"{"x":1,"x":2}"#, 0).is_err());
        assert!(parse(&mut "[1,]", 0).is_err());
        assert!(parse(&mut "[-1]", 0).is_err());
        assert!(check_native_header(Chip::ShaExtend, "78 0 | send:Byte:local:5").is_err());
        assert!(reference(Chip::ShaCompress, "", "0 0;", &Table::new()).is_err());
        assert!(module_counts(
            "module ShaExtend.x covered 4 kept 5 mutated 0",
            Chip::ShaExtend
        )
        .is_err());
    }

    #[test]
    fn tag_binds_exactly_one_free_column_and_batch_locates_the_first_bad_word() {
        let chip = Chip::ShaExtend;
        let mut bases = BTreeMap::new();
        let mut row = Row {
            stem: "ShaExtend.test".into(),
            tag: "real sample 0 2".into(),
            main: vec![0; chip.layout().width],
            fixed: vec![(1, 0)],
            expected: vec![0; chip.layout().output_width],
            chip,
            ports: 0,
            port_values: Default::default(),
            projected: false,
        };
        validate_tag(&row, &mut bases, false).unwrap();
        row.tag = "mutated sample 0 2 main 2 0 3".into();
        row.main[2] = 3;
        validate_tag(&row, &mut bases, true).unwrap();
        row.main[5] = 1;
        assert!(validate_tag(&row, &mut bases, true).is_err());
        row.main[5] = 0;
        let batch = Batch {
            chip,
            rows: vec![row],
        };
        assert!(batch.check(&[]).is_err());
        let mut out = batch.rows[0].expected.clone();
        for (pos, diagnostic) in [
            (0, "assert_zero[0]"),
            (chip.layout().constraints, "multiplicity"),
            (chip.layout().byte_offset(), "Byte check[0]"),
            (out.len() - 1, "verdict"),
        ] {
            out[pos] = 1;
            let error = batch.check(&out).unwrap_err();
            assert!(
                error.contains("mutated sample") && error.contains(diagnostic),
                "{error}"
            );
            out[pos] = 0;
        }
    }

    #[test]
    fn port_direction_and_index_are_semantic() {
        let m = Message {
            send: true,
            kind: Kind::Memory,
            offset: 12,
            arity: 7,
        };
        assert_eq!(port_field(&m, "mem_read[2].val[3]", 2).unwrap(), 6);
        assert!(port_field(&m, "mem_write[2].val[3]", 2).is_err());
        assert!(port_field(&m, "mem_read[1].val[3]", 2).is_err());
        assert_eq!(gated(MODULUS - 1, MODULUS - 1), 1);
    }

    #[test]
    fn lean_port_binding_and_projected_verdict_are_checked_separately() {
        let chip = Chip::ShaExtend;
        let n = chip.layout().constraints;
        let index = chip
            .messages()
            .iter()
            .position(|m| m.send && m.kind == Kind::Memory)
            .unwrap();
        let mut schema = Module {
            fixed: vec![],
            vars: vec![0],
            air: (0..n).map(Some).collect(),
            bindings: n..n,
            kinds: vec![b'e'; n],
            projected: false,
            widths: [1, 0],
            direct: vec![],
            lookups: vec![Lookup {
                index,
                multiplicity: Some(1),
                checks: vec![],
                ports: vec![Port {
                    field: 3,
                    side: 0,
                    slot: Some(0),
                    constant: None,
                }],
            }],
        };
        let tag = "mutated example 0 0 main 0 1 0";
        let raw = format!("{tag} | {}", "0 ".repeat(chip.layout().width));
        let native = |b: &str| format!("{tag} | | {}", messages(chip, b, "1 0 0 9 33 0 0 0"));
        let normal = native("0 4 0 0 1 2");
        let rejected = native("1 4 0 0 1 2");
        let table = Table::new();
        let check = |m: &Module, r: &str, l: &str| m.row(chip, "test", [&raw, "0", r, l], &table);
        assert!(check(&schema, &normal, "1 | | 33 |").is_ok());
        assert!(check(&schema, &normal, "1 | | 34 |")
            .unwrap_err()
            .contains("port"));
        assert!(check(&schema, &normal, "0 | 0:1 | 33 |")
            .unwrap_err()
            .contains("assert_zero"));
        assert!(check(&schema, &rejected, "1 | | 33 |").is_err());
        schema.projected = true;
        schema.widths = [0, 0];
        schema.lookups.clear();
        // A specialization omitting lookups cannot certify full acceptance.
        let row = check(&schema, &rejected, "1 | | |").unwrap();
        assert_eq!(row.expected.last(), Some(&0));
    }
}
