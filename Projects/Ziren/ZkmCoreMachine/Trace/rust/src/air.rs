//! Each result row contains the constraints, raw sends and receives (multiplicity
//! then values), Byte checks in send order, and the row acceptance bit.
//! Acceptance includes bounds on gated memory reads, but no cross-row balance.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i32)] // Shared with the zf_launch switch.
pub enum Chip {
    ShaExtend = 0,
    ShaCompress = 1,
    Jump = 2,
    MemoryBump = 3,
    /// One grouped local Byte interaction. Not a complete AIR in Self::ALL.
    Lookup = 4,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Byte,
    Memory,
    PrecompileChain,
    Program,
    State,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message {
    pub send: bool,
    pub kind: Kind,
    /// Index of the multiplicity relative to the beginning of the output row.
    pub offset: usize,
    /// Number of raw field values following the multiplicity.
    pub arity: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub width: usize,
    pub constraints: usize,
    pub sends: usize,
    pub receives: usize,
    pub byte_checks: usize,
    pub output_width: usize,
}

impl Layout {
    pub const fn byte_offset(self) -> usize {
        self.output_width - self.byte_checks - 1
    }
}

include!(concat!(env!("OUT_DIR"), "/air.rs"));

impl Chip {
    /// AIRs with complete witness, reference and mutation replay.
    pub const ALL: [Self; 4] = [
        Self::ShaExtend,
        Self::ShaCompress,
        Self::Jump,
        Self::MemoryBump,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::ShaExtend => "ShaExtend",
            Self::ShaCompress => "ShaCompress",
            Self::Jump => "Jump",
            Self::MemoryBump => "MemoryBump",
            Self::Lookup => "Lookup",
        }
    }

    pub const fn layout(self) -> Layout {
        match self {
            Self::ShaExtend => SHA_EXTEND_LAYOUT,
            Self::ShaCompress => SHA_COMPRESS_LAYOUT,
            Self::Jump => JUMP_LAYOUT,
            Self::MemoryBump => MEMORY_BUMP_LAYOUT,
            Self::Lookup => Layout {
                width: 9,
                constraints: 0,
                sends: 0,
                receives: 0,
                byte_checks: 0,
                output_width: 4,
            },
        }
    }

    pub const fn messages(self) -> &'static [Message] {
        match self {
            Self::ShaExtend => SHA_EXTEND_MESSAGES,
            Self::ShaCompress => SHA_COMPRESS_MESSAGES,
            Self::Jump => JUMP_MESSAGES,
            Self::MemoryBump => MEMORY_BUMP_MESSAGES,
            Self::Lookup => &[],
        }
    }

    fn batch(self, rows: &[u32], out: &mut [u32]) {
        let layout = self.layout();
        let eval = match self {
            Self::ShaExtend => sha_extend,
            Self::ShaCompress => sha_compress,
            Self::Jump => jump,
            Self::MemoryBump => memory_bump,
            Self::Lookup => lookup,
        };
        for (row, dest) in rows
            .chunks_exact(layout.width)
            .zip(out.chunks_exact_mut(layout.output_width))
        {
            eval(row, dest);
        }
    }
}

/// Validate the entire input before either CPU or CUDA evaluation.
/// Returns the required number of output words.
pub fn validate(chip: Chip, rows: &[u32]) -> Result<usize, String> {
    let layout = chip.layout();
    if !rows.len().is_multiple_of(layout.width) {
        return Err(format!(
            "{} requires {} main columns per row",
            chip.name(),
            layout.width
        ));
    }
    if let Some(i) = rows.iter().position(|&x| x >= MODULUS) {
        return Err(format!(
            "{} row {} column {}: {} is not below {}",
            chip.name(),
            i / layout.width,
            i % layout.width,
            rows[i],
            MODULUS
        ));
    }
    (rows.len() / layout.width)
        .checked_mul(layout.output_width)
        .ok_or_else(|| "output length overflow".into())
}

/// Run a contiguous batch using at most `threads` workers. Each worker owns
/// disjoint output rows, so the ordering is independent of scheduling.
pub fn evaluate_into(
    chip: Chip,
    rows: &[u32],
    out: &mut [u32],
    threads: usize,
) -> Result<(), String> {
    let expected = validate(chip, rows)?;
    if out.len() != expected {
        return Err(format!(
            "expected {expected} output words, got {}",
            out.len()
        ));
    }
    dispatch(chip, rows, out, threads)
}

pub fn evaluate(chip: Chip, rows: &[u32], threads: usize) -> Result<Vec<u32>, String> {
    let mut out = Vec::new();
    evaluate_reusing(chip, rows, threads, &mut out)?;
    Ok(out)
}

/// Reuse the allocation without carrying over any previous row contents.
pub fn evaluate_reusing(
    chip: Chip,
    rows: &[u32],
    threads: usize,
    out: &mut Vec<u32>,
) -> Result<(), String> {
    let len = validate(chip, rows)?;
    out.clear();
    out.resize(len, 0);
    dispatch(chip, rows, out, threads)
}

fn dispatch(chip: Chip, rows: &[u32], out: &mut [u32], threads: usize) -> Result<(), String> {
    if threads == 0 {
        return Err("worker count must be positive".into());
    }
    let layout = chip.layout();
    let count = rows.len() / layout.width;
    if threads == 1 || count <= 1 {
        chip.batch(rows, out);
        return Ok(());
    }
    let batch = count.div_ceil(threads);
    std::thread::scope(|scope| {
        for (input, dest) in rows
            .chunks(batch * layout.width)
            .zip(out.chunks_mut(batch * layout.output_width))
        {
            std::thread::Builder::new()
                .spawn_scoped(scope, move || chip.batch(input, dest))
                .map_err(|e| format!("cannot start evaluator worker: {e}"))?;
        }
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_field_boundaries() {
        assert_eq!(MODULUS, 2_130_706_433);
        let p = i128::from(MODULUS);
        for a in [0, 1, 2, 255, MODULUS / 2, MODULUS - 2, MODULUS - 1] {
            for b in [0, 1, 256, 65536, MODULUS / 2, MODULUS - 1] {
                let (x, y) = (i128::from(a), i128::from(b));
                assert_eq!(zf_air_add(a, b), (x + y).rem_euclid(p) as u32);
                assert_eq!(zf_air_sub(a, b), (x - y).rem_euclid(p) as u32);
                assert_eq!(zf_air_mul(a, b), (x * y).rem_euclid(p) as u32);
            }
        }
    }

    #[test]
    fn byte_and_range_tables() {
        for b in 0..256 {
            for c in 0..256 {
                let scale = 2u32.pow(c % 8);
                for (op, a, high) in [
                    (0, b & c, 0),
                    (2, b ^ c, 0),
                    (4, 0, 0),
                    (6, u32::from(b < c), 0),
                    (5, b / scale, b % scale),
                ] {
                    assert_eq!(zf_air_byte(1, op, a, high, b, c), 1);
                    assert_eq!(zf_air_byte(1, op, a + 1, high, b, c), 0);
                    assert_eq!(zf_air_byte(1, op, a, high + 1, b, c), 0);
                }
                assert_eq!(zf_air_byte(1, 8, 256 * b + c, 0, 0, 0), 1);
            }
        }
        for bits in 0..=10 {
            let limit = 2u32.pow(bits);
            assert_eq!(zf_air_byte(1, 10, limit - 1, 0, bits, 0), 1);
            assert_eq!(zf_air_byte(1, 10, limit, 0, bits, 0), 0);
        }
        assert_eq!(zf_air_byte(1, 10, 0, 0, 11, 0), 0);
        assert_eq!(zf_air_byte(1, 10, 0, 0, MODULUS - 1, 0), 0);
        assert_eq!(zf_air_byte(1, 8, 65536, 0, 0, 0), 0);
        assert_eq!(zf_air_byte(1, 8, 0, 0, 1, 0), 0);
        assert_eq!(zf_air_byte(1, 4, 0, 0, 256, 0), 0);
        assert_eq!(zf_air_byte(1, 4, 0, 0, 0, 256), 0);
        assert_eq!(zf_air_byte(0, 4, 0, 0, 256, 256), 1);
        assert_eq!(zf_air_byte(2, 4, 0, 0, 255, 255), 1);
    }
}
