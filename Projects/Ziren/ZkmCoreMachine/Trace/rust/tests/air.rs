use zf_trace::air::{evaluate, evaluate_into, validate, Chip, Kind, MODULUS};

#[path = "../parser.rs"]
mod parser;

const EXTEND: &str = include_str!("../../../Hash/Generated/ShaExtend.lean");
const COMPRESS: &str = include_str!("../../../Hash/Generated/ShaCompress.lean");

#[test]
fn layout_matches_every_lookup() {
    for (chip, source, width, constraints, words) in [
        (Chip::ShaExtend, EXTEND, 166, 78, 675),
        (Chip::ShaCompress, COMPRESS, 249, 445, 1391),
    ] {
        let air = parser::parse(chip.name(), source);
        let layout = chip.layout();
        assert_eq!(layout.width, width);
        assert_eq!(layout.output_width, words);
        assert_eq!(layout.constraints, constraints);
        assert_eq!(air.constraints, constraints);
        assert_eq!(air.width, width);
        assert!(!air.bindings.is_empty());
        assert_eq!(air.values.len(), layout.byte_offset());
        assert_eq!(air.lookups.len(), chip.messages().len());
        let mut next = constraints;
        let mut bytes = 0;
        for (i, (info, lookup)) in chip.messages().iter().zip(air.lookups).enumerate() {
            assert_eq!(format!("{:?}", info.kind), lookup.kind);
            assert_eq!(info.send, i < layout.sends);
            assert_eq!(info.send, lookup.send);
            assert_eq!(info.offset, next);
            assert_eq!(info.offset, lookup.offset);
            assert_eq!(info.arity, lookup.arity);
            next += 1 + info.arity;
            bytes += usize::from(info.kind == Kind::Byte);
        }
        assert_eq!(next, layout.byte_offset());
        assert_eq!(bytes, layout.byte_checks);
    }
}

#[test]
fn rejects_unsupported_source() {
    for (before, after) in [
        ("m 165", "m 166"),
        ("m 165", "p 0"),
        ("m 165", "m 1 / 2"),
        ("m 165", "t999"),
        ("let t1", "let t0"),
        ("let t1", "let t01"),
        ("(1 - m 10)", "(2130706433 - m 10)"),
        (".memory,", ".instruction,"),
        (".byte, [8,", ".byte, [9,"),
        ("m 11, 0, 0, 0]", "m 11, 0, 0]"),
        (
            "end Ziren.Hash.ShaExtend",
            "end Ziren.Hash.ShaExtend\n#eval 1",
        ),
    ] {
        let text = EXTEND.replacen(before, after, 1);
        assert_ne!(text, EXTEND);
        assert!(
            std::panic::catch_unwind(|| parser::parse("ShaExtend", &text)).is_err(),
            "{after}"
        );
    }
}

#[test]
fn raw_ports_byte_gating_and_order() {
    let chip = Chip::ShaExtend;
    let layout = chip.layout();
    let mut row = [0u32; 166];
    let zeros = evaluate(chip, &row, 1).unwrap();
    assert_eq!(zeros.last(), Some(&1));
    row[3] = 9;
    row[2] = MODULUS - 1;
    row[11] = 65536;
    row[12] = 1024;
    row[4] = 256;
    let dormant = evaluate(chip, &row, 1).unwrap();
    assert_eq!(
        &dormant[78..90],
        &[0, 5, 0, 0, MODULUS - 1, 10, 0, 8, 65536, 0, 0, 0]
    );
    assert_eq!(dormant[111], MODULUS - 25); // -1 + 4 * 9 - 60
    assert!(dormant[layout.byte_offset()..].iter().all(|&v| v == 1));
    row[165] = 2;
    let active = evaluate(chip, &row, 1).unwrap();
    assert_eq!(active[0], 2);
    assert_eq!(active[84], 2);
    assert_eq!(active[86], 65536);
    assert_eq!(&active[layout.byte_offset()..][..2], &[0, 0]);
    assert_eq!(active.last(), Some(&0));

    let compress = evaluate(Chip::ShaCompress, &[0; 249], 1).unwrap();
    assert_eq!(compress[8], MODULUS - 1);
    assert_eq!(compress[19], MODULUS - 1);
    assert_eq!(compress.last(), Some(&0));
}

#[test]
fn invalid_input_is_rejected_before_writing() {
    for chip in [Chip::ShaExtend, Chip::ShaCompress] {
        let l = chip.layout();
        let mut rows = vec![0; l.width * 2];
        let mut output = vec![11; 2 * l.output_width];
        assert!(validate(chip, &rows[1..]).is_err());
        assert!(evaluate_into(chip, &rows, &mut output[1..], 1).is_err());
        assert!(evaluate_into(chip, &rows, &mut output, 0).is_err());
        for bad in [MODULUS, u32::MAX] {
            rows[l.width + 4] = bad;
            let msg = evaluate_into(chip, &rows, &mut output, 2).unwrap_err();
            assert!(msg.contains("row 1 column 4"));
        }
        assert!(output.iter().all(|&v| v == 11));
        assert!(evaluate(chip, &[], 3).unwrap().is_empty());
    }
}

#[test]
fn parallel_batches_preserve_row_and_field_order() {
    for chip in [Chip::ShaExtend, Chip::ShaCompress] {
        let l = chip.layout();
        let mut seed = 91u32;
        let rows: Vec<_> = (0..l.width * 17)
            .map(|_| {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                seed % MODULUS
            })
            .collect();
        let single = evaluate(chip, &rows, 1).unwrap();
        assert!(single.iter().all(|&v| v < MODULUS));
        let mut out = vec![0; single.len()];
        for threads in [2, 3, 8, 23] {
            out.fill(u32::MAX);
            evaluate_into(chip, &rows, &mut out, threads).unwrap();
            assert_eq!(out, single);
        }
        for (row, result) in rows.chunks(l.width).zip(single.chunks(l.output_width)) {
            assert_eq!(result, evaluate(chip, row, 1).unwrap());
            assert!(result[l.byte_offset()..].iter().all(|&v| v <= 1));
        }
    }
}
