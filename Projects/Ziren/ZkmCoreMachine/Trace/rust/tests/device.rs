#![cfg(feature = "cuda")]
use zf_trace::{
    air::{self, Chip},
    cuda::Device,
};

#[test]
#[ignore = "requires an allocated CUDA device"]
fn tile_boundaries_and_bad_rows() {
    let mut device = Device::new(0).unwrap();
    let mut output = Vec::new();
    for chip in Chip::ALL.into_iter().chain([Chip::ShaExtend]) {
        let w = chip.layout().width;
        for count in [0, 1, 129, 8193, 11] {
            let rows: Vec<u32> = (0..w * count)
                .map(|i| (i as u32).wrapping_mul(0x473ac) % air::MODULUS)
                .collect();
            let cpu = air::evaluate(chip, &rows, 1).unwrap();
            let (gpu, _) = device.evaluate(chip, &rows).unwrap();
            assert!(cpu == gpu, "full output for {chip:?}, {count} rows");
            output.fill(u32::MAX);
            let (reused, _) = device.evaluate_reusing(chip, &rows, &mut output).unwrap();
            assert!(cpu == reused, "reused output for {chip:?}, {count} rows");
        }
        assert!(device.evaluate(chip, &[0]).is_err());
        assert!(device.evaluate(chip, &vec![air::MODULUS; w]).is_err());
    }
}
