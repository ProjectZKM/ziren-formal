//! Print the core, compress and shrink WHIR schedules at the default stacking height.
use zkm_pcs::jagged_pcs::DEFAULT_LOG_STACKING_HEIGHT;
use zkm_pcs::whir::jagged::{compress_whir_config, core_whir_config, shrink_whir_config};

fn main() {
    let lsh = DEFAULT_LOG_STACKING_HEIGHT as usize;
    for (name, c) in [("core", core_whir_config(lsh)), ("compress", compress_whir_config(lsh)),
                      ("shrink", shrink_whir_config(lsh))] {
        let rounds: Vec<String> = c.round_parameters.iter().map(|r| format!(
            "{{\"fold\":{},\"queries\":{},\"query_pow\":{},\"ood\":{},\"log_inv_rate\":{},\"pow\":{:?}}}",
            r.folding_factor, r.num_queries, r.queries_pow_bits, r.ood_samples, r.log_inv_rate,
            r.pow_bits)).collect();
        println!("{{\"name\":\"{}\",\"lsh\":{},\"start_rate\":{},\"start_ood\":{},\"final_log\":{},\"final_queries\":{},\"final_pow\":{},\"batch_pow\":{},\"rounds\":[{}]}}",
            name, lsh, c.starting_log_inv_rate, c.starting_ood_samples, c.final_poly_log_degree,
            c.final_queries, c.final_pow_bits, c.batch_pow_bits, rounds.join(","));
    }
}
