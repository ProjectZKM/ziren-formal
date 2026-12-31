-- Generated from Ziren's assert_complete by scripts/recursion/assert_complete.rs.
module

public import Lib.FeltAssertion
public import Spec.Ziren.BoundaryValues

@[expose] public section

namespace zkm_recursion_circuit.machine

def assert_complete {F : Type} [OfNat F 0] [OfNat F 1] [Sub F] [Mul F]
    (p : Spec.Ziren.BoundaryValues F) (flag : F) : List (FeltAssertion F) :=
  let r250 := flag - 1
  let r251 := flag * r250
  let r252 := flag * p.next_pc
  let r253 := p.start_shard - 1
  let r254 := flag * r253
  let r255 := flag * p.next_shard
  let r256 := p.contains_execution_shard - 1
  let r257 := flag * r256
  let r258 := p.start_execution_shard - 1
  let r259 := flag * r258
  let r260 := flag * p.start_reconstruct_deferred_digest 0
  let r261 := flag * p.start_reconstruct_deferred_digest 1
  let r262 := flag * p.start_reconstruct_deferred_digest 2
  let r263 := flag * p.start_reconstruct_deferred_digest 3
  let r264 := flag * p.start_reconstruct_deferred_digest 4
  let r265 := flag * p.start_reconstruct_deferred_digest 5
  let r266 := flag * p.start_reconstruct_deferred_digest 6
  let r267 := flag * p.start_reconstruct_deferred_digest 7
  let r268 := p.end_reconstruct_deferred_digest 0 - p.deferred_proofs_digest 0
  let r269 := flag * r268
  let r270 := p.end_reconstruct_deferred_digest 1 - p.deferred_proofs_digest 1
  let r271 := flag * r270
  let r272 := p.end_reconstruct_deferred_digest 2 - p.deferred_proofs_digest 2
  let r273 := flag * r272
  let r274 := p.end_reconstruct_deferred_digest 3 - p.deferred_proofs_digest 3
  let r275 := flag * r274
  let r276 := p.end_reconstruct_deferred_digest 4 - p.deferred_proofs_digest 4
  let r277 := flag * r276
  let r278 := p.end_reconstruct_deferred_digest 5 - p.deferred_proofs_digest 5
  let r279 := flag * r278
  let r280 := p.end_reconstruct_deferred_digest 6 - p.deferred_proofs_digest 6
  let r281 := flag * r280
  let r282 := p.end_reconstruct_deferred_digest 7 - p.deferred_proofs_digest 7
  let r283 := flag * r282
  let r284 := p.global_chain_start 0 - p.global_chain_end 0
  let r285 := flag * r284
  let r286 := flag * p.global_pow_witness
  let r287 := p.global_chain_start 0 - p.global_h_star 0
  let r288 := r286 * r287
  let r289 := p.global_chain_start 1 - p.global_chain_end 1
  let r290 := flag * r289
  let r291 := flag * p.global_pow_witness
  let r292 := p.global_chain_start 1 - p.global_h_star 1
  let r293 := r291 * r292
  let r294 := p.global_chain_start 2 - p.global_chain_end 2
  let r295 := flag * r294
  let r296 := flag * p.global_pow_witness
  let r297 := p.global_chain_start 2 - p.global_h_star 2
  let r298 := r296 * r297
  let r299 := p.global_chain_start 3 - p.global_chain_end 3
  let r300 := flag * r299
  let r301 := flag * p.global_pow_witness
  let r302 := p.global_chain_start 3 - p.global_h_star 3
  let r303 := r301 * r302
  let r304 := p.global_chain_start 4 - p.global_chain_end 4
  let r305 := flag * r304
  let r306 := flag * p.global_pow_witness
  let r307 := p.global_chain_start 4 - p.global_h_star 4
  let r308 := r306 * r307
  let r309 := p.global_chain_start 5 - p.global_chain_end 5
  let r310 := flag * r309
  let r311 := flag * p.global_pow_witness
  let r312 := p.global_chain_start 5 - p.global_h_star 5
  let r313 := r311 * r312
  let r314 := p.global_chain_start 6 - p.global_chain_end 6
  let r315 := flag * r314
  let r316 := flag * p.global_pow_witness
  let r317 := p.global_chain_start 6 - p.global_h_star 6
  let r318 := r316 * r317
  let r319 := p.global_chain_start 7 - p.global_chain_end 7
  let r320 := flag * r319
  let r321 := flag * p.global_pow_witness
  let r322 := p.global_chain_start 7 - p.global_h_star 7
  let r323 := r321 * r322
  let r324 := flag * p.global_sum 0
  let r325 := flag * p.global_sum 1
  let r326 := flag * p.global_sum 2
  let r327 := flag * p.global_sum 3
  let r328 := flag * p.global_sum 4
  [ .eq (r251) 0,
    .eq (r252) 0,
    .eq (r254) 0,
    .ne (r255) 1,
    .eq (r257) 0,
    .eq (r259) 0,
    .eq (r260) 0,
    .eq (r261) 0,
    .eq (r262) 0,
    .eq (r263) 0,
    .eq (r264) 0,
    .eq (r265) 0,
    .eq (r266) 0,
    .eq (r267) 0,
    .eq (r269) 0,
    .eq (r271) 0,
    .eq (r273) 0,
    .eq (r275) 0,
    .eq (r277) 0,
    .eq (r279) 0,
    .eq (r281) 0,
    .eq (r283) 0,
    .eq (r285) 0,
    .eq (r288) 0,
    .eq (r290) 0,
    .eq (r293) 0,
    .eq (r295) 0,
    .eq (r298) 0,
    .eq (r300) 0,
    .eq (r303) 0,
    .eq (r305) 0,
    .eq (r308) 0,
    .eq (r310) 0,
    .eq (r313) 0,
    .eq (r315) 0,
    .eq (r318) 0,
    .eq (r320) 0,
    .eq (r323) 0,
    .eq (r324) 0,
    .eq (r325) 0,
    .eq (r326) 0,
    .eq (r327) 0,
    .eq (r328) 0 ]

end zkm_recursion_circuit.machine
