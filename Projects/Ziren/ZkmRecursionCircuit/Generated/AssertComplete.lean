-- Generated from Builder IR.
module

public import Lib.BuilderIR
public import Projects.Ziren.ZkmRecursionCircuit.Spec.BoundaryValues

@[expose] public section

namespace zkm_recursion_circuit.machine
open Spec.Ziren BuilderIR

variable {F : Type}

def completePorts (p : BoundaryValues F) (flag : F) : Store (Expr F)
  | 33 => .input (p.deferred_proofs_digest 0)
  | 34 => .input (p.deferred_proofs_digest 1)
  | 35 => .input (p.deferred_proofs_digest 2)
  | 36 => .input (p.deferred_proofs_digest 3)
  | 37 => .input (p.deferred_proofs_digest 4)
  | 38 => .input (p.deferred_proofs_digest 5)
  | 39 => .input (p.deferred_proofs_digest 6)
  | 40 => .input (p.deferred_proofs_digest 7)
  | 42 => .input (p.next_pc)
  | 43 => .input (p.start_shard)
  | 44 => .input (p.next_shard)
  | 45 => .input (p.start_execution_shard)
  | 175 => .input (p.start_reconstruct_deferred_digest 0)
  | 176 => .input (p.start_reconstruct_deferred_digest 1)
  | 177 => .input (p.start_reconstruct_deferred_digest 2)
  | 178 => .input (p.start_reconstruct_deferred_digest 3)
  | 179 => .input (p.start_reconstruct_deferred_digest 4)
  | 180 => .input (p.start_reconstruct_deferred_digest 5)
  | 181 => .input (p.start_reconstruct_deferred_digest 6)
  | 182 => .input (p.start_reconstruct_deferred_digest 7)
  | 183 => .input (p.end_reconstruct_deferred_digest 0)
  | 184 => .input (p.end_reconstruct_deferred_digest 1)
  | 185 => .input (p.end_reconstruct_deferred_digest 2)
  | 186 => .input (p.end_reconstruct_deferred_digest 3)
  | 187 => .input (p.end_reconstruct_deferred_digest 4)
  | 188 => .input (p.end_reconstruct_deferred_digest 5)
  | 189 => .input (p.end_reconstruct_deferred_digest 6)
  | 190 => .input (p.end_reconstruct_deferred_digest 7)
  | 207 => .input (p.global_chain_start 0)
  | 208 => .input (p.global_chain_start 1)
  | 209 => .input (p.global_chain_start 2)
  | 210 => .input (p.global_chain_start 3)
  | 211 => .input (p.global_chain_start 4)
  | 212 => .input (p.global_chain_start 5)
  | 213 => .input (p.global_chain_start 6)
  | 214 => .input (p.global_chain_start 7)
  | 215 => .input (p.global_chain_end 0)
  | 216 => .input (p.global_chain_end 1)
  | 217 => .input (p.global_chain_end 2)
  | 218 => .input (p.global_chain_end 3)
  | 219 => .input (p.global_chain_end 4)
  | 220 => .input (p.global_chain_end 5)
  | 221 => .input (p.global_chain_end 6)
  | 222 => .input (p.global_chain_end 7)
  | 223 => .input (p.global_h_star 0)
  | 224 => .input (p.global_h_star 1)
  | 225 => .input (p.global_h_star 2)
  | 226 => .input (p.global_h_star 3)
  | 227 => .input (p.global_h_star 4)
  | 228 => .input (p.global_h_star 5)
  | 229 => .input (p.global_h_star 6)
  | 230 => .input (p.global_h_star 7)
  | 231 => .input (p.global_pow_witness)
  | 232 => .input (p.global_sum 0)
  | 233 => .input (p.global_sum 1)
  | 234 => .input (p.global_sum 2)
  | 235 => .input (p.global_sum 3)
  | 236 => .input (p.global_sum 4)
  | 239 => .input (p.contains_execution_shard)
  | 249 => .input (flag)
  | _ => .imm 0

def completeCode : List Instr :=
  [ .set 250 (.sub (.input 249) (.imm 1)),
    .set 251 (.mul (.input 249) (.input 250)),
    .check (.compare (.eq (.input 251) (.imm 0))),
    .set 252 (.mul (.input 249) (.input 42)),
    .check (.compare (.eq (.input 252) (.imm 0))),
    .set 253 (.sub (.input 43) (.imm 1)),
    .set 254 (.mul (.input 249) (.input 253)),
    .check (.compare (.eq (.input 254) (.imm 0))),
    .set 255 (.mul (.input 249) (.input 44)),
    .check (.compare (.ne (.input 255) (.imm 1))),
    .set 256 (.sub (.input 239) (.imm 1)),
    .set 257 (.mul (.input 249) (.input 256)),
    .check (.compare (.eq (.input 257) (.imm 0))),
    .set 258 (.sub (.input 45) (.imm 1)),
    .set 259 (.mul (.input 249) (.input 258)),
    .check (.compare (.eq (.input 259) (.imm 0))),
    .set 260 (.mul (.input 249) (.input 175)),
    .check (.compare (.eq (.input 260) (.imm 0))),
    .set 261 (.mul (.input 249) (.input 176)),
    .check (.compare (.eq (.input 261) (.imm 0))),
    .set 262 (.mul (.input 249) (.input 177)),
    .check (.compare (.eq (.input 262) (.imm 0))),
    .set 263 (.mul (.input 249) (.input 178)),
    .check (.compare (.eq (.input 263) (.imm 0))),
    .set 264 (.mul (.input 249) (.input 179)),
    .check (.compare (.eq (.input 264) (.imm 0))),
    .set 265 (.mul (.input 249) (.input 180)),
    .check (.compare (.eq (.input 265) (.imm 0))),
    .set 266 (.mul (.input 249) (.input 181)),
    .check (.compare (.eq (.input 266) (.imm 0))),
    .set 267 (.mul (.input 249) (.input 182)),
    .check (.compare (.eq (.input 267) (.imm 0))),
    .set 268 (.sub (.input 183) (.input 33)),
    .set 269 (.mul (.input 249) (.input 268)),
    .check (.compare (.eq (.input 269) (.imm 0))),
    .set 270 (.sub (.input 184) (.input 34)),
    .set 271 (.mul (.input 249) (.input 270)),
    .check (.compare (.eq (.input 271) (.imm 0))),
    .set 272 (.sub (.input 185) (.input 35)),
    .set 273 (.mul (.input 249) (.input 272)),
    .check (.compare (.eq (.input 273) (.imm 0))),
    .set 274 (.sub (.input 186) (.input 36)),
    .set 275 (.mul (.input 249) (.input 274)),
    .check (.compare (.eq (.input 275) (.imm 0))),
    .set 276 (.sub (.input 187) (.input 37)),
    .set 277 (.mul (.input 249) (.input 276)),
    .check (.compare (.eq (.input 277) (.imm 0))),
    .set 278 (.sub (.input 188) (.input 38)),
    .set 279 (.mul (.input 249) (.input 278)),
    .check (.compare (.eq (.input 279) (.imm 0))),
    .set 280 (.sub (.input 189) (.input 39)),
    .set 281 (.mul (.input 249) (.input 280)),
    .check (.compare (.eq (.input 281) (.imm 0))),
    .set 282 (.sub (.input 190) (.input 40)),
    .set 283 (.mul (.input 249) (.input 282)),
    .check (.compare (.eq (.input 283) (.imm 0))),
    .set 284 (.sub (.input 207) (.input 215)),
    .set 285 (.mul (.input 249) (.input 284)),
    .check (.compare (.eq (.input 285) (.imm 0))),
    .set 286 (.mul (.input 249) (.input 231)),
    .set 287 (.sub (.input 207) (.input 223)),
    .set 288 (.mul (.input 286) (.input 287)),
    .check (.compare (.eq (.input 288) (.imm 0))),
    .set 289 (.sub (.input 208) (.input 216)),
    .set 290 (.mul (.input 249) (.input 289)),
    .check (.compare (.eq (.input 290) (.imm 0))),
    .set 291 (.mul (.input 249) (.input 231)),
    .set 292 (.sub (.input 208) (.input 224)),
    .set 293 (.mul (.input 291) (.input 292)),
    .check (.compare (.eq (.input 293) (.imm 0))),
    .set 294 (.sub (.input 209) (.input 217)),
    .set 295 (.mul (.input 249) (.input 294)),
    .check (.compare (.eq (.input 295) (.imm 0))),
    .set 296 (.mul (.input 249) (.input 231)),
    .set 297 (.sub (.input 209) (.input 225)),
    .set 298 (.mul (.input 296) (.input 297)),
    .check (.compare (.eq (.input 298) (.imm 0))),
    .set 299 (.sub (.input 210) (.input 218)),
    .set 300 (.mul (.input 249) (.input 299)),
    .check (.compare (.eq (.input 300) (.imm 0))),
    .set 301 (.mul (.input 249) (.input 231)),
    .set 302 (.sub (.input 210) (.input 226)),
    .set 303 (.mul (.input 301) (.input 302)),
    .check (.compare (.eq (.input 303) (.imm 0))),
    .set 304 (.sub (.input 211) (.input 219)),
    .set 305 (.mul (.input 249) (.input 304)),
    .check (.compare (.eq (.input 305) (.imm 0))),
    .set 306 (.mul (.input 249) (.input 231)),
    .set 307 (.sub (.input 211) (.input 227)),
    .set 308 (.mul (.input 306) (.input 307)),
    .check (.compare (.eq (.input 308) (.imm 0))),
    .set 309 (.sub (.input 212) (.input 220)),
    .set 310 (.mul (.input 249) (.input 309)),
    .check (.compare (.eq (.input 310) (.imm 0))),
    .set 311 (.mul (.input 249) (.input 231)),
    .set 312 (.sub (.input 212) (.input 228)),
    .set 313 (.mul (.input 311) (.input 312)),
    .check (.compare (.eq (.input 313) (.imm 0))),
    .set 314 (.sub (.input 213) (.input 221)),
    .set 315 (.mul (.input 249) (.input 314)),
    .check (.compare (.eq (.input 315) (.imm 0))),
    .set 316 (.mul (.input 249) (.input 231)),
    .set 317 (.sub (.input 213) (.input 229)),
    .set 318 (.mul (.input 316) (.input 317)),
    .check (.compare (.eq (.input 318) (.imm 0))),
    .set 319 (.sub (.input 214) (.input 222)),
    .set 320 (.mul (.input 249) (.input 319)),
    .check (.compare (.eq (.input 320) (.imm 0))),
    .set 321 (.mul (.input 249) (.input 231)),
    .set 322 (.sub (.input 214) (.input 230)),
    .set 323 (.mul (.input 321) (.input 322)),
    .check (.compare (.eq (.input 323) (.imm 0))),
    .set 324 (.mul (.input 249) (.input 232)),
    .check (.compare (.eq (.input 324) (.imm 0))),
    .set 325 (.mul (.input 249) (.input 233)),
    .check (.compare (.eq (.input 325) (.imm 0))),
    .set 326 (.mul (.input 249) (.input 234)),
    .check (.compare (.eq (.input 326) (.imm 0))),
    .set 327 (.mul (.input 249) (.input 235)),
    .check (.compare (.eq (.input 327) (.imm 0))),
    .set 328 (.mul (.input 249) (.input 236)),
    .check (.compare (.eq (.input 328) (.imm 0))) ]

def completeIR (p : BoundaryValues F) (flag : F) : List (FeltAssertion (Expr F)) :=
  [ (.eq (.mul (.input (flag)) (.sub (.input (flag)) (.imm 1))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.next_pc))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.start_shard)) (.imm 1))) (.imm 0)),
    (.ne (.mul (.input (flag)) (.input (p.next_shard))) (.imm 1)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.contains_execution_shard)) (.imm 1))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.start_execution_shard)) (.imm 1))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.start_reconstruct_deferred_digest 0))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.start_reconstruct_deferred_digest 1))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.start_reconstruct_deferred_digest 2))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.start_reconstruct_deferred_digest 3))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.start_reconstruct_deferred_digest 4))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.start_reconstruct_deferred_digest 5))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.start_reconstruct_deferred_digest 6))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.start_reconstruct_deferred_digest 7))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.end_reconstruct_deferred_digest 0)) (.input (p.deferred_proofs_digest 0)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.end_reconstruct_deferred_digest 1)) (.input (p.deferred_proofs_digest 1)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.end_reconstruct_deferred_digest 2)) (.input (p.deferred_proofs_digest 2)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.end_reconstruct_deferred_digest 3)) (.input (p.deferred_proofs_digest 3)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.end_reconstruct_deferred_digest 4)) (.input (p.deferred_proofs_digest 4)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.end_reconstruct_deferred_digest 5)) (.input (p.deferred_proofs_digest 5)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.end_reconstruct_deferred_digest 6)) (.input (p.deferred_proofs_digest 6)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.end_reconstruct_deferred_digest 7)) (.input (p.deferred_proofs_digest 7)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.global_chain_start 0)) (.input (p.global_chain_end 0)))) (.imm 0)),
    (.eq (.mul (.mul (.input (flag)) (.input (p.global_pow_witness))) (.sub (.input (p.global_chain_start 0)) (.input (p.global_h_star 0)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.global_chain_start 1)) (.input (p.global_chain_end 1)))) (.imm 0)),
    (.eq (.mul (.mul (.input (flag)) (.input (p.global_pow_witness))) (.sub (.input (p.global_chain_start 1)) (.input (p.global_h_star 1)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.global_chain_start 2)) (.input (p.global_chain_end 2)))) (.imm 0)),
    (.eq (.mul (.mul (.input (flag)) (.input (p.global_pow_witness))) (.sub (.input (p.global_chain_start 2)) (.input (p.global_h_star 2)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.global_chain_start 3)) (.input (p.global_chain_end 3)))) (.imm 0)),
    (.eq (.mul (.mul (.input (flag)) (.input (p.global_pow_witness))) (.sub (.input (p.global_chain_start 3)) (.input (p.global_h_star 3)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.global_chain_start 4)) (.input (p.global_chain_end 4)))) (.imm 0)),
    (.eq (.mul (.mul (.input (flag)) (.input (p.global_pow_witness))) (.sub (.input (p.global_chain_start 4)) (.input (p.global_h_star 4)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.global_chain_start 5)) (.input (p.global_chain_end 5)))) (.imm 0)),
    (.eq (.mul (.mul (.input (flag)) (.input (p.global_pow_witness))) (.sub (.input (p.global_chain_start 5)) (.input (p.global_h_star 5)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.global_chain_start 6)) (.input (p.global_chain_end 6)))) (.imm 0)),
    (.eq (.mul (.mul (.input (flag)) (.input (p.global_pow_witness))) (.sub (.input (p.global_chain_start 6)) (.input (p.global_h_star 6)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.sub (.input (p.global_chain_start 7)) (.input (p.global_chain_end 7)))) (.imm 0)),
    (.eq (.mul (.mul (.input (flag)) (.input (p.global_pow_witness))) (.sub (.input (p.global_chain_start 7)) (.input (p.global_h_star 7)))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.global_sum 0))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.global_sum 1))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.global_sum 2))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.global_sum 3))) (.imm 0)),
    (.eq (.mul (.input (flag)) (.input (p.global_sum 4))) (.imm 0)) ]

def assert_complete [Field F] (p : BoundaryValues F) (flag : F) :=
  (completeIR p flag).map (compareMap (Expr.eval id))

end zkm_recursion_circuit.machine
