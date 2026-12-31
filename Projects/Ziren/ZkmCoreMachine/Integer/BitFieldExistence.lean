import Projects.Ziren.ZkmCoreMachine.Integer.BitField

/-! EXT and INS rows for every operand and field. -/

namespace ZirenDet.Bridge.Integer
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord carries)
open ZirenDet.Bridge.Alu
open Ziren.Lookup (InTable)
open private bitFlags low3 byte8 byteFlags from Projects.Ziren.ZkmCoreMachine.Alu.ShiftLeft
open private maskWitness carry bitFlagWitness byteFlagWitness from
  Projects.Ziren.ZkmCoreMachine.Alu.Existence

/-- Limbs of a wrapping sum of two words. -/
theorem sum_witness {b0 b1 b2 b3 c0 c1 c2 c3 : F} (hb0 : b0.val ≤ 255) (hb1 : b1.val ≤ 255)
    (hb2 : b2.val ≤ 255) (hb3 : b3.val ≤ 255) (hc0 : c0.val ≤ 255) (hc1 : c1.val ≤ 255)
    (hc2 : c2.val ≤ 255) (hc3 : c3.val ≤ 255) :
    ∃ a0 a1 a2 a3 : F, a0.val ≤ 255 ∧ a1.val ≤ 255 ∧ a2.val ≤ 255 ∧ a3.val ≤ 255 ∧
      let k0 := (b0 + c0 - a0) * (256 : F)⁻¹
      let k1 := (b1 + c1 - a1 + k0) * (256 : F)⁻¹
      let k2 := (b2 + c2 - a2 + k1) * (256 : F)⁻¹
      let k3 := (b3 + c3 - a3 + k2) * (256 : F)⁻¹
      k0 * (k0 - 1) = 0 ∧ k1 * (k1 - 1) = 0 ∧ k2 * (k2 - 1) = 0 ∧ k3 * (k3 - 1) = 0 := by
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, k0, k1, k2, k3, _⟩ :=
    add_witness (num b0 b1 b2 b3) (num c0 c1 c2 c3)
  have part {a b c d : F} (ha : a.val ≤ 255) (hb : b.val ≤ 255) (hc : c.val ≤ 255)
      (hd : d.val ≤ 255) : digit (num a b c d) = a ∧ digit (num a b c d / 256) = b ∧
      digit (num a b c d / 65536) = c ∧ digit (num a b c d / 16777216) = d := by
    simp only [num]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ZMod.val_injective KB ?_ <;> rw [digit_val] <;> omega
  obtain ⟨p0, p1, p2, p3⟩ := part hb0 hb1 hb2 hb3
  obtain ⟨q0, q1, q2, q3⟩ := part hc0 hc1 hc2 hc3
  simp only [p0, p1, p2, p3, q0, q1, q2, q3] at k0 k1 k2 k3
  exact ⟨a0, a1, a2, a3, h0, h1, h2, h3, k0, k1, k2, k3⟩

section
open Chips.MiscInstrs.MiscInstrs_is_ext

attribute [local irreducible] digit bitOf hot moved quot rest shiftedByte

set_option maxHeartbeats 4000000 in
/-- Every operand and every field inside the word have a satisfying EXT row. -/
theorem ext_exists (b : Isa.W) (msbd lsb : ℕ) (fits : lsb + msbd < 32) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 1 ∧
      in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (in_program_op_c w) (BitVec.ofNat 32 (32 * msbd + lsb)) ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else extField b msbd lsb) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  have row : ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 1 ∧
      in_program_op_a_0 w = flag zero ∧ in_mem_read_0_val w = [x0, x1, x2, x3] ∧
      in_program_op_c w = [digit (32 * msbd + lsb), ((((32 * msbd + lsb) / 256 : ℕ)) : F), 0, 0] :=
        by
    let k := 31 - lsb - msbd
    let n := 31 - msbd
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, mu, r0, r1, r2, r3, c0, c1, c2, c3, g0, g1, g2, g3,
      a0, a1, a2, a3, left⟩ := left_witness x0 x1 x2 x3 k (by omega) hx0 hx1 hx2 hx3
    casesm* _ ∧ _
    have shifted : Encodes [a0, a1, a2, a3] (toWord [x0, x1, x2, x3] <<< k) := by assumption
    obtain ⟨ha0, ha1, ha2, ha3⟩ := bounds shifted
    obtain ⟨r, s, _, hr, hs, er, _⟩ := maskWitness ha3
    replace hr : r.val ≤ 127 := Nat.le_of_lt_succ hr
    have hE := bytes_le ha0 ha1 ha2 ha3 zero_byte zero_byte zero_byte zero_byte
    let E := bytes a0 a1 a2 a3 0 0 0 0
    have imm : digit (32 * msbd + lsb) + ((((32 * msbd + lsb) / 256 : ℕ)) : F) * 256 -
        ((lsb : F) + (msbd : F) * 32) = 0 := by
      have e : (32 * msbd + lsb) % 256 + (32 * msbd + lsb) / 256 * 256 = lsb + msbd * 32 := by omega
      have := congrArg (fun n : ℕ => (n : F)) e
      push_cast at this
      rw [digit]
      linear_combination this
    have vl : (lsb : F).val = lsb := val_nat (by omega)
    have vm : (msbd : F).val = msbd := val_nat (by omega)
    have immb : ((((32 * msbd + lsb) / 256 : ℕ)) : F).val ≤ 255 := by
      rw [val_nat (by omega)]
      omega
    have lb : (lsb : F).val ≤ 255 := by omega
    have mb : (msbd : F).val ≤ 255 := by omega
    have sum1 : bitOf k 0 + bitOf k 1 * 2 + bitOf k 2 * 4 + bitOf k 3 * 8 + bitOf k 4 * 16 +
        bitOf k 5 * 32 + bitOf k 6 * 64 + bitOf k 7 * 128 - (31 - (lsb : F) - (msbd : F)) = 0 := by
      rw [bits_sum (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat,
        sub_self]
    have sum2 : bitOf n 0 + bitOf n 1 * 2 + bitOf n 2 * 4 + bitOf n 3 * 8 + bitOf n 4 * 16 +
        bitOf n 5 * 32 + bitOf n 6 * 64 + bitOf n 7 * 128 - (31 - (msbd : F)) = 0 := by
      rw [bits_sum (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat, sub_self]
    have both : ((lsb : F) + (msbd : F)).val = lsb + msbd := by
      rw [ZMod.val_add_of_lt (by unfold KB; omega), vl, vm]
    have both1 : ((lsb : F) + (msbd : F)).val ≤ 255 := by omega
    have both2 : ((lsb : F) + (msbd : F)).val < 32 := by omega
    refine ⟨
      { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := 0, v6 := 0, v7 := 0,
        v8 := digit (32 * msbd + lsb), v9 := ((((32 * msbd + lsb) / 256 : ℕ)) : F), v10 := 0,
        v11 := 0, v12 := flag zero, v13 := 0, v14 := 1, v15 := 0, v16 := 0, v17 := 0, v18 := 0,
        v19 := limb zero (shiftedByte E n 0), v20 := limb zero (shiftedByte E n 1),
        v21 := limb zero (shiftedByte E n 2), v22 := limb zero (shiftedByte E n 3), v23 := 0,
        v24 := x0, v25 := x1, v26 := x2, v27 := x3, v28 := 0, v29 := digit (32 * msbd + lsb),
        v30 := ((((32 * msbd + lsb) / 256 : ℕ)) : F), v31 := 0, v32 := 0, v33 := 0, v34 := 0,
        v35 := 4, v36 := shiftedByte E n 0, v37 := shiftedByte E n 1, v38 := shiftedByte E n 2,
        v39 := shiftedByte E n 3, v40 := 0, v41 := 0, v42 := 0, v43 := 0, v44 := (lsb : F),
        v45 := (msbd : F), v46 := a0, v47 := a1, v48 := a2, v49 := a3, v50 := 0, v51 := 0,
        v52 := 0, v53 := 0, v54 := 0, v55 := 0, v56 := 0, v57 := 0, v58 := 0, v59 := 0, v81 := 0,
        v82 := 0, v83 := 0, v84 := 0, v85 := 0, v86 := 0, v87 := 0, v88 := 0, v89 := 0, v90 := 0,
        v91 := 0, v92 := 0, v93 := 0, v94 := 0, v95 := 0, v96 := 0, v97 := 0, v98 := 0, v99 := 0,
        v100 := 0, v101 := 0, v102 := 0, v103 := 0, v104 := 0, v105 := 0, v106 := 0, v107 := 0,
        v108 := 0, v109 := 0, v110 := 0, v111 := 0, v112 := 0, v113 := 0, v114 := 0, v115 := 0,
        v116 := 0, v117 := 0, v118 := 0, v119 := 0, v120 := 0, v122 := 0, v123 := 0, v124 := 0,
        v125 := 0, v126 := 0, v127 := 0, v128 := 0, v129 := 0, v130 := 0, v131 := 0, v132 := 0,
        v133 := 0, v134 := 0, v135 := 0, v136 := 0, v137 := 0, v138 := 0, v139 := 0, v140 := 0,
        v141 := 0, v142 := 0, v143 := 0, v144 := 0, v145 := 0, v146 := 0, v147 := 0, v148 := 0,
        v149 := 0, v150 := 0, v151 := 0, v152 := 0, v153 := 0, v154 := 0, v155 := 0, v156 := 0,
        v157 := 0, v158 := 0, v159 := 0, v160 := 0, v161 := 0, v162 := 0, v163 := 0, v164 := 0,
        v165 := 0, v166 := 0, v167 := 0, v168 := 0, v169 := 0, v170 := 0, v171 := 0, v172 := 0,
        v173 := 0, v175 := 0, v176 := 0, v177 := 0, v178 := 0, v179 := 0, v180 := 0, v181 := 0,
        v182 := 0, v183 := 0, v184 := 0, v185 := 0, v186 := 0, v187 := 0, v188 := 0, v189 := 0,
        v190 := 0, v191 := 0, v192 := 0, v193 := 0, v194 := 0, v195 := 0, v196 := 0, v197 := 0,
        v198 := 0, v199 := 0, v200 := 0, v201 := 0, v202 := 0, v203 := 0, v204 := 0, v205 := 0,
        v206 := 0, v207 := 0, v208 := 0, v209 := 0, v210 := 0, v211 := 0, v212 := 0, v213 := 0,
        v214 := 0, v215 := 0, v216 := 0, v217 := 0, v218 := 0, v219 := 0, v220 := 0, v221 := 0,
        v222 := 0, v223 := 0, v224 := 0, v225 := 0, v226 := 0, v228 := 0, v229 := 0, v230 := 0,
        v231 := 0, v232 := 0, v233 := 0, v234 := 0, v235 := 0, v236 := 0, v237 := 0, v238 := 0,
        v239 := 0, v240 := 0, v241 := 0, v242 := 0, v243 := 0, v244 := 0, v245 := 0, v246 := 0,
        v247 := 0, v248 := 0, v249 := 0, v250 := 0, v251 := 0, v252 := 0, v253 := 0, v254 := 0,
        v255 := 0, v256 := 0, v257 := 0, v258 := 0, v259 := 0, v260 := 0, v261 := 0, v262 := 0,
        v263 := 0, v264 := 0, v265 := 0, v266 := 0, v267 := 0, v268 := 0, v269 := 0, v270 := 0,
        v271 := 0, v272 := 0, v273 := 0, v274 := 0, v275 := 0, v276 := 0, v277 := 0, v278 := 0,
        v279 := 0, v280 := 0, v281 := 0, v282 := 0, v283 := 0, v284 := 0, v285 := 0, v286 := 0,
        v287 := 0, v288 := 0, v289 := 0, v290 := 0, v291 := 0, v292 := 0, v293 := 0, v294 := 0,
        v295 := 0, v296 := 0, v297 := 0, v298 := 0, v299 := 0, v300 := 0, v301 := 0, v302 := 0,
        v303 := 0, v304 := 0, v305 := 0, v306 := 0, v307 := 0, v308 := 0, v309 := 0, v310 := 0,
        v311 := 0, v312 := 0, v314 := 0, v315 := 0, v316 := 0, v317 := 0, v318 := 0, v319 := 0,
        v320 := 0, v321 := 0, v322 := 0, v323 := 0, v324 := 0, v325 := 0, v326 := 0, v327 := 0,
        v328 := 0, v329 := 0, v330 := 0, v331 := 0, v332 := 0, v333 := 0, v334 := 0, v335 := 0,
        v336 := 0, v337 := 0, v338 := bitOf k 0, v339 := bitOf k 1, v340 := bitOf k 2,
        v341 := bitOf k 3, v342 := bitOf k 4, v343 := bitOf k 5, v344 := bitOf k 6,
        v345 := bitOf k 7, v346 := f0, v347 := f1, v348 := f2, v349 := f3, v350 := f4, v351 := f5,
        v352 := f6, v353 := f7, v354 := mu, v355 := r0, v356 := r1, v357 := r2, v358 := r3,
        v359 := c0, v360 := c1, v361 := c2, v362 := c3, v363 := g0, v364 := g1, v365 := g2,
        v366 := g3, v367 := hot (n % 8) 0, v368 := hot (n % 8) 1, v369 := hot (n % 8) 2,
        v370 := hot (n % 8) 3, v371 := hot (n % 8) 4, v372 := hot (n % 8) 5,
        v373 := hot (n % 8) 6, v374 := hot (n % 8) 7, v375 := hot (n / 8 % 4) 0,
        v376 := hot (n / 8 % 4) 1, v377 := hot (n / 8 % 4) 2, v378 := hot (n / 8 % 4) 3,
        v379 := moved E n 0, v380 := moved E n 1, v381 := moved E n 2, v382 := moved E n 3,
        v383 := moved E n 4, v384 := moved E n 5, v385 := moved E n 6, v386 := moved E n 7,
        v387 := shiftedByte E n 0, v388 := shiftedByte E n 1, v389 := shiftedByte E n 2,
        v390 := shiftedByte E n 3, v391 := shiftedByte E n 4, v392 := shiftedByte E n 5,
        v393 := shiftedByte E n 6, v394 := quot E n 7, v395 := rest E n 0, v396 := rest E n 1,
        v397 := rest E n 2, v398 := rest E n 3, v399 := rest E n 4, v400 := rest E n 5,
        v401 := rest E n 6, v402 := rest E n 7, v403 := quot E n 0, v404 := quot E n 1,
        v405 := quot E n 2, v406 := quot E n 3, v407 := quot E n 4, v408 := quot E n 5,
        v409 := quot E n 6, v410 := quot E n 7, v411 := s, v412 := bitOf n 0, v413 := bitOf n 1,
        v414 := bitOf n 2, v415 := bitOf n 3, v416 := bitOf n 4, v417 := bitOf n 5,
        v418 := bitOf n 6, v419 := bitOf n 7,
        v1160 := (((0 + ((0 + (((0 - a3) + (((0 - a2) + (((0 - a1) + (((0 - a0) + (((0 - ((msbd :
          F))) + ((0 - ((lsb : F))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) *
          (256⁻¹))) * (256⁻¹))) * (256⁻¹)) * (((0 + ((0 + (((0 - a3) + (((0 - a2) + (((0 - a1) +
          (((0 - a0) + (((0 - ((msbd : F))) + ((0 - ((lsb : F))) * (256⁻¹))) * (256⁻¹))) *
          (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹)) - 1)),
        v1161 := 2, v1162 := x0, v1163 := x1, v1164 := x2, v1165 := x3, v1166 := 0, v1167 := 0,
        v1168 := 0, v1169 := 0, v1170 := 0, v1171 := 5, v1172 := 8, v1173 := r, v1174 := 2,
        v1175 := x0, v1176 := x1, v1177 := x2, v1178 := x3, v1179 := 0, v1180 := 0, v1181 := 0,
        v1182 := 0, v1183 := 0, v1184 := 0 }, ?_, rfl, rfl, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
      constraints_10, constraints_11, constraints_12, Chips.MiscInstrs.byte_shr_carry.rel,
      sub_zero, mul_one, zero_mul, mul_zero, sub_self, add_zero, zero_add, true_and]
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact zero_byte | exact bitOf_bit _ _ | exact hot_bit _ _
        | exact low_zero _ | exact low_one _ | exact low_select _ _ | exact high_zero _
        | exact high_one _ | exact high_select _ _ | exact hot_sum8 _ | exact hot_sum4 _
        | exact shifted_sum _ _ _ | exact result_gate _ _ | exact flag_limb _ _
        | exact moved_le hE _ _ | exact quot_le hE _ _ | exact rest_le hE _ _
        | exact shiftedByte_le hE _ _  | exact limb_le (shiftedByte_le hE _ _)
        | exact shr_lookup hE _ _
      | exact moved_select _ _ _ _ | exact moved_zero _ _ _ _ rfl | decide
  obtain ⟨w, hw, ib, ic, hz, r0, r1⟩ := row
  have hi : Encodes (in_program_op_c w) (BitVec.ofNat 32 (32 * msbd + lsb)) := by
    have v : ((((32 * msbd + lsb) / 256 : ℕ)) : F).val = (32 * msbd + lsb) / 256 := val_nat (by
      omega)
    rw [r1]
    refine encodes_limbs (digit_le _) (by omega) zero_byte zero_byte (BitVec.eq_of_toNat_eq ?_)
    rw [toNat_word (digit_le _) (by omega) zero_byte zero_byte, num, digit_val, v, ZMod.val_zero,
      BitVec.toNat_ofNat]
    omega
  have value : (toWord (in_program_op_c w)).toNat = 32 * msbd + lsb := by
    rw [hi.2, BitVec.toNat_ofNat]
    omega
  have h := (ext_computes w hw ib ic hi.1).2
  rw [value, r0, hb.2, hz, show (32 * msbd + lsb) / 32 = msbd by omega,
    show (32 * msbd + lsb) % 32 = lsb by omega] at h
  refine ⟨w, hw, ib, ic, hz, r0 ▸ hb, hi, ?_⟩
  cases zero <;> exact h
end

section
open Chips.MiscInstrs.MiscInstrs_is_ins

attribute [local irreducible] digit bitOf hot moved quot rest shiftedByte

set_option maxHeartbeats 8000000 in
/-- Every register pair and every field inside the word have a satisfying INS row. -/
theorem ins_exists (a b : Isa.W) (msb lsb : ℕ) (order : lsb ≤ msb) (fits : msb < 32) (zero : Bool) :
    ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 1 ∧
      in_program_op_a_0 w = flag zero ∧ Encodes (in_mem_read_0_val w) b ∧
      Encodes (in_mem_read_2_val w) a ∧
      Encodes (in_program_op_c w) (BitVec.ofNat 32 (32 * msb + lsb)) ∧
      Encodes (out_mem_write_2_val w) (if zero then 0 else insField a b msb lsb) := by
  obtain ⟨x0, x1, x2, x3, hb⟩ := limbs b
  obtain ⟨y0, y1, y2, y3, ha⟩ := limbs a
  obtain ⟨hx0, hx1, hx2, hx3⟩ := bounds hb
  obtain ⟨hy0, hy1, hy2, hy3⟩ := bounds ha
  have row : ∃ w : W, constraints w ∧ in_program_imm_b w = 0 ∧ in_program_imm_c w = 1 ∧
      in_program_op_a_0 w = flag zero ∧ in_mem_read_0_val w = [x0, x1, x2, x3] ∧
      in_mem_read_2_val w = [y0, y1, y2, y3] ∧
      in_program_op_c w = [digit (32 * msb + lsb), ((((32 * msb + lsb) / 256 : ℕ)) : F), 0, 0] := by
    let k := 31 - msb + lsb
    let n3 := msb - lsb
    let n4 := 31 - msb
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, mu, u0, u1, u2, u3, c0, c1, c2, c3, g0, g1, g2, g3,
      a0, a1, a2, a3, left⟩ := left_witness x0 x1 x2 x3 k (by omega) hx0 hx1 hx2 hx3
    casesm* _ ∧ _
    have shifted : Encodes [a0, a1, a2, a3] (toWord [x0, x1, x2, x3] <<< k) := by assumption
    obtain ⟨ha0, ha1, ha2, ha3⟩ := bounds shifted
    have hE1 := bytes_le hy0 hy1 hy2 hy3 hy0 hy1 hy2 hy3
    let E1 := bytes y0 y1 y2 y3 y0 y1 y2 y3
    have hE2 := bytes_le (shiftedByte_le hE1 lsb 0) (shiftedByte_le hE1 lsb 1)
      (shiftedByte_le hE1 lsb 2) (shiftedByte_le hE1 lsb 3) zero_byte zero_byte zero_byte zero_byte
    let E2 := bytes (shiftedByte E1 lsb 0) (shiftedByte E1 lsb 1) (shiftedByte E1 lsb 2)
      (shiftedByte E1 lsb 3) 0 0 0 0
    have hE3 := bytes_le (shiftedByte_le hE2 1 0) (shiftedByte_le hE2 1 1) (shiftedByte_le hE2 1 2)
      (shiftedByte_le hE2 1 3) zero_byte zero_byte zero_byte zero_byte
    let E3 := bytes (shiftedByte E2 1 0) (shiftedByte E2 1 1) (shiftedByte E2 1 2)
      (shiftedByte E2 1 3) 0 0 0 0
    obtain ⟨d0, d1, d2, d3, hd0, hd1, hd2, hd3, k0, k1, k2, k3⟩ := sum_witness
      (shiftedByte_le hE3 n3 0) (shiftedByte_le hE3 n3 1) (shiftedByte_le hE3 n3 2)
      (shiftedByte_le hE3 n3 3) ha0 ha1 ha2 ha3
    have hE4 := bytes_le hd0 hd1 hd2 hd3 hd0 hd1 hd2 hd3
    let E4 := bytes d0 d1 d2 d3 d0 d1 d2 d3
    obtain ⟨r1, s1, _, hr1, hs1, er1, _⟩ := maskWitness hy3
    replace hr1 : r1.val ≤ 127 := Nat.le_of_lt_succ hr1
    obtain ⟨r2, s2, _, hr2, hs2, er2, _⟩ := maskWitness (shiftedByte_le hE1 lsb 3)
    replace hr2 : r2.val ≤ 127 := Nat.le_of_lt_succ hr2
    obtain ⟨r3, s3, _, hr3, hs3, er3, _⟩ := maskWitness (shiftedByte_le hE2 1 3)
    replace hr3 : r3.val ≤ 127 := Nat.le_of_lt_succ hr3
    obtain ⟨r4, s4, _, hr4, hs4, er4, _⟩ := maskWitness hd3
    replace hr4 : r4.val ≤ 127 := Nat.le_of_lt_succ hr4
    have imm : digit (32 * msb + lsb) + ((((32 * msb + lsb) / 256 : ℕ)) : F) * 256 -
        ((lsb : F) + (msb : F) * 32) = 0 := by
      have e : (32 * msb + lsb) % 256 + (32 * msb + lsb) / 256 * 256 = lsb + msb * 32 := by omega
      have := congrArg (fun n : ℕ => (n : F)) e
      push_cast at this
      rw [digit]
      linear_combination this
    have vl : (lsb : F).val = lsb := val_nat (by omega)
    have vm : (msb : F).val = msb := val_nat (by omega)
    have immb : ((((32 * msb + lsb) / 256 : ℕ)) : F).val ≤ 255 := by
      rw [val_nat (by omega)]
      omega
    have lb : (lsb : F).val ≤ 255 := by omega
    have mb : (msb : F).val ≤ 255 := by omega
    have sum1 : bitOf k 0 + bitOf k 1 * 2 + bitOf k 2 * 4 + bitOf k 3 * 8 + bitOf k 4 * 16 +
        bitOf k 5 * 32 + bitOf k 6 * 64 + bitOf k 7 * 128 - (31 - (msb : F) + (lsb : F)) = 0 := by
      rw [bits_sum (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_ofNat, sub_self]
    have sum2 : bitOf lsb 0 + bitOf lsb 1 * 2 + bitOf lsb 2 * 4 + bitOf lsb 3 * 8 + bitOf lsb 4 *
      16 +
        bitOf lsb 5 * 32 + bitOf lsb 6 * 64 + bitOf lsb 7 * 128 - (lsb : F) = 0 := by
      rw [bits_sum (by omega), sub_self]
    have sum3 : bitOf 1 0 + bitOf 1 1 * 2 + bitOf 1 2 * 4 + bitOf 1 3 * 8 + bitOf 1 4 * 16 +
        bitOf 1 5 * 32 + bitOf 1 6 * 64 + bitOf 1 7 * 128 - 1 = 0 := by
      rw [bits_sum (by decide), Nat.cast_one, sub_self]
    have sum4 : bitOf n3 0 + bitOf n3 1 * 2 + bitOf n3 2 * 4 + bitOf n3 3 * 8 + bitOf n3 4 * 16 +
        bitOf n3 5 * 32 + bitOf n3 6 * 64 + bitOf n3 7 * 128 - ((msb : F) - (lsb : F)) = 0 := by
      rw [bits_sum (by omega), Nat.cast_sub order, sub_self]
    have sum5 : bitOf n4 0 + bitOf n4 1 * 2 + bitOf n4 2 * 4 + bitOf n4 3 * 8 + bitOf n4 4 * 16 +
        bitOf n4 5 * 32 + bitOf n4 6 * 64 + bitOf n4 7 * 128 - (31 - (msb : F)) = 0 := by
      rw [bits_sum (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat, sub_self]
    have next : ((msb : F) + 1).val = msb + 1 := by
      rw [ZMod.val_add_of_lt (by rw [vm]; exact (Nat.add_lt_add_right fits 1).trans (by decide)),
        vm]
      rfl
    have next1 : ((msb : F) + 1).val ≤ 255 := by omega
    have next2 : (lsb : F).val < ((msb : F) + 1).val := by omega
    have top : (msb : F).val < 32 := by omega
    refine ⟨
      { v0 := 0, v1 := 0, v2 := 0, v3 := 1, v4 := 2, v5 := 0, v6 := 0, v7 := 0,
        v8 := digit (32 * msb + lsb), v9 := ((((32 * msb + lsb) / 256 : ℕ)) : F), v10 := 0,
        v11 := 0, v12 := flag zero, v13 := 0, v14 := 1, v15 := y0, v16 := y1, v17 := y2,
        v18 := y3, v19 := limb zero (shiftedByte E4 n4 0), v20 := limb zero (shiftedByte E4 n4 1),
        v21 := limb zero (shiftedByte E4 n4 2), v22 := limb zero (shiftedByte E4 n4 3), v23 := 0,
        v24 := x0, v25 := x1, v26 := x2, v27 := x3, v28 := 0, v29 := digit (32 * msb + lsb),
        v30 := ((((32 * msb + lsb) / 256 : ℕ)) : F), v31 := 0, v32 := 0, v33 := 0, v34 := 0,
        v35 := 4, v36 := shiftedByte E4 n4 0, v37 := shiftedByte E4 n4 1,
        v38 := shiftedByte E4 n4 2, v39 := shiftedByte E4 n4 3, v40 := y0, v41 := y1, v42 := y2,
        v43 := y3, v44 := (lsb : F), v45 := (msb : F), v46 := a0, v47 := a1, v48 := a2, v49 := a3,
        v50 := 0, v51 := 0, v52 := 0, v53 := 0, v54 := 0, v55 := 0, v56 := 0, v57 := 0, v58 := 0,
        v59 := 0, v81 := 0, v82 := 0, v83 := 0, v84 := 0, v85 := 0, v86 := 0, v87 := 0, v88 := 0,
        v89 := 0, v90 := 0, v91 := 0, v92 := 0, v93 := hot (lsb % 8) 0, v94 := hot (lsb % 8) 1,
        v95 := hot (lsb % 8) 2, v96 := hot (lsb % 8) 3, v97 := hot (lsb % 8) 4,
        v98 := hot (lsb % 8) 5, v99 := hot (lsb % 8) 6, v100 := hot (lsb % 8) 7,
        v101 := hot (lsb / 8 % 4) 0, v102 := hot (lsb / 8 % 4) 1, v103 := hot (lsb / 8 % 4) 2,
        v104 := hot (lsb / 8 % 4) 3, v105 := moved E1 lsb 0, v106 := moved E1 lsb 1,
        v107 := moved E1 lsb 2, v108 := moved E1 lsb 3, v109 := moved E1 lsb 4,
        v110 := moved E1 lsb 5, v111 := moved E1 lsb 6, v112 := moved E1 lsb 7,
        v113 := shiftedByte E1 lsb 0, v114 := shiftedByte E1 lsb 1, v115 := shiftedByte E1 lsb 2,
        v116 := shiftedByte E1 lsb 3, v117 := shiftedByte E1 lsb 4, v118 := shiftedByte E1 lsb 5,
        v119 := shiftedByte E1 lsb 6, v120 := quot E1 lsb 7, v121 := rest E1 lsb 0,
        v122 := rest E1 lsb 1, v123 := rest E1 lsb 2, v124 := rest E1 lsb 3,
        v125 := rest E1 lsb 4, v126 := rest E1 lsb 5, v127 := rest E1 lsb 6,
        v128 := rest E1 lsb 7, v129 := quot E1 lsb 0, v130 := quot E1 lsb 1,
        v131 := quot E1 lsb 2, v132 := quot E1 lsb 3, v133 := quot E1 lsb 4,
        v134 := quot E1 lsb 5, v135 := quot E1 lsb 6, v136 := quot E1 lsb 7, v137 := s1,
        v138 := bitOf lsb 0, v139 := bitOf lsb 1, v140 := bitOf lsb 2, v141 := bitOf lsb 3,
        v142 := bitOf lsb 4, v143 := bitOf lsb 5, v144 := bitOf lsb 6, v145 := bitOf lsb 7,
        v146 := hot (1 % 8) 0, v147 := hot (1 % 8) 1, v148 := hot (1 % 8) 2,
        v149 := hot (1 % 8) 3, v150 := hot (1 % 8) 4, v151 := hot (1 % 8) 5,
        v152 := hot (1 % 8) 6, v153 := hot (1 % 8) 7, v154 := hot (1 / 8 % 4) 0,
        v155 := hot (1 / 8 % 4) 1, v156 := hot (1 / 8 % 4) 2, v157 := hot (1 / 8 % 4) 3,
        v158 := moved E2 1 0, v159 := moved E2 1 1, v160 := moved E2 1 2, v161 := moved E2 1 3,
        v162 := moved E2 1 4, v163 := moved E2 1 5, v164 := moved E2 1 6, v165 := moved E2 1 7,
        v166 := shiftedByte E2 1 0, v167 := shiftedByte E2 1 1, v168 := shiftedByte E2 1 2,
        v169 := shiftedByte E2 1 3, v170 := shiftedByte E2 1 4, v171 := shiftedByte E2 1 5,
        v172 := shiftedByte E2 1 6, v173 := quot E2 1 7, v174 := rest E2 1 0, v175 := rest E2 1 1,
        v176 := rest E2 1 2, v177 := rest E2 1 3, v178 := rest E2 1 4, v179 := rest E2 1 5,
        v180 := rest E2 1 6, v181 := rest E2 1 7, v182 := quot E2 1 0, v183 := quot E2 1 1,
        v184 := quot E2 1 2, v185 := quot E2 1 3, v186 := quot E2 1 4, v187 := quot E2 1 5,
        v188 := quot E2 1 6, v189 := quot E2 1 7, v190 := s2, v191 := bitOf 1 0,
        v192 := bitOf 1 1, v193 := bitOf 1 2, v194 := bitOf 1 3, v195 := bitOf 1 4,
        v196 := bitOf 1 5, v197 := bitOf 1 6, v198 := bitOf 1 7, v199 := hot (n3 % 8) 0,
        v200 := hot (n3 % 8) 1, v201 := hot (n3 % 8) 2, v202 := hot (n3 % 8) 3,
        v203 := hot (n3 % 8) 4, v204 := hot (n3 % 8) 5, v205 := hot (n3 % 8) 6,
        v206 := hot (n3 % 8) 7, v207 := hot (n3 / 8 % 4) 0, v208 := hot (n3 / 8 % 4) 1,
        v209 := hot (n3 / 8 % 4) 2, v210 := hot (n3 / 8 % 4) 3, v211 := moved E3 n3 0,
        v212 := moved E3 n3 1, v213 := moved E3 n3 2, v214 := moved E3 n3 3,
        v215 := moved E3 n3 4, v216 := moved E3 n3 5, v217 := moved E3 n3 6,
        v218 := moved E3 n3 7, v219 := shiftedByte E3 n3 0, v220 := shiftedByte E3 n3 1,
        v221 := shiftedByte E3 n3 2, v222 := shiftedByte E3 n3 3, v223 := shiftedByte E3 n3 4,
        v224 := shiftedByte E3 n3 5, v225 := shiftedByte E3 n3 6, v226 := quot E3 n3 7,
        v227 := rest E3 n3 0, v228 := rest E3 n3 1, v229 := rest E3 n3 2, v230 := rest E3 n3 3,
        v231 := rest E3 n3 4, v232 := rest E3 n3 5, v233 := rest E3 n3 6, v234 := rest E3 n3 7,
        v235 := quot E3 n3 0, v236 := quot E3 n3 1, v237 := quot E3 n3 2, v238 := quot E3 n3 3,
        v239 := quot E3 n3 4, v240 := quot E3 n3 5, v241 := quot E3 n3 6, v242 := quot E3 n3 7,
        v243 := s3, v244 := bitOf n3 0, v245 := bitOf n3 1, v246 := bitOf n3 2,
        v247 := bitOf n3 3, v248 := bitOf n3 4, v249 := bitOf n3 5, v250 := bitOf n3 6,
        v251 := bitOf n3 7, v252 := bitOf k 0, v253 := bitOf k 1, v254 := bitOf k 2,
        v255 := bitOf k 3, v256 := bitOf k 4, v257 := bitOf k 5, v258 := bitOf k 6,
        v259 := bitOf k 7, v260 := f0, v261 := f1, v262 := f2, v263 := f3, v264 := f4, v265 := f5,
        v266 := f6, v267 := f7, v268 := mu, v269 := u0, v270 := u1, v271 := u2, v272 := u3,
        v273 := c0, v274 := c1, v275 := c2, v276 := c3, v277 := g0, v278 := g1, v279 := g2,
        v280 := g3, v281 := d0, v282 := d1, v283 := d2, v284 := d3, v285 := hot (n4 % 8) 0,
        v286 := hot (n4 % 8) 1, v287 := hot (n4 % 8) 2, v288 := hot (n4 % 8) 3,
        v289 := hot (n4 % 8) 4, v290 := hot (n4 % 8) 5, v291 := hot (n4 % 8) 6,
        v292 := hot (n4 % 8) 7, v293 := hot (n4 / 8 % 4) 0, v294 := hot (n4 / 8 % 4) 1,
        v295 := hot (n4 / 8 % 4) 2, v296 := hot (n4 / 8 % 4) 3, v297 := moved E4 n4 0,
        v298 := moved E4 n4 1, v299 := moved E4 n4 2, v300 := moved E4 n4 3,
        v301 := moved E4 n4 4, v302 := moved E4 n4 5, v303 := moved E4 n4 6,
        v304 := moved E4 n4 7, v305 := shiftedByte E4 n4 0, v306 := shiftedByte E4 n4 1,
        v307 := shiftedByte E4 n4 2, v308 := shiftedByte E4 n4 3, v309 := shiftedByte E4 n4 4,
        v310 := shiftedByte E4 n4 5, v311 := shiftedByte E4 n4 6, v312 := quot E4 n4 7,
        v313 := rest E4 n4 0, v314 := rest E4 n4 1, v315 := rest E4 n4 2, v316 := rest E4 n4 3,
        v317 := rest E4 n4 4, v318 := rest E4 n4 5, v319 := rest E4 n4 6, v320 := rest E4 n4 7,
        v321 := quot E4 n4 0, v322 := quot E4 n4 1, v323 := quot E4 n4 2, v324 := quot E4 n4 3,
        v325 := quot E4 n4 4, v326 := quot E4 n4 5, v327 := quot E4 n4 6, v328 := quot E4 n4 7,
        v329 := s4, v330 := bitOf n4 0, v331 := bitOf n4 1, v332 := bitOf n4 2,
        v333 := bitOf n4 3, v334 := bitOf n4 4, v335 := bitOf n4 5, v336 := bitOf n4 6,
        v337 := bitOf n4 7, v338 := 0, v339 := 0, v340 := 0, v341 := 0, v342 := 0, v343 := 0,
        v344 := 0, v345 := 0, v346 := 0, v347 := 0, v348 := 0, v349 := 0, v350 := 0, v351 := 0,
        v352 := 0, v353 := 0, v354 := 0, v355 := 0, v356 := 0, v357 := 0, v358 := 0, v359 := 0,
        v360 := 0, v361 := 0, v362 := 0, v363 := 0, v364 := 0, v365 := 0, v366 := 0, v367 := 0,
        v368 := 0, v369 := 0, v370 := 0, v371 := 0, v372 := 0, v373 := 0, v374 := 0, v375 := 0,
        v376 := 0, v377 := 0, v378 := 0, v379 := 0, v380 := 0, v381 := 0, v382 := 0, v383 := 0,
        v384 := 0, v385 := 0, v386 := 0, v387 := 0, v388 := 0, v389 := 0, v390 := 0, v391 := 0,
        v392 := 0, v393 := 0, v394 := 0, v396 := 0, v397 := 0, v398 := 0, v399 := 0, v400 := 0,
        v401 := 0, v402 := 0, v403 := 0, v404 := 0, v405 := 0, v406 := 0, v407 := 0, v408 := 0,
        v409 := 0, v410 := 0, v411 := 0, v412 := 0, v413 := 0, v414 := 0, v415 := 0, v416 := 0,
        v417 := 0, v418 := 0, v419 := 0,
        v1132 := (((0 + ((0 + (((0 - a3) + (((0 - a2) + (((0 - a1) + (((0 - a0) + (((0 - ((msb :
          F))) + ((0 - ((lsb : F))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) *
          (256⁻¹))) * (256⁻¹))) * (256⁻¹)) * (((0 + ((0 + (((0 - a3) + (((0 - a2) + (((0 - a1) +
          (((0 - a0) + (((0 - ((msb : F))) + ((0 - ((lsb : F))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹)))
          * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹))) * (256⁻¹)) - 1)),
        v1133 := 2, v1134 := x0, v1135 := x1, v1136 := x2, v1137 := x3, v1138 := 0, v1139 := 0,
        v1140 := 0, v1141 := 0, v1142 := 0, v1143 := 5, v1144 := 8, v1145 := r1, v1146 := r2,
        v1147 := r3, v1148 := r4, v1149 := 2, v1150 := x0, v1151 := x1, v1152 := x2, v1153 := x3,
        v1154 := 0, v1155 := 0, v1156 := 0, v1157 := 0, v1158 := 0, v1159 := 0 }, ?_, rfl, rfl,
          rfl, rfl, rfl, rfl⟩
    simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
      constraints_4, constraints_5, constraints_6, constraints_7, constraints_8, constraints_9,
      constraints_10, constraints_11, constraints_12, constraints_13, constraints_14,
      constraints_15, Chips.MiscInstrs.byte_shr_carry.rel, sub_zero, mul_one, zero_mul, mul_zero,
      sub_self, add_zero, zero_add, true_and]
    repeat' apply And.intro
    all_goals first
      | with_reducible first
        | assumption | exact zero_byte | exact bitOf_bit _ _ | exact hot_bit _ _
        | exact low_zero _ | exact low_one _ | exact low_select _ _ | exact high_zero _
        | exact high_one _ | exact high_select _ _ | exact hot_sum8 _ | exact hot_sum4 _
        | exact shifted_sum _ _ _ | exact result_gate _ _ | exact flag_limb _ _
        | exact moved_le hE1 _ _ | exact quot_le hE1 _ _ | exact rest_le hE1 _ _
        | exact shiftedByte_le hE1 _ _ 
        | exact shr_lookup hE1 _ _
        | exact moved_le hE2 _ _ | exact quot_le hE2 _ _ | exact rest_le hE2 _ _
        | exact shiftedByte_le hE2 _ _ 
        | exact shr_lookup hE2 _ _
        | exact moved_le hE3 _ _ | exact quot_le hE3 _ _ | exact rest_le hE3 _ _
        | exact shiftedByte_le hE3 _ _ 
        | exact shr_lookup hE3 _ _
        | exact moved_le hE4 _ _ | exact quot_le hE4 _ _ | exact rest_le hE4 _ _
        | exact shiftedByte_le hE4 _ _  | exact limb_le (shiftedByte_le hE4 _ _)
        | exact shr_lookup hE4 _ _
      | exact moved_select _ _ _ _ | exact moved_zero _ _ _ _ rfl | decide
  obtain ⟨w, hw, ib, ic, hz, r0, r2, r1⟩ := row
  have hi : Encodes (in_program_op_c w) (BitVec.ofNat 32 (32 * msb + lsb)) := by
    have v : ((((32 * msb + lsb) / 256 : ℕ)) : F).val = (32 * msb + lsb) / 256 := val_nat (by omega)
    rw [r1]
    refine encodes_limbs (digit_le _) (by omega) zero_byte zero_byte (BitVec.eq_of_toNat_eq ?_)
    rw [toNat_word (digit_le _) (by omega) zero_byte zero_byte, num, digit_val, v, ZMod.val_zero,
      BitVec.toNat_ofNat]
    omega
  have value : (toWord (in_program_op_c w)).toNat = 32 * msb + lsb := by
    rw [hi.2, BitVec.toNat_ofNat]
    omega
  have h := (ins_computes w hw ib ic hi.1).2.2
  rw [value, r0, r2, hb.2, ha.2, hz, show (32 * msb + lsb) / 32 = msb by omega,
    show (32 * msb + lsb) % 32 = lsb by omega] at h
  refine ⟨w, hw, ib, ic, hz, r0 ▸ hb, r2 ▸ ha, hi, ?_⟩
  cases zero <;> exact h
end

end ZirenDet.Bridge.Integer
