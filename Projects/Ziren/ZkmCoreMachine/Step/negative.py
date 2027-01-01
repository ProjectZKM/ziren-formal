"""Require the step theorems to reject each change of an interaction, a definition or a claim."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, PROOFS, WORK, build, require

# Module, original text, replacement. The first group changes one generated interaction the way
# a changed AIR would. The second group changes a definition or a claim.
INTERACTIONS = [
    # The row fetches with the two register operands exchanged.
    ("Extraction", "[w.v0, 0, w.v9, w.v10, 0, 0, 0, w.v11, 0, 0, 0, w.v12, 0, 0]",
     "[w.v0, 0, w.v9, w.v11, 0, 0, 0, w.v10, 0, 0, 0, w.v12, 0, 0]"),
    # The row fetches another opcode.
    ("Extraction", "[w.v0, 15, w.v10, w.v11,", "[w.v0, 16, w.v10, w.v11,"),
    # The row fetches a wide second operand.
    ("Extraction", "[w.v0, 13, w.v7, w.v8, 0, 0, 0, w.v9,", "[w.v0, 13, w.v7, w.v8, w.v11, 0, 0, w.v9,"),
    # The row fetches an immediate third operand.
    ("Extraction", "w.v37, 0, 0, 0, w.v38, 0, 0]", "w.v37, 0, 0, 0, w.v38, 0, 1]"),
    # The row fetches at the delayed program counter.
    ("Extraction", "[w.v0, 12, w.v62,", "[w.v1, 12, w.v62,"),
    # The row sends a program counter eight bytes ahead.
    ("Extraction", "[w.v6, 5 + w.v7 + w.v8 * 65536, w.v1, 4 + w.v1]",
     "[w.v6, 5 + w.v7 + w.v8 * 65536, w.v1, 8 + w.v1]"),
    # The row receives the delayed program counter first.
    ("Extraction", "[w.v6, w.v7 + w.v8 * 65536, w.v0, w.v1]",
     "[w.v6, w.v7 + w.v8 * 65536, w.v1, w.v0]"),
    # The row reads its first operand from the destination register.
    ("Extraction", "[(1, [w.v6, w.v26, w.v10, w.v22, w.v23, w.v24, w.v25]),",
     "[(1, [w.v6, w.v26, w.v9, w.v22, w.v23, w.v24, w.v25]),"),
    # The row writes its result to the register of the second operand.
    ("Extraction", "(1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v17, w.v18, w.v19, w.v20])]",
     "(1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v10, w.v17, w.v18, w.v19, w.v20])]"),
    # The row returns the previous value of the destination register.
    ("Extraction", "(1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v17, w.v18, w.v19, w.v20])]",
     "(1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v13, w.v14, w.v15, w.v16])]"),
    # The row returns a changed first operand.
    ("Extraction", "[(1, [w.v6, 2 + w.v7 + w.v8 * 65536, w.v10, w.v22, w.v23, w.v24, w.v25]),",
     "[(1, [w.v6, 2 + w.v7 + w.v8 * 65536, w.v10, w.v23, w.v22, w.v24, w.v25]),"),
    # The immediate row fetches its immediate with two limbs exchanged.
    ("Extraction", "[w.v0, 0, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]",
     "[w.v0, 0, w.v9, w.v10, 0, 0, 0, w.v12, w.v11, w.v13, w.v14, w.v15, 0, 1]"),
    # The immediate row fetches a register as third operand.
    ("Extraction", "[w.v0, 16, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 1]",
     "[w.v0, 16, w.v9, w.v10, 0, 0, 0, w.v11, w.v12, w.v13, w.v14, w.v15, 0, 0]"),
    # The shift row fetches a wide shift amount.
    ("Extraction", "[w.v0, 9, w.v24, w.v25, 0, 0, 0, w.v26, 0, 0, 0, w.v27, 0, 1]",
     "[w.v0, 9, w.v24, w.v25, 0, 0, 0, w.v26, w.v28, 0, 0, w.v27, 0, 1]"),
    # The immediate row writes its result to the register it reads.
    ("Extraction", "(1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v9, w.v20, w.v21, w.v22, w.v23])]",
     "(1, [w.v6, 3 + w.v7 + w.v8 * 65536, w.v10, w.v20, w.v21, w.v22, w.v23])]"),
    # The branch row fetches another branch opcode.
    ("Extraction", "[w.v24, 21, w.v3, w.v4,", "[w.v24, 26, w.v3, w.v4,"),
    # The branch row sends the delay slot as the address after it.
    ("Extraction", "w.v28 * 16777216, w.v30 +\n    w.v31 * 256 + w.v32 * 65536 + w.v33 * 16777216]",
     "w.v28 * 16777216, w.v25 +\n    w.v26 * 256 + w.v27 * 65536 + w.v28 * 16777216]"),
    # The branch row reads its first operand from the register of the second.
    ("Extraction", "(1, [w.v0, w.v18, w.v3, w.v10,", "(1, [w.v0, w.v18, w.v4, w.v10,"),
    # The branch row returns its first operand with two limbs exchanged.
    ("Extraction", "w.v3, w.v14, w.v15, w.v16, w.v17])]", "w.v3, w.v15, w.v14, w.v16, w.v17])]"),
    # The jump row sends the delay slot as its target.
    ("Extraction", "w.v40 +\n    w.v41 * 256 + w.v42 * 65536 + w.v43 * 16777216]",
     "w.v35 +\n    w.v36 * 256 + w.v37 * 65536 + w.v38 * 16777216]"),
    # The jump row writes the link to the register of its second operand.
    ("Extraction", "(1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v19,",
     "(1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v4, w.v19,"),
    # The load row fetches the opcode of another load.
    ("Extraction", "[w.v24, 35, w.v3, w.v4,", "[w.v24, 38, w.v3, w.v4,"),
    # The load row fetches its offset with two limbs exchanged.
    ("Extraction", "[w.v24, 31, w.v3, w.v4, 0, 0, 0, w.v5, w.v6,",
     "[w.v24, 31, w.v3, w.v4, 0, 0, 0, w.v6, w.v5,"),
    # The load row sends a program counter eight bytes ahead.
    ("Extraction", "[w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 4 + w.v25]",
     "[w.v0, 5 + w.v1 + w.v2 * 65536, w.v25, 8 + w.v25]"),
    # The load row returns a changed memory word.
    ("Extraction", "w.v29 * 16777216 - w.v30,\n     w.v34, w.v35, w.v36, w.v37]),",
     "w.v29 * 16777216 - w.v30,\n     w.v35, w.v34, w.v36, w.v37]),"),
    # The load row reads the word at the unaligned address.
    ("Extraction", "[(1, [w.v38, w.v39, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216 - "
     "w.v30, w.v34,", "[(1, [w.v38, w.v39, w.v26 + w.v27 * 256 + w.v28 * 65536 + w.v29 * 16777216, "
     "w.v34,"),
    # The load row reads its base from the destination register.
    ("Extraction", "w.v37]),\n   (1, [w.v0, w.v23, w.v4, w.v19,", "w.v37]),\n   (1, [w.v0, w.v23, w.v3, w.v19,"),
    # The store row writes the word at another address than it reads.
    ("Extraction", "w.v29 * 16777216 - w.v30,\n     w.v10, w.v11, w.v12, w.v13]),",
     "w.v29 * 16777216,\n     w.v10, w.v11, w.v12, w.v13]),"),
    # The store row writes the previous memory word back.
    ("Extraction", "w.v29 * 16777216 - w.v30,\n     w.v10, w.v11, w.v12, w.v13]),",
     "w.v29 * 16777216 - w.v30,\n     w.v34, w.v35, w.v36, w.v37]),"),
    # The multiply row fetches with the two register operands exchanged.
    ("Extraction", "[w.v0, 2, w.v47, w.v48, 0, 0, 0, w.v49, 0, 0, 0, w.v50, 0, 0]",
     "[w.v0, 2, w.v47, w.v49, 0, 0, 0, w.v48, 0, 0, 0, w.v50, 0, 0]"),
    # The MULT row leaves HI idle.
    ("Extraction", "(1, [w.v44, w.v59, w.v47, w.v51, w.v52, w.v53, w.v54]),\n"
     "   (w.v43, [w.v38, w.v39, 33, w.v30, w.v31, w.v32, w.v33])]\n\n"
     "/-- Memory tuples produced by the `Mul_is_mult` row",
     "(1, [w.v44, w.v59, w.v47, w.v51, w.v52, w.v53, w.v54]),\n"
     "   (0, [w.v38, w.v39, 33, w.v30, w.v31, w.v32, w.v33])]\n\n"
     "/-- Memory tuples produced by the `Mul_is_mult` row"),
    # The divide row writes its remainder to LO.
    ("Extraction", "(1, [w.v90, 4 + w.v91 + w.v92 * 65536, 33, w.v150, w.v151, w.v152, w.v153])]",
     "(1, [w.v90, 4 + w.v91 + w.v92 * 65536, 32, w.v150, w.v151, w.v152, w.v153])]"),
    # The divide row returns the previous value of HI.
    ("Extraction", "(1, [w.v90, 4 + w.v91 + w.v92 * 65536, 33, w.v150, w.v151, w.v152, w.v153])]",
     "(1, [w.v90, 4 + w.v91 + w.v92 * 65536, 33, w.v146, w.v147, w.v148, w.v149])]"),
    # The conditional move row fetches its two immediate flags exchanged.
    ("Extraction", "w.v19, w.v20, w.v21, w.v22, w.v23, w.v24, w.v25]",
     "w.v19, w.v20, w.v21, w.v22, w.v23, w.v25, w.v24]"),
    # The count row fetches the opcode of the other count.
    ("Extraction", "[w.v0, 19, w.v69, w.v70,", "[w.v0, 20, w.v69, w.v70,"),
    # The count row writes its result to the register it reads.
    ("Extraction", "(1, [w.v66, 3 + w.v67 + w.v68 * 65536, w.v69, w.v80, w.v81, w.v82, w.v83])]",
     "(1, [w.v66, 3 + w.v67 + w.v68 * 65536, w.v70, w.v80, w.v81, w.v82, w.v83])]"),
    # The bit-field row returns the previous value of its destination.
    ("Extraction", "def MiscInstrs_is_ext_memory_receives (w : Chips.MiscInstrs.MiscInstrs_is_ext.W) :\n"
     "    List (F × List F) :=\n"
     "  [(1 - w.v13, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v24, w.v25, w.v26, w.v27]),\n"
     "   (1 - w.v14, [w.v0, 1 + w.v1 + w.v2 * 65536, w.v8, w.v29, w.v30, w.v31, w.v32]),\n"
     "   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v19, w.v20, w.v21, w.v22])]",
     "def MiscInstrs_is_ext_memory_receives (w : Chips.MiscInstrs.MiscInstrs_is_ext.W) :\n"
     "    List (F × List F) :=\n"
     "  [(1 - w.v13, [w.v0, 2 + w.v1 + w.v2 * 65536, w.v4, w.v24, w.v25, w.v26, w.v27]),\n"
     "   (1 - w.v14, [w.v0, 1 + w.v1 + w.v2 * 65536, w.v8, w.v29, w.v30, w.v31, w.v32]),\n"
     "   (1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v15, w.v16, w.v17, w.v18])]"),
    # The accumulate row reads LO where it should read HI.
    ("Extraction", "(1, [w.v68, w.v69, 33, w.v60, w.v61, w.v62, w.v63])]",
     "(1, [w.v68, w.v69, 32, w.v60, w.v61, w.v62, w.v63])]"),
    # The sign extension row fetches its immediate with two limbs exchanged.
    ("Extraction", "[w.v34, 55, w.v3, w.v4, w.v5, w.v6, w.v7, w.v8, w.v9, w.v10, w.v11,",
     "[w.v34, 55, w.v3, w.v4, w.v5, w.v6, w.v7, w.v9, w.v8, w.v10, w.v11,"),
]
CLAIMS = [
    ("Rows", "RegisterStep p s s' Isa.Opc.ADD (AddSub_is_add_state_send w)",
     "RegisterStep p s s' Isa.Opc.SUB (AddSub_is_add_state_send w)"),
    ("Rows", "RegisterStep p s s' Isa.Opc.SRL (ShiftRight_is_srl_state_send w)",
     "RegisterStep p s s' Isa.Opc.SRL (ShiftRight_is_srl_state_receive w)"),
    ("Rows", "(lookup : Lt_is_slt_fetch w ∈ T)", "(lookup : Lt_is_sltu_fetch w ∈ T)"),
    ("Rows", "(regs : ∀ m ∈ Bitwise_is_xor_memory_sends w, Holds s m)",
     "(regs : ∀ m ∈ Bitwise_is_xor_memory_receives w, Holds s m)"),
    ("Rows", "ImmediateStep p s s' Isa.Opc.SLT (LtImm_is_slt_state_send w)",
     "ImmediateStep p s s' Isa.Opc.SLTU (LtImm_is_slt_state_send w)"),
    # The moves from and to LO and HI need the register indices 32 and 33.
    ("Immediate", "(Isa.toInternal i).opB < 34 ∧", "(Isa.toInternal i).opB < 32 ∧"),
    # A write to LO leaves HI unchanged.
    ("Model", "else if n = 33 then { s with hi := v } else s", "else { s with hi := v }"),
    # A table without padding rows needs no premise on the program counter.
    ("Register", "fetch_word ctx.table ctx.small lookup hpc ctx.start",
     "fetch_word ctx.table ctx.small lookup hpc (by decide)"),
    # The register-zero flag is the test of the destination index.
    ("Model", "[flag (i.opA == 0), flag i.immB, flag i.immC]",
     "[flag (i.opB == 0), flag i.immB, flag i.immC]"),
    # The table holds the operands in the order of the instruction.
    ("Model", "limbs i.opB ++ limbs i.opC ++", "limbs i.opC ++ limbs i.opB ++"),
    # The destination holds the new value.
    ("Model", "Encodes a (register s' rd)", "Encodes old (register s' rd)"),
    # The generated trace is a table only without the words on which the decoders differ.
    ("Program", "(regular : ∀ w ∈ p.words, ¬ Decode.Modulo w ∧ ¬ Decode.LinkBranch w) "
     "(height : ℕ) :\n    Table p", "(regular : ∀ w ∈ p.words, ¬ Decode.Modulo w) "
     "(height : ℕ) :\n    Table p"),
    # The generated trace starts at the base address of the program.
    ("Program", "Decode.preprocessed p.code.toNat is height", "Decode.preprocessed 0 is height"),
    # The delayed program counter advances by one instruction.
    ("Fetch", "(4 + x).val = (v + 4).toNat", "(4 + x).val = (v + 8).toNat"),
    # The branch target is computed from the address of the branch, so the delay slot must
    # follow it.
    ("Branch", "(seq : s.nextPc = s.pc + 4) {op : ℕ}", "(seq : s.nextPc = s.pc + 8) {op : ℕ}"),
    # BGEZ branches on a nonnegative operand.
    ("Branch", "else if op = Isa.Opc.BGEZ then !a.msb", "else if op = Isa.Opc.BGEZ then a.msb"),
    ("Branch", "BranchStep p s s' Isa.Opc.BNE (Branch_is_bne_state_send w)",
     "BranchStep p s s' Isa.Opc.BEQ (Branch_is_bne_state_send w)"),
    # J and JAL keep the region bits of the delay slot.
    ("Jump", "else if op = Isa.Opc.Jumpi then ((s.pc + 4) &&& 0xf0000000) ||| BitVec.ofNat 32 b",
     "else if op = Isa.Opc.Jumpi then BitVec.ofNat 32 b"),
    # The link register receives the address after the delay slot.
    ("Jump", "Isa.State.setReg { s with pc := s.nextPc, nextPc := jumpTarget op b s } rd (s.pc + 8)",
     "Isa.State.setReg { s with pc := s.nextPc, nextPc := jumpTarget op b s } rd (s.pc + 4)"),
    ("MemoryRows", "LoadStep p s s' Isa.Opc.LB (fun _ => True) (LoadNarrow_is_lb_state_send w)",
     "LoadStep p s s' Isa.Opc.LBU (fun _ => True) (LoadNarrow_is_lb_state_send w)"),
    # A half-word load needs an even address only.
    ("MemoryRows", "LoadStep p s s' Isa.Opc.LH (fun k => k % 2 = 0)",
     "LoadStep p s s' Isa.Opc.LH (· = 0)"),
    # The memory word comes from the tuples that the row consumes.
    ("MemoryRows", "(mem : ∀ m ∈ StoreWord_is_sw_memory_sends w, Stores s m)",
     "(mem : ∀ m ∈ StoreWord_is_sw_memory_receives w, Stores s m)"),
    # SC changes its source register.
    ("MemoryRows", "StoreStep p s s' Isa.Opc.SC (· = 0) true", "StoreStep p s s' Isa.Opc.SC (· = 0) false"),
    # The store row produces the new word.
    ("Memory", "Encodes new (s'.mem.readWord A) ∧ Encodes a (register s' rt)",
     "Encodes m (s'.mem.readWord A) ∧ Encodes a (register s' rt)"),
    # A store changes the bytes of the accessed word.
    ("Memory", "(∀ x : Isa.W, aligned x ≠ aligned (s.reg base + Isa.sext16 off) →\n"
     "      s'.mem.readByte x = s.mem.readByte x) ∧",
     "(∀ x : Isa.W, aligned x = aligned (s.reg base + Isa.sext16 off) →\n"
     "      s'.mem.readByte x = s.mem.readByte x) ∧"),
    # LWL shifts by three minus the byte offset.
    ("Memory", "(fun old x k => shiftIn old x (3 - k))", "(fun old x k => shiftIn old x k)"),
    # A word load reads the aligned word only at an aligned address.
    ("Memory", "theorem lw_form : LoadForm Isa.Opc.LW (· = 0)",
     "theorem lw_form : LoadForm Isa.Opc.LW (fun _ => True)"),
    # SC leaves one in its source register, and zero in register zero.
    ("Memory", "| true, z, a, _ => Encodes a (if z = 0 then 1 else 0)",
     "| true, z, a, _ => Encodes a (if z = 0 then 0 else 1)"),
    ("AluRows", "AluStep p s s' Isa.Opc.MULT true (Mul_is_mult_state_send w)",
     "AluStep p s s' Isa.Opc.MULTU true (Mul_is_mult_state_send w)"),
    # MUL leaves HI.
    ("AluRows", "AluStep p s s' Isa.Opc.MUL false", "AluStep p s s' Isa.Opc.MUL true"),
    # The registers come from the tuples that the row consumes.
    ("AluRows", "(regs : ∀ m ∈ MiscInstrs_is_madd_memory_sends w, Holds s m)",
     "(regs : ∀ m ∈ MiscInstrs_is_madd_memory_receives w, Holds s m)"),
    # The dividend is the second operand of the executor form.
    ("Alu", "AluForm Isa.Opc.DIV true false free always (fun b c _ _ => b.sdiv c)",
     "AluForm Isa.Opc.DIV true false free always (fun b c _ _ => c.sdiv b)"),
    # MOVN moves when the third operand is not zero.
    ("Alu", "(fun b c a _ => if c ≠ 0 then b else a)", "(fun b c a _ => if c = 0 then b else a)"),
    # Register zero stays zero.
    ("Alu", "register s' a = (if a = 0 then 0 else v) ∧", "register s' a = v ∧"),
    # A row that writes HI changes HI.
    ("Alu", "n ≠ a → (hi = true → n ≠ 33) → register s' n = register s n\n\n",
     "n ≠ a → register s' n = register s n\n\n"),
    # TEQ with equal operands traps.
    ("Alu", "(fun b _ a => a ≠ b) (fun _ _ a _ => a)", "always (fun _ _ a _ => a)"),
    # The row leaves the new value of the destination.
    ("Alu", "Encodes a (register s' j.opA) ∧ High s' hi high high'",
     "Encodes old (register s' j.opA) ∧ High s' hi high high'"),
    # The row leaves the new value of HI.
    ("Alu", "high' = [(1, sh :: t :: 33 :: new)] ∧ Encodes new (register s' 33)) ∧",
     "high' = [(1, sh :: t :: 33 :: new)] ∧ Encodes old (register s' 33)) ∧"),
    # The immediate of EXT holds the size above the position.
    ("Alu", "(fun b c _ _ => extField b (c.toNat / 32) (c.toNat % 32))",
     "(fun b c _ _ => extField b (c.toNat % 32) (c.toNat / 32))"),
    # The accumulator has HI as its high word.
    ("Alu", "(fun b c a h => (accumulator h a + Isa.mul64s b c).extractLsb' 0 32)",
     "(fun b c a h => (accumulator a h + Isa.mul64s b c).extractLsb' 0 32)"),
    # TEQ has a row.
    ("Coverage", "Isa.Opc.MSUBU, Isa.Opc.TEQ]", "Isa.Opc.MSUBU]"),
]
# Each module with the modules that import it, in build order.
MEMORY = ["Memory", "MemoryRows"]
ALU = ["Alu", "AluRows"]
LATER = [*MEMORY, *ALU, "Coverage"]
AFFECTED = {"Model": ["Model", "Fetch", "Register", "Immediate", "Rows", "Branch", "Jump", *LATER],
            "Fetch": ["Fetch", "Register", "Immediate", "Rows", "Branch", "Jump", *LATER],
            "Extraction": ["Extraction", "Rows", "Branch", "Jump", "MemoryRows", "AluRows"],
            "Register": ["Register", "Immediate", "Rows", "Branch", "Jump", *LATER],
            "Immediate": ["Immediate", "Rows", "Branch", "Jump", *LATER], "Rows": ["Rows"],
            "Branch": ["Branch", "Jump"], "Jump": ["Jump"], "Memory": MEMORY,
            "MemoryRows": ["MemoryRows"], "Alu": ALU, "AluRows": ["AluRows"],
            "Coverage": ["Coverage"],
            "Program": ["Program"]}


def compiles(stage, env, module):
    path = PROOFS / module
    return subprocess.run(["lean", "-o", f"{path}.olean", f"{path}.lean"], cwd=stage, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).returncode == 0


def rejected(stage, env, module, old, new):
    """Compile the changed module and the modules that import it. One of them must fail."""
    path = stage / PROOFS / f"{module}.lean"
    original = (HERE / f"{module}.lean").read_text()
    require(old in original, f"Missing text {old!r} in {module}")
    path.write_text(original.replace(old, new, 1))
    built, failed = [], None
    for name in AFFECTED[module]:
        if not compiles(stage, env, name):
            failed = name
            break
        built.append(name)
    path.write_text(original)
    for name in built:
        require(compiles(stage, env, name), f"Cannot restore {name}")
    return failed


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        stage = Path(directory)
        env, _ = build(stage, False)
        for module, old, new in INTERACTIONS + CLAIMS:
            failed = rejected(stage, env, module, old, new)
            require(failed, f"Accepted {new!r} in {module}")
            print(f"PASS {failed} rejects {new!r}", flush=True)
    print(f"PASS {len(INTERACTIONS)} changed interactions and {len(CLAIMS)} changed claims rejected")
