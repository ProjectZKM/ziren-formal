import Projects.BitVMNode.Circuits.Guest
import Projects.BitVMNode.Circuits.Thresholds
import Projects.BitVMNode.Circuits.Extracted
import Projects.BitVMNode.Circuits.CommitChain
import Projects.BitVMNode.Circuits.StateChain
import Projects.BitVMNode.Circuits.Watchtower
import Projects.BitVMNode.Circuits.Operator
open BitVM.Circuits
#print axioms Consensus.valid_genesis
#print axioms Target.checkHashValid_iff
#print axioms Target.bitsToTarget_eq
#print axioms Target.calculateWork_eq
#print axioms Target.calculateWork_deviation
#print axioms Target.compact_canonical
#print axioms Target.calculateNewDifficulty_eq
#print axioms HeaderChain.window_median
#print axioms HeaderChain.median_short
#print axioms HeaderChain.sound
#print axioms HeaderChain.accepted_valid
#print axioms HeaderChain.workSum_eq
#print axioms HeaderChain.reach_example
#print axioms HeaderChain.apply_rejects
#print axioms HeaderChain.median_deviation
#print axioms Merkle.verify_sound
#print axioms Merkle.verify_transaction
#print axioms Merkle.verify_node
#print axioms Mmr.build_tops
#print axioms Mmr.verifyProof_sound
#print axioms Spv.spv_sound
#print axioms Guest.main_commits
#print axioms Guest.certified_reach
#print axioms Guest.proof_sound
#print axioms Guest.example_certified
#print axioms Thresholds.tally_sound
#print axioms Thresholds.quorum_intersection
#print axioms Thresholds.multisig_sound
#print axioms Thresholds.claim_check
#print axioms Extracted.check_hash_valid_eq
#print axioms CommitChain.witness_true
#print axioms CommitChain.step_sound
#print axioms CommitChain.apply_sound
#print axioms CommitChain.proof_sound
#print axioms CommitChain.certified_lineage
#print axioms CommitChain.commitment_inj
#print axioms CommitChain.record_determined
#print axioms CommitChain.toy_strip
#print axioms CommitChain.example_accepted
#print axioms CommitChain.example_rejected
#print axioms StateChain.history_steps
#print axioms StateChain.step_sound
#print axioms StateChain.apply_sound
#print axioms StateChain.start_sound
#print axioms StateChain.proof_sound
#print axioms StateChain.certified_history
#print axioms StateChain.withdrawal_sound
#print axioms StateChain.toy_faithful
#print axioms StateChain.example_accepted
#print axioms StateChain.example_rejected
#print axioms Watchtower.base_sound
#print axioms Watchtower.watch_sound
#print axioms Watchtower.attested_bound
#print axioms Watchtower.attested_header
#print axioms Watchtower.attested_state
#print axioms Watchtower.attested_quorum
#print axioms Watchtower.Toy.example_accepted
#print axioms Watchtower.Toy.example_rejected
#print axioms Operator.challenge_sound
#print axioms Operator.propose_sound
#print axioms Operator.bitmap_iff
#print axioms Operator.answered_claim
#print axioms Operator.constant_inj
#print axioms Operator.example_accepted
#print axioms Operator.example_rejected
