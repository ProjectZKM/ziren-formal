# Lean proof status

Generated with `make status` from the Lean axiom audit and the pinned input manifest.
Run `make check` for source extraction and native tests. See [trust boundaries](TRUST.md).

## Inputs

|Project|Revision|Plonky3 revision|
|---|---|---|
|Plonky3/Plonky3-lean|[9ca9e91f2ec5](https://github.com/Plonky3/Plonky3-lean/tree/9ca9e91f2ec518fe9f6b02a6e829d028196a1065)|[Plonky3/Plonky3@24c27941fc2b](https://github.com/Plonky3/Plonky3/tree/24c27941fc2b9a498d6bfdac99838183bac16662)|
|ProjectZKM/Ziren|[72bd054ca8af](https://github.com/ProjectZKM/Ziren/tree/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e)|[ProjectZKM/Plonky3@5ccd557f5f1a](https://github.com/ProjectZKM/Plonky3/tree/5ccd557f5f1a21f5a4c4b0bad83da8729ba2f091)|
|ProjectZKM/ziren-metis|[c81d3a277b15](https://github.com/ProjectZKM/ziren-metis/tree/c81d3a277b15b63262e8b3759a43791074123791)|[ProjectZKM/Plonky3@5ccd557f5f1a](https://github.com/ProjectZKM/Plonky3/tree/5ccd557f5f1a21f5a4c4b0bad83da8729ba2f091)|
|GOATNetwork/bitcoin-stark-verifier|[82a7b505b668](https://github.com/GOATNetwork/bitcoin-stark-verifier/tree/82a7b505b668038704ef90ddca1bed2191863d14)|[Plonky3/Plonky3@ca4da2daa2e0](https://github.com/Plonky3/Plonky3/tree/ca4da2daa2e0dfdd31419af5c870813083398955)|
|GOATNetwork/bitvm-gc|[10083d4a63eb](https://github.com/GOATNetwork/bitvm-gc/tree/10083d4a63eb08a344dc40ee84bc11394b218a89)|—|
|GOATNetwork/bitvm-node|[06a5c0159df2](https://github.com/GOATNetwork/bitvm-node/tree/06a5c0159df2d94c66c72f1e8696365521c96aee)|[ProjectZKM/Plonky3@5ccd557f5f1a](https://github.com/ProjectZKM/Plonky3/tree/5ccd557f5f1a21f5a4c4b0bad83da8729ba2f091)|
|ProjectZKM/zkm-fleet|[479bc4b96d8f](https://github.com/ProjectZKM/zkm-fleet/tree/479bc4b96d8ff646265ea874faf026bc45c6baa0)|[ProjectZKM/Plonky3@5ccd557f5f1a](https://github.com/ProjectZKM/Plonky3/tree/5ccd557f5f1a21f5a4c4b0bad83da8729ba2f091)|
|GOATNetwork/bitvm-L2-contracts|[3fff0bc2aa2b](https://github.com/GOATNetwork/bitvm-L2-contracts/tree/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24)|—|

## Checked theorems

|Name|Claim in the Lean model|Axioms|
|---|---|---|
|`Formal.monty_correct`|On canonical Montgomery words the three P3 operators succeed, preserve canonicality and implement field arithmetic.|propext, Classical.choice, Quot.sound|
|`Formal.tape_correct`|On canonical u128 inputs the three Bitcoin tape operations succeed and return canonical field results.|propext, Classical.choice, Quot.sound|
|`Formal.tape_operands`|For valid wire origins the extracted live KoalaBear checks accept exactly canonical operands.|propext, Quot.sound|
|`Formal.tape_execution`|Under the gadget contract and valid initial registers, every accepted live KoalaBear trace preserves canonical results and agrees with decoded Plonky3 at each step.|propext, Classical.choice, Quot.sound|
|`Formal.zero_gates`|In every wire assignment satisfying the recorded zero test, the output is one exactly when all 97 inputs are zero.|propext, Classical.choice, Quot.sound|
|`Formal.canonical_gates`|In every wire assignment satisfying the recorded canonicality test, the output is one exactly when the 31-bit input is below the prime.|propext, Classical.choice, Quot.sound|
|`Formal.add_gates`|In every wire assignment satisfying the recorded adder with canonical operands, the output is their sum modulo the prime.|propext, Classical.choice, Quot.sound|
|`Formal.sub_gates`|In every wire assignment satisfying the recorded subtractor with canonical operands, the output is their difference modulo the prime.|propext, Classical.choice, Quot.sound|
|`Formal.mul_gates`|In every wire assignment satisfying the recorded multiplier, the output is the product of the two 31-bit operands modulo the prime.|propext, Classical.choice, Quot.sound|
|`Formal.gates_exist`|Evaluating a recorded arithmetic gadget on any two 31-bit operands gives a satisfying assignment that carries these operands.|propext, Classical.choice, Quot.sound|
|`Formal.gates_implement`|The evaluated recorded gates satisfy the arithmetic contract of tape_execution for Add, Sub and Mul.|propext, Classical.choice, Quot.sound|
|`Formal.gate_operands`|For valid wire origins the evaluated operand checks accept exactly canonical operands.|propext, Classical.choice, Quot.sound|
|`Formal.tape_gates`|With valid initial registers and all checks and results computed by the recorded gates, every accepted live KoalaBear trace preserves canonical results and agrees with decoded Plonky3 at each step.|propext, Classical.choice, Quot.sound|
|`Formal.builder_request`|In every assignment satisfying the emitted gates, the wire returned by the circuit builder carries the value of the requested gate, for constant, repeated and distinct operands.|propext|
|`Formal.builder_gadget`|A recorded gadget placed on any host wires satisfies all of its recorded gates through the wire map, although the builder folds some of them.|propext, Classical.choice, Quot.sound|
|`Formal.builder_evaluation`|A well-formed circuit has a satisfying assignment, and all satisfying assignments agree on its wires.|propext, Classical.choice, Quot.sound|
|`Formal.builder_arithmetic`|The emitted KoalaBear gadgets compute modular Add, Sub and Mul on any two groups of 31 host wires with canonical values.|propext, Classical.choice, Quot.sound|
|`Formal.output_conjunction`|Folding checks into the output wire gives a wire that is one exactly when it was one before and every check is one.|propext, Quot.sound|
|`Formal.tower_field`|The top level of the Wiedemann tower is a field with 2^128 elements, and the bits of a tape value determine its element bijectively.|propext, Classical.choice, Quot.sound|
|`Formal.tower_product`|In every assignment satisfying the recorded tower multiplier, the output is the product of its operands in GF(2^128).|propext, Classical.choice, Quot.sound|
|`Formal.tower_square`|In every assignment satisfying the recorded tower squaring gates, the output is the square of the operand.|propext, Classical.choice, Quot.sound|
|`Formal.tower_inverse`|The inversion circuit built from the recorded call chain returns the field inverse, and zero for zero.|propext, Classical.choice, Quot.sound|
|`Formal.blake3_circuit`|For a message of any length on existing wires, the hash circuit returns the wires of its Blake3 tree-mode digest.|propext, Classical.choice, Quot.sound|
|`Formal.blake3_vectors`|The Blake3 specification gives the published digests of the test inputs of 0, 1 and 1025 bytes.|propext, Classical.choice, Quot.sound|
|`Formal.tape_koalabear`|On canonical operands the value of a KoalaBear tape operation equals the result of the extracted Rust function KbOp::apply.|propext, Classical.choice, Quot.sound|
|`Formal.tape_operation`|For every operation except an input, on any wires carrying its operands, the emitted checks hold exactly when the operation succeeds and the defined wires then carry its results.|propext, Classical.choice, Quot.sound|
|`Formal.tape_liveness`|Omitting dead operations and unread inputs preserves whether a tape accepts.|propext, Classical.choice, Quot.sound|
|`Formal.tape_widths`|On an accepted run every input fits its inferred width, provided that both data operands of each selection forced to a byte hold one.|propext, Classical.choice, Quot.sound|
|`Formal.tape_translation`|For every well-formed tape and every satisfying assignment of its circuit, the output wire is one exactly when the tape accepts the values on the input wires.|propext, Classical.choice, Quot.sound|
|`Formal.tape_assignment`|Every input assignment of a well-formed tape extends to a satisfying assignment of its circuit.|propext, Classical.choice, Quot.sound|
|`Formal.tape_circuit`|The output wire, the gates and the numbering of the wires of a tape do not depend on the input values.|propext, Quot.sound|
|`Formal.tape_completeness`|The circuit accepts every accepted run in which both data operands of each selection forced to a byte hold one.|propext, Classical.choice, Quot.sound|
|`Formal.translator_cases`|On 32 recorded tapes the Lean translator and the pinned Rust translator emit circuits with the same number of rows, fingerprint and output wire.|propext|
|`Formal.arithmetic_agrees`|The tape and Montgomery operations preserve equality of the represented field elements.|propext, Classical.choice, Quot.sound|
|`Formal.range_correct`|The Metis projection writes exactly the four specified big-endian u64 fields in order.|propext, Classical.choice, Quot.sound|
|`Formal.key_agrees`|For any eight u32 words, the Ziren loop and specialized Metis copy sequence succeed and produce the same big-endian bytes.|propext, Classical.choice, Quot.sound|
|`Formal.canonical_agreement`|On canonical u32 inputs the widened tape operation and P3 construction, operation and decoding return the same integer below the prime.|propext, Classical.choice, Quot.sound|
|`Formal.builder_lowering`|Symbolic execution of scalar Builder instructions preserves all registers and ordered checks over KoalaBear.|propext, Classical.choice, Quot.sound|
|`Formal.complete_replay`|Executing the completion trace yields exactly the checks in the extracted completion predicate.|propext, Classical.choice, Quot.sound|
|`Formal.assert_complete_iff`|The extracted KoalaBear assertions hold exactly when the flag is zero or the flag is one and all completion boundary conditions hold.|propext, Classical.choice, Quot.sound|
|`Formal.caller_commit`|Normalize and Compose commit the checked row or its specified root projection. Both retain the exact flag passed to assert_complete.|propext, Classical.choice, Quot.sound|
|`Formal.root_complete_iff`|Given the same completion field, the local assertions and root guard hold exactly when the flag is one and the checked row satisfies Complete.|propext, Classical.choice, Quot.sound|
|`Formal.root_replay_iff`|For a linked consumer, successful completion replay and the root guard are equivalent to the specified projection, a committed flag of one and the complete checked boundary.|propext, Classical.choice, Quot.sound|
|`Formal.shrink_iff`|The extracted Shrink checks and commit agree with the mode-specific specification for any hash function and optional key root.|propext, Classical.choice, Quot.sound|
|`Formal.shrink_valid`|Shrink preserves completion and root statement inputs and commits a valid output digest in all four modes.|propext, Classical.choice, Quot.sound|
|`Formal.compose_shrink`|For a linked and binding reduce digest, successful Compose completion checks and Shrink checks imply equality of all 248 slots and a completed segment boundary.|propext, Classical.choice, Quot.sound|
|`Formal.compose_iff`|For every ordered list of child rows, the extracted Compose fold accepts exactly the specified segment transitions and output. Empty lists are rejected.|propext, Classical.choice, Quot.sound|
|`Formal.compress_shrink`|Under digest transport and instance binding, successful folding, completion checks and Shrink imply the original flag is one, the segment rules hold and Shrink reads the finalized row.|propext, Classical.choice, Quot.sound|
|`Formal.keys_iff`|For aligned paths and equal batch lengths, both verification modes check openings to the supplied root. Only the enabled mode requires equality with the expected key digests.|propext, Classical.choice, Quot.sound|
|`Formal.keys_open`|With key comparisons enabled and matching batch lengths, every expected key digest opens to the supplied root along its corresponding path.|propext, Classical.choice, Quot.sound|
|`Formal.hash_agrees`|For a single commitment root, the circuit and host verifier compute the same key hash.|propext, Quot.sound|
|`Formal.observations`|The observed child prefix matches the specified key, public values and main commitment order.|propext, Classical.choice, Quot.sound|
|`Formal.compress_program_iff`|At the shard interface, Compress accepts exactly the key checks, child checks, segment fold, completion conditions and reduce output.|propext, Classical.choice, Quot.sound|
|`Formal.shrink_program_iff`|Native Shrink, compact Shrink and ZK compression implement their respective output modes given the child verifier interface.|propext, Classical.choice, Quot.sound|
|`Formal.zk_shrink_iff`|The fixed-key ZK Shrink path checks the expected digest, invokes its verifier and uses the root digest mode.|propext, Classical.choice, Quot.sound|
|`Formal.linked_programs`|For aligned batches with key comparison enabled, digest transport and binding link Compress and Shrink through the same complete row and preserve the statement and output digest.|propext, Classical.choice, Quot.sound|
|`Formal.shard_iff`|A 31-bit decomposition with the 15 high bits constrained to zero exists exactly for field values with a 16-bit representation.|propext, Classical.choice, Quot.sound|
|`Formal.slack_iff`|The lookup slack decomposition admits a witness exactly for field values with a 21-bit representation.|propext, Classical.choice, Quot.sound|
|`Formal.compose_units`|If each child count is at most 2,080,768, an accepted Compose fold has the exact natural sum of the counts and respects the same bound.|propext, Classical.choice, Quot.sound|
|`Formal.sumcheck_iff`|Given sampled challenges, partial sumcheck accepts exactly the round equations, final evaluation and challenge point in the selected order.|propext, Quot.sound|
|`Formal.skip_domain`|For a primitive sixteenth root of unity, the sum of polynomial evaluations over its subgroup equals sixteen times the sum of coefficients at multiples of sixteen.|propext, Classical.choice, Quot.sound|
|`Formal.skip_iff`|The zerocheck skip verifier enforces the subgroup sum, remaining degree-four rounds, point order and final evaluation.|propext, Classical.choice, Quot.sound|
|`Formal.duplex_agrees`|For a shared permutation and any sequence of observations and samples, the recursion challenger and host model emit identical samples and have corresponding final states.|propext, Classical.choice, Quot.sound|
|`Formal.samples_total`|The recursion challenger returns one field element per sample request.|propext, Classical.choice, Quot.sound|
|`Formal.logup_layers`|For supplied challenges, LogUp-GKR layers accept exactly the rational addition gates weighted by the equality polynomial, reversed partial sumchecks and interpolated successor states.|propext, Quot.sound|
|`Formal.logup_dimension`|An accepted LogUp-GKR stack increases the point dimension by exactly the number of layers.|propext, Quot.sound|
|`Formal.mle_eq`|The dense multilinear evaluation loop computes the dot product with the Boolean hypercube basis in least-significant-bit-first order.|propext, Quot.sound|
|`Formal.logup_table`|The LogUp output checks and layers implement the table shape, nonzero denominators, local and global balances and reduction from both multilinear evaluations.|propext, Classical.choice, Quot.sound|
|`Formal.degree_mask`|On equal-length Boolean words, the padding mask is the indicator of lexicographic greater-than-or-equal with the most significant bit first.|propext, Classical.choice, Quot.sound|
|`Formal.ordinary_logup`|Given challenges and ordered evaluations on real and padding rows, ordinary recursive LogUp implements the balances, GKR reduction and signed, padded leaf equations.|propext, Classical.choice, Quot.sound|
|`Formal.recursive_balance`|The ordinary recursive LogUp interface forces all interactions to be local and their table balance to be zero.|propext, Classical.choice, Quot.sound|
|`Formal.skip_weights`|For a primitive sixteenth root, the circuit guard excludes every interpolation pole and its weights equal the polynomial weights.|propext, Classical.choice, Quot.sound|
|`Formal.skip_cardinal`|If 16 is nonzero, the polynomial weights on the sixteen subgroup nodes form the identity matrix.|propext, Classical.choice, Quot.sound|
|`Formal.skip_sharp`|The low-coordinate equality calculation is the dense multilinear evaluation in least-significant-bit-first order.|propext, Quot.sound|
|`Formal.skip_boundary`|The low Boolean digit selects the exact suffix weight in the padding correction at the boundary block.|propext, Classical.choice, Quot.sound|
|`Formal.zerocheck_shape`|The ordinary chip checks enforce both local widths, the degree length, Boolean bits and zero lower bits when the high bit is set.|propext, Classical.choice, Quot.sound|
|`Formal.opening_batch`|The opening accumulator computes the coefficient expansion starting at the first power of the batching challenge.|propext, Quot.sound|
|`Formal.ordinary_zerocheck`|For supplied AIR evaluations, openings, challenges and optional binding, ordinary zerocheck implements the skipped sumcheck and both batched equations.|propext, Classical.choice, Quot.sound|
|`Formal.ordinary_shard`|For aligned ordinary shards, the two arithmetic verifiers share the LogUp row and chip degrees, and PCS receives the zerocheck point and ordered local openings.|propext, Classical.choice, Quot.sound|
|`Formal.checked_programs`|With transcript, AIR and PCS interfaces, aligned key batches, digest transport and binding, the linked programs enforce both shard equations, root completion and statement preservation.|propext, Classical.choice, Quot.sound|
|`Formal.row_height`|For a cube smaller than the KoalaBear modulus, the row guard accepts exactly the counts from zero to the full cube size inclusive.|propext, Classical.choice, Quot.sound|
|`Formal.even_padding`|When the cube size plus one fits, the height and split checks enforce bounded nonincreasing padding heights with total spread at most one.|propext, Classical.choice, Quot.sound|
|`Formal.padded_columns`|Right-to-left insertion equals per-round zero padding and the final vector has the next power-of-two length.|propext, Classical.choice, Quot.sound|
|`Formal.jagged_reduction`|For aligned column rounds and supplied prefix and stacked interfaces, the unmasked reduction enforces both sumchecks in their respective orders and the final product.|propext, Quot.sound|
|`Formal.jagged_areas`|For aligned jagged rounds the scan checks every column offset, each round area in the field and the final MSB-first prefix.|propext, Classical.choice, Quot.sound|
|`Formal.round_area_nat`|A round area equation gives equality of the integer areas if both are below the KoalaBear modulus.|propext, Classical.choice, Quot.sound|
|`Formal.round_binding`|The inner geometry checks enforce equal commitment counts and the exact encoded digest equation for every nonempty column round.|propext, Classical.choice, Quot.sound|
|`Formal.committed_areas`|For a shared layout, the commitment checks and the area scan enforce the geometry equations, prefix offsets and per-round field areas.|propext, Classical.choice, Quot.sound|
|`Formal.compress_prefix`|With linked accumulators the Compress prefix chip checks Boolean inputs, computes their equality polynomial and returns the first half as an MSB-first offset.|propext, Classical.choice, Quot.sound|
|`Formal.shrink_prefix`|With matching dimensions and nonzero scale factors, the Shrink ratio computation equals the weighted sum of equality polynomials.|propext, Classical.choice, Quot.sound|
|`Formal.branch_transition`|All 64 compiled table entries implement the carry and comparison transition on the row, index and two prefix bits.|propext, Quot.sound|
|`Formal.branch_evaluation`|For a primitive sixteenth root and an off-domain row coordinate, the jagged branching program evaluates the weighted sum over the 16 low-digit paths.|propext, Classical.choice, Quot.sound|
|`Formal.weighted_prefixes`|For aligned windows and ordered chunks the two prefix computations agree with the multilinear polynomial, given regular denominators in Shrink.|propext, Classical.choice, Quot.sound|
|`Formal.jagged_inner`|The jagged reduction checks both sumchecks, the prefix and branch product, and the off-domain guard, with a parameterized stacked opening.|propext, Classical.choice, Quot.sound|
|`Formal.stack_capacity`|The exact number of extra samples yields a full stack point and enough batch coordinates for every stripe.|propext, Classical.choice, Quot.sound|
|`Formal.stacked_opening`|The stacked verifier checks the zero-padded stripe polynomial against the adjusted claim and forwards the original commitments and batches to the underlying verifier.|propext, Classical.choice, Quot.sound|
|`Formal.opening_shard`|On supported inputs the ordinary shard equations use one opening witness from zerocheck through the stacked PCS batch call.|propext, Classical.choice, Quot.sound|
|`Formal.jagged_programs`|For aligned ordinary shards the Compress and Shrink program theorem includes geometry binding, heights, areas, both sumchecks and the stacked opening through the WHIR interface.|propext, Classical.choice, Quot.sound|
|`Formal.whir_batch`|The iterative WHIR batch accumulator evaluates a coefficient expansion at successive powers from the indicated exponent.|propext, Quot.sound|
|`Formal.whir_messages`|Every WHIR folding step checks the sum at zero and one and updates the claim at its supplied challenge.|propext, Quot.sound|
|`Formal.whir_terminal`|The closing equality sums the Lagrange and monomial contributions with the specified slice of the folding challenges.|propext, Quot.sound|
|`Formal.ordered_tree`|Given Core and Normalize refinement, a certified Compress tree of any bounded depth preserves the ordered walk of its fragments.|propext, Classical.choice, Quot.sound|
|`Formal.linked_tree`|Linking such a tree to Shrink with digest binding preserves root words, establishes completion and satisfies the replay checks.|propext, Classical.choice, Quot.sound|
|`Formal.jagged_tree`|The linked tree statement holds with ordinary shard and opening checks under the stated interfaces.|propext, Classical.choice, Quot.sound|
|`Formal.normalize_endpoints`|The projected Normalize commit has the specified Core entry and exit coordinates.|propext, Classical.choice, Quot.sound|
|`Formal.normalize_execution`|The Normalize projection determines the execution flag and execution shard coordinates.|propext, Classical.choice, Quot.sound|
|`Formal.normalize_adjacent`|Adjacent projected rows join the specified Core endpoints.|propext, Classical.choice, Quot.sound|
|`Formal.normalize_pair`|Two composed Normalize rows have continuous PCs and consecutive shard numbers in natural arithmetic.|propext, Classical.choice, Quot.sound|
|`Formal.normalize_refines`|Normalize projections instantiate the frontend relation for a supplied Core validity predicate.|propext, Classical.choice, Quot.sound|
|`Formal.normalize_count`|A complete certified tree of projected leaves ends at shard one plus the number of fragments.|propext, Classical.choice, Quot.sound|
|`Formal.normalized_root`|The linked Shrink root preserves a nonempty ordered walk and the compressed end shard equals one plus the leaf count.|propext, Classical.choice, Quot.sound|
|`Formal.bitvm_competitors`|Take1 and Take2 have exactly the specified direct rivals in the extracted graph. Single-spend histories exclude co-confirmation with each rival.|propext, Classical.choice, Quot.sound|
|`Formal.bitvm_delays`|Every accepted BitVM configuration satisfies the window policy and all eight CSV delays lie in the block range 1 through 65535.|propext, Classical.choice, Quot.sound|
|`Formal.bitvm_take2`|Given a confirmed spend of connector D within either response budget, single-spend and CSV enforcement preclude Take2 in the same history.|propext, Classical.choice, Quot.sound|
|`Formal.settlement_boundary`|A successful projected Take2 settlement with matching posted data binds the SPV identifier and the four symbolic outpoints.|propext|
|`Formal.settlement_excludes`|Assuming verified inclusion and a single-spend history, successful Take2 settlement excludes its direct competitors.|propext, Classical.choice, Quot.sound|
|`Formal.settlement_timing`|Under CSV and confirmation assumptions, a timely confirmed spend of D excludes successful Take2 settlement.|propext, Classical.choice, Quot.sound|
|`Formal.bitvm_take1_lock`|For accepted configurations BIP68 delays Take1 after Kickoff by exactly the extracted connector A accessor, which covers one action window. The other four inputs carry no lock.|propext, Classical.choice, Quot.sound|
|`Formal.bitvm_take1`|Given a confirmed spend of any Take1 input before the connector A delay ends, single-spend and BIP68 enforcement preclude Take1 in the same history.|propext, Classical.choice, Quot.sound|
|`Formal.bitvm_take1_response`|A competing spend confirmed within the reaction and inclusion budget after Kickoff precludes Take1, for every accepted configuration of a network with a safety block and for every shipped default.|propext, Classical.choice, Quot.sound|
|`Formal.bitvm_take1_regtest`|Regtest alone has no safety block. Its default exceeds the response budget, and its smallest accepted delay admits Take1 at the height of the last response.|propext, Classical.choice, Quot.sound|
|`Formal.bitvm_take1_margin`|The Bitcoin and Signet defaults leave 126 and 3 blocks beyond the full action window including safety, Regtest leaves one and the Testnet defaults equal the window.|propext|
|`Formal.happy_boundary`|A successful projected Take1 settlement with matching posted data binds the SPV identifier and the five symbolic outpoints and writes Claimed and Complete.|propext|
|`Formal.happy_excludes`|Assuming verified inclusion and a single-spend history, successful Take1 settlement excludes its direct competitors.|propext, Classical.choice, Quot.sound|
|`Formal.happy_timing`|Under BIP68 and confirmation assumptions, a competing spend confirmed before the connector A delay ends excludes successful Take1 settlement.|propext, Classical.choice, Quot.sound|
|`Formal.settlement_exclusive`|Under the chain and correspondence premises for one single-spend history, a posted graph cannot settle through both the happy and the unhappy path.|propext, Classical.choice, Quot.sound|
|`Formal.disprove_boundary`|A successful projected disprove call names, for each of the six types, the outpoint or posted identifier of its dispute transaction and writes only Disproved.|propext, Quot.sound|
|`Formal.disprove_roles`|The outpoints checked for each dispute type are inputs of the graph's own dispute transactions. The two guardian types are checked alike.|propext|
|`Formal.disprove_excludes`|Assuming verified inclusion, single spending and confirmed parents, a successful disprove call of any type leaves neither Take1 nor Take2 of its graph on the ledger.|propext, Classical.choice, Quot.sound|
|`Formal.disprove_challenged`|A supplied challenge excludes Take1 without the premise on confirmed parents, given distinct Kickoff and peg-in identifiers.|propext, Quot.sound|
|`Formal.disprove_exclusive`|Under the premises of the Take claims for the same ledger, a disproved graph settles through neither the happy nor the unhappy path.|propext, Classical.choice, Quot.sound|
|`Formal.disprove_needs_parents`|Single spending alone admits Take1 next to a pubin disprove, a nack or a commit timeout, so the premise on confirmed parents is needed.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_paid_once`|Over arbitrary call sequences a peg-in instance is settled at most once across all of its graphs, and never more often than its pegBTC was burned.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_exclusive_lock`|A withdrawal in progress keeps its instance Locked on the posted peg-in, and no second graph of that instance is in progress.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_shared_pegin`|If a transaction identifier determines the parsed instance, two graphs posted for one Bitcoin peg-in are never both settled.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_stable`|Every successful call preserves the Disproved status and posted graph data.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_disprove_state`|A successful disprove call changes the status of its own withdrawal only. Peg-in records and other withdrawals are unchanged.|propext, Quot.sound|
|`Formal.gateway_one_outcome`|Under the ledger premises each withdrawal has at most one final outcome among Take1, Take2 and Disproved over arbitrary call sequences.|propext, Classical.choice, Quot.sound|
|`Formal.shared_pegin_ledger`|On a single-spend ledger at most one Take among all graphs of one peg-in confirms, for projections of any sizes.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_needs_ledger`|Contract storage alone admits a dispute after a completed withdrawal, so the single outcome depends on the ledger premises.|propext, Quot.sound|
|`Formal.fleet_allocation`|A successful fresh or replacement claim has the requested share and distinct eligible devices in capacity order.|propext, Quot.sound|
|`Formal.fleet_exclusive`|Serialized claim requests preserve ledger validity and exclusive GPU ownership.|propext, Quot.sound|
|`Formal.fleet_confirmation`|Within a lease, releasing a device or quota requires confirmation for that resource in the trace.|propext, Classical.choice, Quot.sound|
|`Formal.fleet_launch`|A fresh batch launch requires storage and satisfaction of the namespace and tag budgets in the observed iteration order.|propext, Classical.choice, Quot.sound|
|`Formal.fleet_report`|Matching the effective job state and held bit relates the lease release guard to quota reconciliation.|propext, Classical.choice, Quot.sound|
|`Formal.fleet_preemption`|A prefix of any reordering of the eligible pool selects only qualifying same-node candidates.|propext, Classical.choice, Quot.sound|
|`Formal.fleet_retry`|The retry decision consumes one eligible budget and preserves the other under the projected attempt and state.|propext, Classical.choice, Quot.sound|
|`Formal.whir_leaf`|WHIR queries authenticate the initial row-major leaves or the single folded extension leaf against the indexed roots.|propext, Classical.choice, Quot.sound|
|`Formal.whir_answer`|Batching initial stripes by consecutive powers and folding at the round challenges gives the query answer for either leaf source.|propext, Classical.choice, Quot.sound|
|`Formal.whir_query`|Final WHIR queries compare the folded leaf with the monomial expansion at successive squares of the LSB-indexed generator power.|propext, Quot.sound|
|`Formal.whir_queries`|A flat opening buffer is consumed exactly in sampled-index order. Each authenticated answer uses its own index and is compared with the revealed polynomial in the last round.|propext, Classical.choice, Quot.sound|
|`Formal.whir_mix`|Both WHIR contribution loops use consecutive powers of one round challenge, with Lagrange terms before monomial terms.|propext, Quot.sound|
|`Formal.whir_batch_checks`|The composed batch checks agree with the message, query and terminal equations for an arbitrary number of rounds with a supplied transcript.|propext, Classical.choice, Quot.sound|
|`Formal.whir_programs`|With linked digests and the stated transcript and AIR interfaces, ordinary Compress and Shrink enforce the WHIR equations and preserve the completed root statement.|propext, Classical.choice, Quot.sound|
|`Formal.whir_event_order`|The extracted WHIR event order agrees with the prescribed batch, folding, query and final phases for the supplied schedule.|propext, Quot.sound|
|`Formal.whir_transcript`|For aligned grinding inputs and an admissible initial buffer, circuit replay checks the same scalar outputs and final state as the host duplex for every folding message.|propext, Classical.choice, Quot.sound|
|`Formal.whir_transcript_openings`|The recursive opening check uses a single schedule for both the host transcript and the WHIR equations under the supplied proof and configuration relation.|propext, Classical.choice, Quot.sound|
|`Formal.whir_witness_count`|For aligned round configurations the indexed WHIR read succeeds exactly when the flat array covers every message and every nonterminal query phase.|propext, Classical.choice, Quot.sound|
|`Formal.whir_witness_order`|The extracted cursor gives the same work values and widths as consuming the required witness prefix in event order.|propext, Quot.sound|
|`Formal.whir_witness_openings`|Checking openings with indexed folding witnesses agrees with host replay on the same proof prefix under the supplied context.|propext, Classical.choice, Quot.sound|
|`Formal.whir_caller_load`|Walking the configured rounds with the extracted sizes, domains and proof indices reads the same schedule and grinding inputs as the index-based specification.|propext, Classical.choice, Quot.sound|
|`Formal.whir_caller_shape`|Every loaded schedule has the stack dimension, and each query index has exactly the bit length of the domain used in its round equation.|propext, Classical.choice, Quot.sound|
|`Formal.whir_caller_openings`|For a configuration determined by the stack height and one supplied proof per opening, the recursive check agrees with host replay and the WHIR equations. The entry state follows from the preceding requests.|propext, Classical.choice, Quot.sound|
|`Formal.whir_caller_programs`|Under the interfaces of the WHIR program theorem, Compress and Shrink can take every schedule from their own configurations and proofs.|propext, Classical.choice, Quot.sound|
|`Formal.whir_caller_unique`|For an injective extension encoding of fixed length, the configuration, proof, evaluations and entry state determine all challenges, query indices and the exit state.|propext, Classical.choice, Quot.sound|
|`Formal.canonical_bits`|The 31-bit decomposition with the top-seven guard has exactly one solution, the binary digits of the canonical KoalaBear representative.|propext, Classical.choice, Quot.sound|
|`Formal.challenger_helpers`|Replaying the challenger helpers with hinted limbs and bits agrees with the scalar transcript requests for every event sequence and every five-element basis.|propext, Classical.choice, Quot.sound|
|`Formal.quintic_encoding`|The extension by X^5 + X^2 - 1 has the powers of its root as basis, and the coordinates of a stored coefficient list are that list in ascending order.|propext, Classical.choice, Quot.sound|
|`Formal.whir_encoded_openings`|With the coordinate encoding, the WHIR opening check replayed through the challenger helpers agrees with host replay for the configured schedule.|propext, Classical.choice, Quot.sound|
|`Formal.whir_encoded_unique`|With the coordinate encoding, configuration, proof, evaluations and entry state determine the schedule and exit state without a separate injectivity premise.|propext, Classical.choice, Quot.sound|
|`Formal.child_order`|For every child, the extracted order of challenger calls in the shard verifier equals the specified transcript from its key to the samples before WHIR.|propext, Classical.choice, Quot.sound|
|`Formal.child_transcript`|Running the challenger helpers over a child's steps from a new challenger reaches a state exactly when the host duplex reaches it with the same samples.|propext, Classical.choice, Quot.sound|
|`Formal.child_unique`|Two transcripts with the same prover data and shape have the same samples and leave the challenger in the same state.|propext, Classical.choice, Quot.sound|
|`Formal.child_openings`|The WHIR check of a child starts from the challenger state that this child's own data produced, and agrees with host replay and the WHIR equations.|propext, Classical.choice, Quot.sound|
|`Formal.child_programs`|Compress and Shrink check every child against one transcript whose challenges are the values used in its LogUp, zerocheck and jagged equations and whose final state starts its WHIR check.|propext, Classical.choice, Quot.sound|
|`Formal.whir_stream_read`|Completeness: a reader that knows only the proof shape recovers the mirrored WHIR proof from the words written by the host and leaves all following words. Hinted words are not constrained by the read itself.|propext, Classical.choice, Quot.sound|
|`Formal.whir_stream_children`|Completeness: reading several mirrored proofs from consecutive segments returns them in order.|propext, Classical.choice, Quot.sound|
|`Formal.whir_stream_lift`|The host conversion succeeds exactly on degree-two messages, single-root caps and later leaves of whole extension values, and its result mirrors each field, root, path and limb of the host proof.|propext, Classical.choice, Quot.sound|
|`Formal.whir_stream_openings`|For an honestly written stream, the recursive opening check over the proof that was read agrees with the WHIR equations over the mirrored host proof.|propext, Classical.choice, Quot.sound|
|`Formal.whir_acfy24_shape`|A WHIR schedule loaded by Compress or Shrink has the shape computed from its configuration, which meets the index and bit conditions of ArkLib ACFY24 parameters and sizes every index and OOD point as ArkLib does. Soundness is not proved.|propext, Classical.choice, Quot.sound|
|`Formal.koalabear_quintic_two_adicity`|The multiplicative group of the KoalaBear quintic extension has 2-adic valuation 24.|propext|
|`Formal.sumcheck_sound`|For uniform challenges and any prover whose round message has at most d+1 coefficients and ignores its own challenge, a wrong claimed sum passes the round equations on at most (n+1)*d*|F|^n of the |F|^(n+1) challenge vectors.|propext, Classical.choice, Quot.sound|
|`Formal.sumcheck_quintic_sound`|Over a field of KoalaBear^5 elements with at most 32 rounds of three coefficients, a wrong claimed sum passes on less than a 2^-148 fraction of challenge vectors.|propext, Classical.choice, Quot.sound|
|`Formal.stacked_sound`|If the honest stacked check is V times the product of (1 - e) over the k extra coordinates, a false value passes for at most k*|F|^(k-1) of the extra vectors.|propext, Classical.choice, Quot.sound|
|`Formal.stacked_deterministic`|With no extra coordinates the stacked check accepts only the true value.|propext, Classical.choice, Quot.sound|
|`Formal.multilinear_agree`|Two distinct polynomials of degree at most one in each of m variables agree on at most m*|F|^(m-1) points.|propext, Classical.choice, Quot.sound|
|`Formal.ood_collision`|For L distinct multilinear candidates and s uniform multilinear OOD samples, some pair agrees on every sample for at most choose(L,2)*(m*|F|^(m-1))^s sample vectors.|propext, Classical.choice, Quot.sound|
|`Formal.ood_collision_quintic_sound`|Over a field of KoalaBear^5 elements with at most 32 variables, the OOD collision count is at most choose(L,2)*|F|^(m*s)/2^(149*s).|propext, Classical.choice, Quot.sound|
|`Formal.lambda_batching`|If the claimed stripe values differ from the true ones, their lambda-power batches agree for at most (number of stripes - 1) values of lambda. The proximity-gap step is not covered.|propext, Classical.choice, Quot.sound|
|`Formal.machine_row`|Every satisfying row of the nine recursion chips performs its instructions on the values it sends and receives, and contributes exactly their accesses to the memory argument.|propext, Classical.choice, Quot.sound|
|`Formal.machine_memory`|Satisfying rows with a balanced memory argument execute every instruction on one memory if each address has one writer and there are fewer reads than the field characteristic.|propext, Classical.choice, Quot.sound|
|`Formal.machine_exact`|For fixed columns with exact read counts and one writer per address, satisfying balanced rows exist if and only if the program holds on some memory.|propext, Classical.choice, Quot.sound|
|`Formal.machine_example`|A program with an entry in all nine chips of the compress machine satisfies every premise of the memory theorem and has satisfying rows.|propext, Classical.choice, Quot.sound|
|`Formal.machine_chips`|The compress machine contains all nine chips. The shrink machine omits the limb and prefix-sum chips.|propext|
|`Formal.machine_arithmetic`|Arithmetic instructions relate the values stored at their addresses, in the base field and in the extension by X^5 + X^2 - 1. A quotient of zero by zero and the quotient of an unread plain division are free.|propext, Classical.choice, Quot.sound|
|`Formal.machine_assertions`|The compiled equality, zero and inequality assertions compare the stored values, although nothing reads their quotient.|propext, Classical.choice, Quot.sound|
|`Formal.machine_limbs`|The compiled limb instruction enforces the reconstruction equation with unique limbs. The hinted form used outside the compress machine imposes no constraint.|propext, Classical.choice, Quot.sound|
|`Formal.machine_absorb`|Observing an extension value through the compiled limb instruction is the absorb transition of the challenger model.|propext, Classical.choice, Quot.sound|
|`Formal.machine_prefix`|Prefix-sum rows chained through memory check Boolean inputs, compute their equality polynomial and store the first half as an MSB-first integer.|propext, Classical.choice, Quot.sound|
|`Formal.machine_hash`|Every satisfying row of the hash chip outputs the specified width-16 permutation of its input, and every input has a satisfying row.|propext, Classical.choice, Quot.sound|
|`Formal.machine_hash_sample`|The specified permutation returns the output of the host transcript permutation on one sampled input.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_pow`|The header-chain proof-of-work comparison accepts exactly hashes at most the target, and canonical bits decode as in Bitcoin Core.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_retarget`|On mainnet and signet the modelled retarget equals CalculateNextWorkRequired for canonical bits within the limit and returns canonical bits within the limit.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_work`|The modelled per-block work equals GetBlockProof for even positive targets.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_header_chain`|After successful apply_blocks calls from the genesis state on mainnet or signet, every header links, has the required bits, meets its target and passed the padded median rule, and the state holds the tip, height, work sum and block-hash MMR.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_header_valid`|An accepted chain with valid first eleven blocks and non-zero targets satisfies the specified Bitcoin Core header rules.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_merkle`|A verified Merkle path ends at a tree node at the level given by its length, unless the double hash collides or a transaction id is the hash of 64 bytes.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_mmr`|A leaf verified against an append-built MMR is the leaf at the proof's index, unless SHA-256 collides.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_spv`|SPV verification against a reached state returns the height of a chain block whose Merkle root the transaction path verified against, unless a hash collides.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_recursion`|Under the stated proof-system assumption, an accepted header-chain proof with the initial program history holds a state reached from the genesis header, unless SHA-256 collides.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_quorum`|The modelled voting-power tally accepts only distinct votes holding more than two thirds of the power, and two such sets overlap in more than a third.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_multisig`|The modelled publisher check passes only if threshold distinct keys each verified a supplied signature.|propext, Quot.sound|
|`Formal.circuit_extracted`|The Hax extraction of check_hash_valid returns exactly when the reviewed model accepts and panics otherwise.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_commit_chain`|Under the stated proof-system assumption, an accepted commit-chain proof holds the summary of the latest record of a lineage of well-formed commitments from its genesis, each spending its predecessor's connector with signatures verified for a threshold of the predecessor's publisher keys.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_commit_binding`|Two well-formed commitment records with the same transaction agree on the validator-set hash, EVM genesis, roots, program ids and publisher script, unless SHA-256 collides.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_state_chain`|Under the stated proof-system and executor assumptions, an accepted state-chain proof with the initial program history holds the summary of a parent-linked history of valid EVM blocks from its genesis block, unless SHA-256 collides or two headers share a hash.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_withdrawal`|A leaf verified against the accumulator of a summarized history is a withdrawal whose Gateway status slot held Processing in the post-state of a block of that history, unless SHA-256 collides.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_watchtower`|Under the proof-system assumption for the pinned commit-chain program, an accepted watchtower run commits the work, commitment height and genesis of an attested claim.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_claim_header`|For the authorized header program with the initial history, the header state behind an attested claim was reached from the genesis header and the commitment verified against the Merkle root of the block at the claimed height, unless a hash collides.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_claim_state`|For the authorized state program with the initial history, the state output behind an attested claim summarizes a history of valid EVM blocks, unless SHA-256 collides or two headers share a hash.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_claim_bound`|The commitment of an attested claim binds the EVM genesis of the state proof and the program histories of both proofs, unless SHA-256 collides.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_claim_quorum`|Under the stated reading of the tendermint check, distinct valid votes of more than two thirds of the power of a set with the committed sequencer-set hash cover the consensus block of the state tip.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_operator`|Under the proof-system assumption for the pinned commit-chain program, an accepted operator run has an attested claim for its genesis, commits that chain's tip, the constant and the bitmap, verified its withdrawal leaf and answered exactly the challenges the bitmap names.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_operator_claim`|An answered challenge carrying an accepted proof of the authorized watchtower program for the operator's graph has an attested claim, and for the operator's genesis that claim has at most the operator's work and commitment height.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_operator_constant`|Equal operator constants commit to the same graph id, genesis, Gateway, challenge-init transaction id and watchtower keys, unless SHA-256 collides.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_inclusion_premise`|For the guest programs the inclusion premise of the settlement claims holds: an id accepted against a reached header state has a Merkle path to the root of a block of the consumed chain, unless a hash collides.|propext, Classical.choice, Quot.sound|
|`Formal.circuit_operator_withdrawal`|Under the stated assumptions, behind an accepted operator proof the Gateway and graph of the constant have the status Processing in the post-state of a block of the EVM history that the attested state output summarizes, unless a hash collides.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_spv_premise`|For the Gateway the inclusion premise of the settlement claims holds: an id that its Solidity inclusion check accepts has a Merkle path to the root of a header of the chain that the block-hash oracle tracks, unless SHA-256 collides.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_spv_node`|An id the Gateway accepts against a reported header is a node of the block's Merkle tree exactly as many levels below the root as the proof is long, or a transaction id of the block is the hash of 64 bytes, or SHA-256 collides.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_spv_transaction`|With a proof as long as the tree is deep, an id the Gateway accepts is a transaction id of the block, unless SHA-256 collides. The length is a hypothesis.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_spv_index`|The Gateway's Merkle check reads one bit of the index per proof element and ignores the higher bits.|propext, Quot.sound|
|`Formal.gateway_input_vector`|Two byte strings that the Gateway's parser accepts as whole input vectors and that begin the same longer string are equal and give the same outpoints.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_parsed_premise`|On a ledger of serialized transactions that names every final id, the outpoints the Gateway parses from a supplied transaction with a final id are the inputs of the ledger entry with that id, unless SHA-256 collides.|propext, Classical.choice, Quot.sound|
|`Formal.gateway_spv_disprove`|For the Gateway's own verifier and parser a successful disprove call leaves neither Take of its graph on the ledger, without the premises on inclusion and parsing, unless SHA-256 collides.|propext, Classical.choice, Quot.sound|
|`Formal.assert_pubin_leaf`|The pubin-disprove leaf of Connector D accepts exactly a signed guest public input and a signed assertion that disagree on the constant, on the commitment x_d, or on a watchtower whose acknowledgement a supplied preimage opens while its bit is clear.|propext, Classical.choice, Quot.sound|
|`Formal.assert_labels`|The labels a verifier connector accepts are the labels of the bits of the signed assertion.|propext, Quot.sound|
|`Formal.operator_undisputed`|With honest challengers, a sound garbled-circuit verifier and the relative locks of Take2, an assertion whose Take2 confirms extends to an accepted proof and cannot be contested through the pubin-disprove leaf.|propext, Classical.choice, Quot.sound|
|`Formal.operator_disputed`|Under the same assumptions an assertion that does not extend to an accepted proof, or whose public values the pubin-disprove leaf can contest, is answered on connector D in time. Take2 does not confirm and no unhappy-path settlement of the graph succeeds.|propext, Classical.choice, Quot.sound|
|`Formal.operator_assertion`|With the proof-system assumption for the operator program, the public values signed on Bitcoin behind a confirmed Take2 are the committed output of a run of the operator model for the graph's own id, genesis, Gateway, challenge-init transaction and watchtower keys, and its bitmap covers every acknowledged watchtower, unless SHA-256 or the commitment collides.|propext, Classical.choice, Quot.sound|
|`Formal.operator_settlement`|A successful unhappy-path settlement inherits what the operator proof attests: the chain claim for the graph's genesis, the signed best block hash as its tip, the verified withdrawal leaf of the graph's Gateway and graph id, and an answered challenge for every acknowledged watchtower.|propext, Classical.choice, Quot.sound|
|`Formal.operator_settlement_withdrawal`|Under the stated assumptions, behind a successful unhappy-path settlement the Gateway and graph id of the settled graph have the status Processing in the post-state of a block of the EVM history that the attested state output summarizes, unless a hash collides.|propext, Classical.choice, Quot.sound|
|`Formal.operator_premises`|The premises of operator_assertion hold together in the toy environment of the circuit examples.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_operations`|On every memory on which the instructions of the compiler model hold, each builder operation holds for the blocks stored at the addresses of its registers. A plain quotient is constrained only if it is read, and Select does not constrain its bit.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_counts`|For every program the compiler model accepts, the compiled read counts are exact, every address has one writer and the instructions read as often as the compiler counted.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_memory`|Satisfying rows with a balanced memory argument that carry a compiled program with fewer counted reads than the characteristic execute every builder operation on the register values.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_exact`|For a compiled program in fitting rows, satisfying balanced rows exist if and only if the instructions hold on some memory. The counts and the single writer are proved, not assumed.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_live`|A destination is live exactly if a compiled instruction reads its address.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_samples`|The compiler model returns the instructions, addresses and read counts that the pinned compiler returns on a program with all 73 accepted kinds of operation and on the completion checks.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_example`|A compiled program with a constant, a sum and three assertions has satisfying, balanced rows.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_scalar`|Register values that satisfy the compiled form of every scalar builder instruction are a fixed point of the scalar run, and every check of the run holds.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_completion_shape`|The compiled completion program is a hint for the public values and the flag, the 122 scalar instructions of the extracted trace, and the commitment of the digest.|propext|
|`Formal.lowering_completion`|Satisfying rows with a balanced memory argument that carry the completion instructions of the pinned compiler fix public values with the digest of the proof that pass the completion checks, so the flag is zero or the boundary values are complete.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_fast`|What the implementation of the compiler model with tables returns for a program, the model returns: the same instructions after the same number of counted reads.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_reads`|A compiled program counts at most sixteen reads for each instruction, so a program of fewer than 2^26 instructions has fewer counted reads than the characteristic.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_program`|Satisfying rows with a balanced memory argument that carry the instructions which the model returns for a program, fewer than 2^26, execute every builder operation of the program on the register values.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_program_exact`|For the instructions which the model returns for a program, fewer than 2^26 and in fitting rows, satisfying balanced rows exist if and only if the instructions hold on some memory.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_tail`|Rows that carry a compiled program which ends in the completion checks and the commitment at renamed registers, after any operations, execute those operations and fix public values with the digest of the proof that pass the completion checks.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_compose_tails`|The last 123 operations of the extracted Compose programs of arity one, two and three are the completion checks and the commitment of the completion sample at the registers of those programs.|propext|
|`Formal.balance_table`|The doubling loop that builds the equality table of a seed lists the weights of the multilinear fingerprint in index order.|propext, Classical.choice, Quot.sound|
|`Formal.balance_complete`|Bus entries whose total multiplicity vanishes for every message pass the sum-of-fractions check wherever the denominators are nonzero.|propext, Classical.choice, Quot.sound|
|`Formal.balance_counts`|For entries of multiplicity one, the total multiplicity of a message vanishes exactly when it is sent and received equally often modulo the characteristic.|propext, Classical.choice, Quot.sound|
|`Formal.balance_exact`|With every count below the characteristic, vanishing totals make the sent and received lists permutations of each other.|propext, Classical.choice, Quot.sound|
|`Formal.balance_fractions`|With fixed keys, a sum of fractions in which some key has a nonzero total multiplicity vanishes with nonzero denominators on fewer challenges than there are distinct keys.|propext, Classical.choice, Quot.sound|
|`Formal.balance_fingerprint`|A message with a nonzero slot below 2^d has a zero multilinear fingerprint on at most d * |F|^(d-1) seeds.|propext, Classical.choice, Quot.sound|
|`Formal.balance_sound`|If some message on a bus has a nonzero total multiplicity, the sum-of-fractions check with the multilinear fingerprint passes on at most (n-1) * (d+1) * |F|^d of the |F|^(d+1) pairs of a challenge and a seed, for n entries.|propext, Classical.choice, Quot.sound|
|`Formal.machine_logup_complete`|Balanced rows of the recursion machine pass the modelled lookup check wherever the denominators are nonzero.|propext, Classical.choice, Quot.sound|
|`Formal.machine_logup`|Rows of the recursion machine whose memory argument does not balance pass the modelled lookup check on at most (n-1) * 4 * |E|^3 of the |E|^4 challenges, for n lookups and any finite field E over KoalaBear.|propext, Classical.choice, Quot.sound|
|`Formal.machine_logup_quintic`|Over a field of 2130706433^5 elements and for at most 2^32 lookups, unbalanced rows pass the modelled lookup check on less than a 2^-120 fraction of the challenges.|propext, Classical.choice, Quot.sound|
|`Formal.machine_checked`|Satisfying rows that pass the modelled lookup check on more challenges than unbalanced rows can execute every instruction on one memory, given one writer per address and fewer reads than the characteristic. Balance is not a premise.|propext, Classical.choice, Quot.sound|
|`Formal.lowering_checked`|Satisfying rows that carry a compiled program and pass the modelled lookup check on more challenges than unbalanced rows can execute every builder operation on the register values. Balance is not a premise.|propext, Classical.choice, Quot.sound|
|`Formal.memory_consistent`|If the cells consumed by a list of accesses and a final set are a permutation of the produced cells and an initial set with distinct addresses, and each access is later than the cell it consumes, then every access finds the cell of the latest earlier access to its address or the initial cell, and the final set holds the last cell of every address.|propext, Classical.choice, Quot.sound|
|`Formal.memory_final`|The conclusion of memory_consistent holds with distinct addresses in the final set in place of the initial set.|propext, Classical.choice, Quot.sound|
|`Formal.memory_read`|In a consistent history an access finds the value and the time left by the latest earlier access to its address.|propext|
|`Formal.memory_initial`|In a consistent history the first access to an address finds its initial cell.|propext|
|`Formal.memory_boundary`|Two permutations that share boundary lists on opposite sides give a permutation of the remaining lists.|propext, Classical.choice, Quot.sound|
|`Formal.memory_distinct`|Two accesses over two initial cells at one address are balanced and ordered and are not a history of one memory.|propext|
