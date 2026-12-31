"""Check the bitvm-node circuit models against the pinned source and audit their proofs."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pinned
from pinned import HERE, REGISTRY, ROOT, WORK, check_models, check_sources, require, unpack_bitvm

MODULE = HERE.relative_to(ROOT)
EXPECTED = 65

# A change of the Rust text must be caught by the registry. A bare name is a file of the
# header-chain crate, a path is relative to the repository.
SOURCE_MUTATIONS = [
    ("header_chain.rs", "    block_time > median_time\n", "    block_time >= median_time\n"),
    ("header_chain.rs", "        if hash[31 - i] < target_bytes[i] {", "        if hash[31 - i] <= target_bytes[i] {"),
    ("header_chain.rs", "self.block_height % BLOCKS_PER_EPOCH == BLOCKS_PER_EPOCH - 1",
     "self.block_height % BLOCKS_PER_EPOCH == 0"),
    ("header_chain.rs", "assert_eq!(block_header.prev_block_hash, self.best_block_hash);", ""),
    ("header_chain.rs", "U256::MAX.wrapping_div(&target_plus_one)", "U256::MAX.wrapping_div(&target)"),
    ("mmr.rs", "if self.inclusion_proof.len() != expected_path_len {", "if false {"),
    ("merkle_tree.rs", "if index.is_multiple_of(2) {", "if !index.is_multiple_of(2) {"),
    ("lib.rs", "assert_eq!(output.self_program_id, previous_program_id);", ""),
    ("circuits/crates/commit-chain/src/commit_chain.rs",
     "                assert_eq!(update_connector.previous_output.vout, 0);\n",
     ""),
    ("circuits/crates/commit-chain/src/commit_chain.rs",
     "            assert_eq!(commit.genesis_txid, self.genesis_txid);\n",
     ""),
    ("circuits/crates/commit-chain/src/publisher.rs",
     "    if last != redeem_script.as_bytes() {",
     "    if false {"),
    ("circuits/crates/state-chain/src/state_chain.rs",
     "            storage_info.push((withdrawal.0, slot_id.into(), U256::ONE));",
     "            storage_info.push((withdrawal.0, slot_id.into(), U256::ZERO));"),
    ("circuits/crates/state-chain/src/state_chain.rs",
     "            assert_eq!(evm_header.number, self.evm_block_height);\n",
     ""),
    ("circuits/crates/state-chain/src/cbft.rs",
     "    assert_eq!(payload.block_hash, el_block_hash);\n",
     ""),
    ("circuits/crates/bitcoin-light-client-circuit/src/lib.rs",
     "    assert_eq!(genesis_sequencer_commit_txid, commit_chain_output.chain_state.genesis_txid);\n",
     ""),
    ("circuits/crates/bitcoin-light-client-circuit/src/lib.rs",
     "        checkpoint_root, commit_chain_output.chain_state.proof_checkpoint_root,\n",
     "        checkpoint_root, checkpoint_root,\n"),
    ("circuits/crates/bitcoin-light-client-circuit/src/lib.rs",
     "        if program_id != authorized.watchtower || parsed_graph_id != graph_id {",
     "        if parsed_graph_id != graph_id {"),
    ("circuits/crates/bitcoin-light-client-circuit/src/lib.rs",
     "    if u32::from_le_bytes(claim.consensus_block_height) > operator_height {",
     "    if false {"),
    ("circuits/crates/bitcoin-light-client-circuit/src/signature.rs",
     "    if stack[1] != script.as_bytes() {",
     "    if false {"),
]

# A change of a model must break the named theorem. `rebuild` lists the modules
# between the model and the proof file. The last entry names the model file when it
# is not `Model`.
MODEL_MUTATIONS = [
    ("  | h :: hs, t :: ts => if h < t then true else if t < h then false else lexLe hs ts",
     "  | h :: hs, t :: ts => if h < t then true else if t < h then false else true",
     [], "Target", "lexLe_iff"),
    ("def calculateWork (t : Nat) : Nat := (2 ^ 256 - 1) / min (t + 1) (2 ^ 256 - 1)",
     "def calculateWork (t : Nat) : Nat := (2 ^ 256 - 1) / min t (2 ^ 256 - 1)",
     [], "Target", "calculateWork_eq"),
    ("  let actual := max (timespan / 4) (min (timespan * 4) (last - epochStart))",
     "  let actual := max (timespan / 4) (min (timespan * 8) (last - epochStart))",
     [], "Target", "calculateNewDifficulty_eq"),
    ("  let e := if size ≤ 3 then 0 else 8 * (size - 3)",
     "  let e := if size ≤ 3 then 0 else 8 * (size - 2)",
     [], "Target", "fromCompact_eq"),
    ("  | c, i, s :: r => getRoot (if i % 2 = 0 then doubleSha (c ++ s) else doubleSha (s ++ c)) (i / 2) r",
     "  | c, i, s :: r => getRoot (if i % 2 = 1 then doubleSha (c ++ s) else doubleSha (s ++ c)) (i / 2) r",
     [], "Merkle", "getRoot_eq"),
    ("def validateTimestamp (time : Nat) (arr : List Nat) : Bool := median arr < time",
     "def validateTimestamp (time : Nat) (arr : List Nat) : Bool := median arr ≤ time",
     ["Target"], "HeaderChain", "step_inv"),
    ("  if h.prev ≠ s.best then none\n", "  if h.prev ≠ s.best ∧ h.nonce = 0 then none\n",
     ["Target"], "HeaderChain", "step_some"),
    ("      let retarget := n ≠ .regtest ∧ height % 2016 = 2015",
     "      let retarget := n ≠ .regtest ∧ height % 2016 = 0",
     ["Target"], "HeaderChain", "step_some"),
    ("    if path.length ≠ len then none else some (subroot, climb leaf internal path)",
     "    some (subroot, climb leaf internal path)",
     ["Target", "Merkle", "HeaderChain"], "Mmr", "verifyProof_sound"),
    ("    m.tx.inputs.head?.map (fun i => (i.prevTxid, i.vout)) = some (c.txid s.tx, 0) ∧",
     "    m.tx.inputs.head?.map (fun i => (i.prevTxid, i.vout)) = some (c.txid s.tx, 1) ∧",
     [], "CommitChain", "step_sound", "CommitModel"),
    ("  (s.tx.outputs = [] → c.txid m.tx = s.genesis) ∧",
     "  (s.tx.outputs = [] → True) ∧",
     [], "CommitChain", "step_sound", "CommitModel"),
    ("      else some (decide (threshold ≤ matched",
     "      else some (decide (threshold ≤ 1 + matched",
     [], "CommitChain", "witness_true", "CommitModel"),
    ("  | [_, ⟨0, 106 :: 32 :: d⟩] => if d.length = 32 then some d else none",
     "  | [_, ⟨_, 106 :: 32 :: d⟩] => if d.length = 32 then some d else none",
     [], "CommitChain", "extract_some", "CommitModel"),
    ("          if hdr.parentHash ≠ s.latestHash ∨ pl.number ≠ env.number b.evm ∨",
     "          if pl.number ≠ env.number b.evm ∨",
     [], "StateChain", "applyBlock_some", "StateModel"),
    ("  ws.flatMap fun w => w.graphs.map fun g => (w.gateway, env.keccak (slotPreimage g w.base), 1)",
     "  ws.flatMap fun w => w.graphs.map fun g => (w.gateway, env.keccak (slotPreimage g w.base), 0)",
     [], "StateChain", "step_sound", "StateModel"),
    ("      if hdr.number ≠ env.number b.evm ∨ hdr.number ≠ s.height then none",
     "      if hdr.number ≠ env.number b.evm then none",
     [], "StateChain", "applyBlock_some", "StateModel"),
    ("  check (genesis = commit.state.genesis)\n",
     "",
     [], "Watchtower", "base_sound", "LightModel"),
    ("  commitId = rootCommitProgramId ∧ commit.state.ids.Valid ∧",
     "  commit.state.ids.Valid ∧",
     [], "Watchtower", "base_sound", "LightModel"),
    ("  check (env.crypto.seqHash commit.state.sequencers = some seqHash)\n",
     "",
     [], "Watchtower", "base_sound", "LightModel"),
    ("      if id ≠ watchtowerId ∨ graph ≠ graphId then true",
     "      if id ≠ watchtowerId ∨ graph ≠ graphId ∨ pf.proof = [] then true",
     [], "Operator", "challenge_sound", "OperatorModel"),
    ("  check (prevOuts[inputIndex]? = some prevOut)\n",
     "",
     [], "Operator", "challenge_sound", "OperatorModel"),
    ("  check (r.committed = b.header.state.best)\n",
     "",
     [], "Operator", "propose_sound", "OperatorModel"),
]


def digests():
    with TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_bitvm(Path(directory))
        sources = check_sources(repo)
        models = check_models(repo)
        for name, body in pinned.slice_files(repo).items():
            require(sha256(body.encode()).hexdigest() == REGISTRY["slice"][name],
                    f"The Hax slice {name} changed. Rerun upstream.py and review.")
        stored = {str(p.relative_to(ROOT)) for p in
                  [HERE / "Generated.lean", *(HERE / "Generated").rglob("*.lean")]}
        require(stored == set(REGISTRY["generated"]), "Generated file set changed")
        for rel, digest in REGISTRY["generated"].items():
            body = (ROOT / rel).read_text()
            require(sha256(body.encode()).hexdigest() == digest, f"Generated file {rel} changed")
            require(not re.search(r"\b(sorry|admit|axiom|opaque)\b", body), f"Hole in {rel}")
        for file, before, after in SOURCE_MUTATIONS:
            path = repo / (file if "/" in file else f"{pinned.CRATE}/{file}")
            text = path.read_text()
            require(text.count(before) == 1, f"Ambiguous source mutation in {file}: {before}")
            path.write_text(text.replace(before, after))
            try:
                check_sources(repo)
            except SystemExit:
                pass
            else:
                raise SystemExit(f"Source mutation not detected in {file}")
            try:
                check_models(repo)
            except SystemExit:
                pass
            else:
                raise SystemExit(f"Source mutation outside the registered lines of {file}")
            path.write_text(text)
        check_sources(repo)
    print(f"PASS {sources} pinned files, {models} reviewed models, the Hax slice and "
          f"{len(REGISTRY['generated'])} generated modules. {len(SOURCE_MUTATIONS)} source "
          "mutations rejected.")


def no_holes():
    for path in sorted(HERE.glob("*.lean")):
        body = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        body = re.sub(r"--[^\n]*", "", body)
        require(not re.search(r"\b(sorry|admit|native_decide|axiom|opaque|unsafe)\b", body),
                f"Forbidden construct in {path.name}")


def audit():
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    result = subprocess.run(["lean", MODULE / "Audit.lean"], cwd=ROOT, stdout=subprocess.PIPE,
                            text=True)
    result.check_returncode()
    entries = re.findall(
        r"^'BitVM\.Circuits\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        result.stdout, re.MULTILINE)
    require(len(entries) == EXPECTED and len(dict(entries)) == EXPECTED,
            f"Circuit audit covers {len(entries)} theorems, expected {EXPECTED}")
    for name, axioms in entries:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
        require(not extra, f"Unexpected axioms in {name} {sorted(extra)}")
    print(f"PASS {EXPECTED} circuit theorems use only the allowed axioms")


def reject(before, after, rebuild, proof, theorem, model="Model"):
    """Compile the mutated model and its dependents in a shadow directory."""
    source = (HERE / f"{model}.lean").read_text()
    require(source.count(before) == 1, f"Ambiguous model mutation {before}")
    library = ROOT / ".lake/build/lib/lean"
    with TemporaryDirectory(dir=WORK) as directory:
        stage = Path(directory)
        for olean in (library / MODULE).glob("*.olean"):
            target = stage / olean.relative_to(library)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(olean, target)
        (stage / MODULE / f"{model}.lean").write_text(source.replace(before, after))
        for name in rebuild + [proof]:
            shutil.copyfile(HERE / f"{name}.lean", stage / MODULE / f"{name}.lean")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), os.environ["LEAN_PATH"]]))
        for name in [model] + rebuild:
            done = subprocess.run(["lean", "-R", ".", "-o", MODULE / f"{name}.olean",
                                   MODULE / f"{name}.lean"], cwd=stage, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(done.returncode == 0, f"Mutation broke {name} before {theorem}\n{done.stdout}")
        body = (HERE / f"{proof}.lean").read_text()
        start = body.index(f"theorem {theorem} ")
        end = body.find("\ntheorem ", start)
        lo, hi = body[:start].count("\n") + 1, body[:end].count("\n") + 1
        result = subprocess.run(["lean", "-R", ".", MODULE / f"{proof}.lean"], cwd=stage, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        lines = [int(x) for x in re.findall(re.escape(proof) + r"\.lean:(\d+):\d+: error",
                                            result.stdout)]
        require(result.returncode != 0 and lines and lo <= min(lines) <= hi,
                f"Expected the first failure in {theorem}\n{result.stdout[:2000]}")
    print(f"PASS model mutation rejected by {theorem}", flush=True)


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    digests()
    no_holes()
    audit()
    for mutation in MODEL_MUTATIONS:
        reject(*mutation)
    print("PASS bitvm-node circuits")
