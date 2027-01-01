"""Check the assertion script models against the pinned source and audit their proofs."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import tomllib

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[2] / "tools"), str(HERE.parent / "BitvmGc")]
import pinned_models as pm  # noqa: E402
from source import unpack_bitvm  # noqa: E402

REGISTRY = tomllib.loads((HERE / "modules.toml").read_text())
NAMESPACE = "BitVM.Assert"
EXPECTED = 9
GOAT = "crates/goat/src"

# A change of the Rust text must be caught by the registry, inside the registered lines.
SOURCE_MUTATIONS = [
    (f"{GOAT}/pubin_disprove_scripts.rs",
     "        { verify_constant_pubin_segment_dup(GUEST_PUBIN_CONSTANT_INDEX, constant_value) }\n",
     "        { verify_constant_pubin_segment_dup(GUEST_PUBIN_BLOCKHASH_INDEX, constant_value) }\n"),
    (f"{GOAT}/pubin_disprove_scripts.rs",
     "        OP_FROMALTSTACK\n        OP_BOOLAND\n        OP_NOT\n",
     "        OP_FROMALTSTACK\n        OP_BOOLOR\n        OP_NOT\n"),
    (f"{GOAT}/pubin_disprove_scripts.rs",
     "        { lift_and_reverse_bytes(OPERATOR_ASSERT_X_D_INDEX * 32, 32) }\n",
     "        { lift_and_reverse_bytes(0, 32) }\n"),
    (f"{GOAT}/pubin_disprove_scripts.rs",
     "                        OP_SUB OP_FROMALTSTACK OP_DROP\n",
     "                        OP_SUB\n"),
    (f"{GOAT}/assert_scripts.rs", "        OP_2DROP\n", "        OP_DROP\n"),
    (f"{GOAT}/assert_scripts.rs",
     "                    { wire_hash.false_label_hash.to_vec() }\n                    OP_EQUALVERIFY\n",
     "                    { wire_hash.false_label_hash.to_vec() }\n                    OP_EQUAL OP_DROP\n"),
    (f"{GOAT}/assert_scripts.rs", "            OP_BOOLOR\n        }\n        OP_NIP\n",
     "            OP_BOOLOR\n        }\n        OP_DROP OP_TRUE\n"),
    (f"{GOAT}/connectors/connector_d.rs",
     "            .add_leaf(1, self.generate_taproot_leaf_2_script())\n", ""),
    (f"{GOAT}/connectors/watchtower_connectors.rs",
     "            { self.hashlock.to_vec() }\n            OP_EQUALVERIFY\n",
     "            { self.hashlock.to_vec() }\n            OP_DROP\n"),
    ("crates/bitvm-gc/src/types.rs", "            &self.pubin_disprove_constant,\n",
     "            &[0u8; 32],\n"),
    ("node/src/utils/graph_validate.rs", "    if constant != expected {\n", "    if false {\n"),
    ("circuits/operator-proof/guest/src/main.rs", "    zkm_zkvm::io::commit(&constant);\n", ""),
    ("circuits/crates/bitcoin-light-client-circuit/src/lib.rs",
     "    (operator_committed_blockhash, constant, included_watchtowers.to_le_bytes::<32>())\n",
     "    (operator_committed_blockhash, constant, included_watchtowers.to_be_bytes::<32>())\n"),
]

# A change of the model must break the named theorem of `Proofs.lean`.
MODEL_MUTATIONS = [
    ("def constantOk (constant pubin : Bytes) : Bool := segment 1 pubin = constant",
     "def constantOk (constant pubin : Bytes) : Bool := segment 0 pubin = constant",
     "disputable_false"),
    ("    mapBit (segment 2 pubin) i || decide (P.hash160 (pre.getD i []) ≠ hashlocks.getD i [])",
     "    decide (P.hash160 (pre.getD i []) ≠ hashlocks.getD i [])",
     "disputable_false"),
    ("  !(bitmapOk P hashlocks pre pubin && constantOk constant pubin &&\n"
     "    decide (segment 2 assertion = P.commit pubin))",
     "  !(bitmapOk P hashlocks pre pubin && constantOk constant pubin)",
     "disputable_false"),
    ("    decide (pre.length = hashlocks.length) && disputable P constant hashlocks pubin assertion pre",
     "    disputable P constant hashlocks pubin assertion pre",
     "pubinLeaf_iff"),
    ("    else decide (P.hash160 (labels.getD k []) = (wires.getD k ([], [])).2) && !wireBit assertion k",
     "    else decide (P.hash160 (labels.getD k []) = (wires.getD k ([], [])).2)",
     "labels_sound"),
    ("  | k + 1, n => n % 256 :: leBytes k (n / 256)",
     "  | k + 1, n => n % 256 :: leBytes k (n / 16)",
     "leBytes_bit"),
    ("def mapBit (m : Bytes) (i : Nat) : Bool := (m.getD (i / 8) 0).testBit (i % 8)",
     "def mapBit (m : Bytes) (i : Nat) : Bool := (m.getD (i / 8) 0).testBit (7 - i % 8)",
     "mapBit_leBytes"),
    ("  out.best ++ out.constant ++ leBytes 32 out.included",
     "  out.constant ++ out.best ++ leBytes 32 out.included",
     "publicValues_parts"),
]


def digests():
    with TemporaryDirectory(dir=pm.WORK) as directory:
        repo = unpack_bitvm(Path(directory))
        sources = pm.check_sources(repo, REGISTRY)
        models = pm.check_models(repo, REGISTRY)
        rejected = pm.source_mutations(repo, REGISTRY, SOURCE_MUTATIONS)
    print(f"PASS {sources} pinned files and {models} reviewed model. {rejected} source "
          "mutations rejected.")


if __name__ == "__main__":
    pm.WORK.mkdir(exist_ok=True)
    digests()
    pm.no_holes(HERE)
    pm.audit(HERE, NAMESPACE, EXPECTED)
    for before, after, theorem in MODEL_MUTATIONS:
        pm.reject(HERE, before, after, "Proofs", theorem)
    print("PASS bitvm-node assertion scripts")
