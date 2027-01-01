"""Check the Gateway inclusion and parser models against the pinned source and audit their proofs."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT)]
import pinned_models as pm  # noqa: E402
from Projects.BitVML2Contracts.sources import CONTRACT, PIN, REV, archive  # noqa: E402

REGISTRY = tomllib.loads((HERE / "modules.toml").read_text())
NAMESPACE = "Gateway.Spv"
EXPECTED = 19

# A change of the Solidity text must be caught by the registry, inside the registered lines.
SOURCE_MUTATIONS = [
    ("src/libraries/MerkleProof.sol", "            if (index % 2 == 0) {\n",
     "            if (index % 2 == 1) {\n"),
    ("src/libraries/MerkleProof.sol",
     "        merkleRoot = BitvmTxParser._memLoad(rawHeader, 0x44);\n",
     "        merkleRoot = BitvmTxParser._memLoad(rawHeader, 0x24);\n"),
    ("src/libraries/MerkleProof.sol", "        return computedHash == root;\n",
     "        return true;\n"),
    ("src/libraries/MerkleProof.sol", "        return sha256(abi.encodePacked(hash));\n",
     "        return hash;\n"),
    ("src/Gateway.sol", "        if (bitcoinSPV.blockHash(proof.height) != blockHash) {\n",
     "        if (false) {\n"),
    ("src/Gateway.sol",
     "        if (!MerkleProof.verifyMerkleProof(merkleRoot, proof.proof, txid, proof.index)) {\n",
     "        if (!MerkleProof.verifyMerkleProof(merkleRoot, proof.proof, txid, 0)) {\n"),
    ("src/libraries/BitvmTxParser.sol",
     '            require(size >= 0xfd, "non-canonical compact size");\n', ""),
    ("src/libraries/BitvmTxParser.sol", "        nextOffset += SEQUENCE_SIZE;\n", ""),
    ("src/libraries/BitvmTxParser.sol",
     '        require(inputIndex < inputCount, "input index out of bounds");\n', ""),
    ("src/libraries/BitvmTxParser.sol",
     "        return sha256(abi.encodePacked(sha256(raw)));\n", "        return sha256(raw);\n"),
]

# A change of the model must break the named theorem of `Proofs.lean`.
MODEL_MUTATIONS = [
    ("  | c, i, s :: r => fold (if i % 2 = 0 then pair c s else pair s c) (i / 2) r",
     "  | c, i, s :: r => fold (if i % 2 = 1 then pair c s else pair s c) (i / 2) r",
     "fold_eq"),
    ("def pair (a b : Bytes) : Bytes := sha256 (sha256 (a ++ b))",
     "def pair (a b : Bytes) : Bytes := sha256 (a ++ b)",
     "fold_eq"),
    ("def rootField (raw : Bytes) : Bytes := (raw.drop 36).take 32",
     "def rootField (raw : Bytes) : Bytes := (raw.drop 4).take 32",
     "rootField_serialize"),
    ("  oracle p.height = hash256 p.rawHeader ∧ verifyMerkleProof (load p.rawHeader) p.proof txid p.index",
     "  verifyMerkleProof (load p.rawHeader) p.proof txid p.index",
     "inclusion_path"),
    ("      else if leNat (r.take 2) < 253 then none else some (leNat (r.take 2), r.drop 2)",
     "      else some (leNat (r.take 2), r.drop 2)",
     "compactSize_local"),
    ("      else some ((d.take 32, leNat ((d.drop 32).take 4)), (r.drop n).drop 4)",
     "      else some ((d.take 32, leNat ((d.drop 32).take 4)), (r.drop n).drop 5)",
     "txIn_local"),
    ("  | some (count, r) => if count = 0 then none else txIns count r",
     "  | some (count, r) => txIns count r",
     "inputVector_local"),
    ("  | some (l, []) => some l\n  | _ => none",
     "  | some (l, _) => some l\n  | _ => none",
     "parseInputs_some"),
]


def digests():
    with TemporaryDirectory(dir=pm.WORK) as directory:
        repo = archive(Path(directory), CONTRACT, REV, PIN["archive_sha256"])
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
    print("PASS Gateway inclusion check and input parser")
