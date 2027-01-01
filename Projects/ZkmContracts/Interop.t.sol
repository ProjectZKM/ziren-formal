// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

import {Test} from "forge-std/Test.sol";
import {IZKMVerifier, IZKMVerifierWithHash} from "@zkm-contracts/IZKMVerifier.sol";
import {Programs} from "../src/MetisConfig.sol";
import {MetisZirenVerifier} from "../src/MetisZirenVerifier.sol";

interface Wrapper is IZKMVerifierWithHash {
    function VERSION() external pure returns (string memory);
    function VK_ROOT() external pure returns (bytes32);
    function hashPublicValues(bytes calldata values) external pure returns (bytes32);
}

contract InteropTest is Test {
    struct Scenario {
        MetisZirenVerifier adapter;
        Wrapper wrapper;
        bytes proof;
        bytes values;
        bytes committed;
        bytes inner;
    }

    // Use the 0.8.20 build output without rewriting the contracts' pragmas.
    function deploy(string memory name) private returns (Wrapper wrapper) {
        bytes memory code = vm.parseBytes(vm.readFile(string.concat("test/", name, ".hex")));
        address target;
        assembly {
            target := create(0, add(code, 32), mload(code))
        }
        assertGt(target.code.length, 0);
        wrapper = Wrapper(target);
        string memory lock = vm.readFile("test/native.lock.json");
        string memory path = string.concat(".verifiers.", name);
        assertEq(wrapper.VERSION(), vm.parseJsonString(lock, ".version"));
        assertEq(wrapper.VERIFIER_HASH(), vm.parseJsonBytes32(lock, string.concat(path, ".verifier_hash")));
        assertEq(wrapper.VK_ROOT(), vm.parseJsonBytes32(lock, string.concat(path, ".vk_root")));
    }

    function backendCall(bool groth, Scenario memory s, bytes32 key) private view returns (bytes memory) {
        bytes32 raw = sha256(s.committed);
        bytes32 digest = bytes32(uint256(raw) & ((1 << 253) - 1));
        assertNotEq(raw, digest); // The vector exercises high-bit masking.
        assertEq(s.wrapper.hashPublicValues(s.committed), digest);
        uint256 root = uint256(s.wrapper.VK_ROOT());
        bytes memory body = new bytes(s.proof.length - 4);
        for (uint256 i; i < body.length; ++i) {
            body[i] = s.proof[i + 4];
        }
        if (groth) {
            uint256[3] memory inputs = [uint256(key), uint256(digest), root];
            return abi.encodeWithSignature("Verify(uint256[8],uint256[3])", abi.decode(body, (uint256[8])), inputs);
        }
        uint256[] memory dynInputs = new uint256[](3);
        dynInputs[0] = uint256(key);
        dynInputs[1] = uint256(digest);
        dynInputs[2] = root;
        return abi.encodeWithSignature("Verify(bytes,uint256[])", body, dynInputs);
    }

    function scenario(bool groth) private returns (Scenario memory s) {
        string memory name = groth ? "groth16" : "plonk";
        s.wrapper = deploy(name);
        string memory fixture = vm.readFile(string.concat("test/", name, "-fixture.json"));
        bytes32 key = vm.parseJsonBytes32(fixture, ".vkey");
        s.proof = vm.parseJsonBytes(fixture, ".proof");
        assertEq(bytes4(s.proof), bytes4(s.wrapper.VERIFIER_HASH()));
        bytes memory original = vm.parseJsonBytes(fixture, ".publicValues");
        assertEq(original.length, 12);
        s.wrapper.verifyProof(key, original, s.proof); // Genuine upstream standalone fixture.

        Programs memory p =
            Programs(key, bytes32(uint256(11)), bytes32(uint256(12)), bytes32(uint256(13)), bytes32(uint256(14)));
        s.adapter = new MetisZirenVerifier(s.wrapper, p, 3, 2);
        assertEq(s.adapter.aggregationVkey(), key);
        assertEq(s.adapter.verifierHash(), s.wrapper.VERIFIER_HASH());
        bytes32[28] memory words;
        for (uint256 i; i < words.length; ++i) {
            words[i] = bytes32(i + 1);
        }
        words[2] = s.adapter.proofConfigHash();
        s.values = abi.encode(words);
        s.committed =
            abi.encode(words, p.rangeVkeyCommitment, p.daVkeyCommitment, p.signatureVkeyCommitment, p.configHash);
        assertEq(s.values.length, 896);
        assertEq(s.committed.length, 1024);
        s.inner = backendCall(groth, s, key);
    }

    function expectForward(Scenario memory s) private {
        bytes memory outer =
            abi.encodeCall(IZKMVerifier.verifyProof, (s.adapter.aggregationVkey(), s.committed, s.proof));
        vm.expectCall(address(s.wrapper), outer, 1);
        vm.expectCall(address(s.wrapper), s.inner, 1);
    }

    function realCalls(bool groth) private {
        Scenario memory s = scenario(groth);
        assertFalse(s.adapter.verify(new bytes(895), s.proof));
        assertFalse(s.adapter.verify(s.committed, s.proof));
        assertFalse(s.adapter.verify(new bytes(896), s.proof));
        bytes4 other = bytes4(deploy(groth ? "plonk" : "groth16").VERIFIER_HASH());
        bytes4 expected = bytes4(s.wrapper.VERIFIER_HASH());
        vm.expectRevert(abi.encodeWithSignature("WrongVerifierSelector(bytes4,bytes4)", other, expected));
        s.adapter.verify(s.values, abi.encodePacked(other));

        // A proof over the original 12 bytes does not attest to a Metis journal.
        expectForward(s);
        vm.expectRevert(groth ? bytes4(keccak256("ProofInvalid()")) : bytes4(keccak256("InvalidProof()")));
        s.adapter.verify(s.values, s.proof);
    }

    function conditionalSuccess(bool groth) private {
        Scenario memory s = scenario(groth);
        // Only the terminal Verify call is stubbed, for this test's complete calldata.
        vm.mockCall(address(s.wrapper), s.inner, groth ? bytes("") : abi.encode(true));
        expectForward(s);
        assertTrue(s.adapter.verify(s.values, s.proof));
        vm.clearMockedCalls();
    }

    function testGroth16RealCalls() public {
        realCalls(true);
    }

    function testPlonkRealCalls() public {
        realCalls(false);
    }

    function testGroth16ConditionalSuccess() public {
        conditionalSuccess(true);
    }

    function testPlonkConditionalSuccess() public {
        conditionalSuccess(false);
    }
}
