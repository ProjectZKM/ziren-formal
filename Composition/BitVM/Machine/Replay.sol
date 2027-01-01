// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import {Test} from "forge-std/Test.sol";
import {GatewayUpgradeable} from "../src/Gateway.sol";
import {CommitteeManagement} from "../src/CommitteeManagement.sol";
import {StakeManagement} from "../src/StakeManagement.sol";
import {PegBTC} from "../src/PegBTC.sol";
import {UpgradeableProxy} from "../src/UpgradeableProxy.sol";
import {IBitcoinSPV} from "../src/interfaces/IBitcoinSPV.sol";
import {ICommitteeManagement} from "../src/interfaces/ICommitteeManagement.sol";
import {IGateway} from "../src/interfaces/IGateway.sol";
import {IPegBTC} from "../src/interfaces/IPegBTC.sol";
import {BitvmTxParser as Parser} from "../src/libraries/BitvmTxParser.sol";
import {MerkleProof} from "../src/libraries/MerkleProof.sol";

/// The light client is the only test double. It serves the header of each recorded proof.
contract Headers {
    mapping(uint256 => bytes32) public blockHash;
    uint256 public latestHeight = 999;

    function record(MerkleProof.BitcoinTxProof calldata proof) external {
        bytes32 hash = Parser._hash256(proof.rawHeader);
        require(blockHash[proof.height] == 0 || blockHash[proof.height] == hash, "height collision");
        blockHash[proof.height] = hash;
    }
}

/// Runs the production contracts behind their proxies on transactions of the pinned graph
/// constructors, encoded by the pinned client.
abstract contract Replay is Test {
    bytes16 constant INSTANCE = bytes16(uint128(1));
    bytes16 constant GRAPH = 0x07070707070707070707070707070707;
    bytes16 constant TWIN = 0x08080808080808080808080808080808;
    bytes16 constant OTHER = 0x09090909090909090909090909090909;
    uint256 constant COMMITTEE = 0xC0;
    uint256 constant OPERATOR = 1; // key of the fixtures' operator
    uint64 constant AMOUNT = 1_000_000; // fixture peg-in amount
    uint256 constant FUNDS = 1 ether;

    GatewayUpgradeable gateway;
    CommitteeManagement committee;
    StakeManagement stakes;
    Headers headers;
    PegBTC pegBTC;
    PegBTC stakeToken;
    address operator = vm.addr(OPERATOR);
    address member = vm.addr(COMMITTEE);
    uint256 nonce;

    /// Calldata of one fixture row. Disputes start at index 8.
    bytes[] calls;

    struct Post {
        bytes16 instance;
        bytes16 graph;
        IGateway.GraphData data;
    }

    struct Dispute {
        bytes16 graph;
        IGateway.DisproveTxType kind;
        uint256 index;
        Parser.BitcoinTx start;
        MerkleProof.BitcoinTxProof startProof;
        Parser.BitcoinTx finish;
        MerkleProof.BitcoinTxProof finishProof;
    }

    function proxy(address logic, bytes memory data) private returns (address) {
        return address(new UpgradeableProxy(logic, address(0xAD), data));
    }

    function deploy(uint256 chain, bytes[] memory row) internal {
        vm.chainId(chain);
        vm.roll(1000);
        calls = row;
        headers = new Headers();
        pegBTC = new PegBTC(address(this));
        stakeToken = new PegBTC(address(this));
        gateway = GatewayUpgradeable(proxy(address(new GatewayUpgradeable()), ""));
        address[] memory members = new address[](1);
        members[0] = member;
        address[] memory callers = new address[](1);
        callers[0] = address(gateway);
        bytes memory init = abi.encodeWithSignature(
            "initialize(address[],uint256,address[],bytes32[])", members, 1, callers, new bytes32[](0)
        );
        committee = CommitteeManagement(proxy(address(new CommitteeManagement()), init));
        stakes = StakeManagement(
            proxy(address(new StakeManagement()), abi.encodeCall(StakeManagement.initialize, (stakeToken, address(gateway))))
        );
        gateway.initialize(
            IPegBTC(address(pegBTC)),
            IBitcoinSPV(address(headers)),
            ICommitteeManagement(address(committee)),
            stakes
        );
        stakeToken.mint(operator, FUNDS);
        pegBTC.mint(operator, FUNDS);
        pegBTC.transferOwnership(address(gateway));

        bytes32 key = decodePost(calls[1]).data.operatorPubkey;
        vm.startPrank(operator);
        pegBTC.approve(address(gateway), FUNDS);
        stakeToken.approve(address(stakes), FUNDS);
        stakes.stake(FUNDS);
        stakes.lockStake(operator, FUNDS);
        (, bytes32 r, bytes32 s) = vm.sign(OPERATOR, stakes.getRegisterPubkeyDigest(operator));
        stakes.registerPubkey(key, decodePost(calls[1]).data.operatorPubkeyPrefix, abi.encodePacked(r, s));
        vm.stopPrank();
    }

    // ---- calls ----

    function sign(bytes32 digest) internal pure returns (bytes[] memory sigs) {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(COMMITTEE, digest);
        sigs = new bytes[](1);
        sigs[0] = abi.encodePacked(r, s, v);
    }

    function tail(bytes memory data) internal pure returns (bytes memory rest) {
        rest = new bytes(data.length - 4);
        for (uint256 i = 4; i < data.length; i++) {
            rest[i - 4] = data[i];
        }
    }

    function decodePost(bytes memory data) internal pure returns (Post memory p) {
        (p.instance, p.graph, p.data,) = abi.decode(tail(data), (bytes16, bytes16, IGateway.GraphData, bytes[]));
    }

    function decodeDispute(bytes memory data) internal pure returns (Dispute memory d) {
        (d.graph, d.kind, d.index, d.start, d.startProof, d.finish, d.finishProof) = abi.decode(
            tail(data),
            (
                bytes16,
                IGateway.DisproveTxType,
                uint256,
                Parser.BitcoinTx,
                MerkleProof.BitcoinTxProof,
                Parser.BitcoinTx,
                MerkleProof.BitcoinTxProof
            )
        );
    }

    function encode(Dispute memory d) internal pure returns (bytes memory) {
        return abi.encodeCall(
            GatewayUpgradeable.finishWithdrawDisproved,
            (d.graph, d.kind, d.index, d.start, d.startProof, d.finish, d.finishProof)
        );
    }

    function send(address from, bytes memory data) internal returns (bool ok, bytes4 reason) {
        vm.prank(from);
        bytes memory result;
        (ok, result) = address(gateway).call(data);
        reason = ok ? bytes4(0) : bytes4(result);
    }

    function accept(address from, bytes memory data) internal {
        (bool ok, bytes4 reason) = send(from, data);
        assertTrue(ok, vm.toString(reason));
    }

    function reject(address from, bytes memory data, bytes4 expected) internal {
        (bool ok, bytes4 reason) = send(from, data);
        assertFalse(ok);
        assertEq(reason, expected);
    }

    function requestCall() internal pure returns (bytes memory) {
        uint64[3] memory fees;
        return abi.encodeCall(
            GatewayUpgradeable.postPeginRequest,
            (INSTANCE, AMOUNT, fees, address(0xD), new IGateway.Utxo[](0), bytes32(0), "", "")
        );
    }

    function answerCall() internal pure returns (bytes memory) {
        return abi.encodeCall(
            GatewayUpgradeable.answerPeginRequest, (INSTANCE, abi.encodePacked(bytes1(0x02), bytes32(uint256(1))))
        );
    }

    function peginCall() internal view returns (bytes memory) {
        (, Parser.BitcoinTx memory raw, MerkleProof.BitcoinTxProof memory proof,) =
            abi.decode(tail(calls[0]), (bytes16, Parser.BitcoinTx, MerkleProof.BitcoinTxProof, bytes[]));
        bytes32 digest = gateway.getPostPeginDigest(INSTANCE, Parser._computeTxid(raw));
        return abi.encodeCall(GatewayUpgradeable.postPeginData, (INSTANCE, raw, proof, sign(digest)));
    }

    function postCall(uint256 at, bytes16 graph) internal view returns (bytes memory) {
        Post memory p = decodePost(calls[at]);
        bytes32 digest = gateway.getPostGraphDigest(INSTANCE, graph, p.data);
        return abi.encodeCall(GatewayUpgradeable.postGraphData, (INSTANCE, graph, p.data, sign(digest)));
    }

    function initCall(bytes16 graph) internal pure returns (bytes memory) {
        return abi.encodeCall(GatewayUpgradeable.initWithdraw, (INSTANCE, graph));
    }

    function cancelCall(bytes16 graph) internal returns (bytes memory) {
        nonce++;
        bytes32 digest = gateway.getCancelWithdrawDigestNonced(graph, nonce);
        return abi.encodeCall(GatewayUpgradeable.committeeCancelWithdraw, (graph, nonce, sign(digest)));
    }

    function unlockCall() internal returns (bytes memory) {
        nonce++;
        bytes32 digest = gateway.getUnlockStakeDigestNonced(operator, 0, nonce);
        return abi.encodeCall(GatewayUpgradeable.unlockOperatorStake, (operator, 0, nonce, sign(digest)));
    }

    // ---- observations ----

    function peginStatus() internal view returns (uint8) {
        return uint8(gateway.getPeginData(INSTANCE).status);
    }

    function withdrawStatus(bytes16 graph) internal view returns (uint8) {
        (IGateway.WithdrawStatus status,,,,,) = gateway.withdrawDataMap(graph);
        return uint8(status);
    }

    function check(IGateway.PeginStatus p, IGateway.WithdrawStatus g, IGateway.WithdrawStatus t) internal view {
        assertEq(peginStatus(), uint8(p), "peg-in");
        assertEq(withdrawStatus(GRAPH), uint8(g), "graph");
        assertEq(withdrawStatus(TWIN), uint8(t), "twin");
    }

    function recordProofs() internal {
        (,, MerkleProof.BitcoinTxProof memory proof,) =
            abi.decode(tail(calls[0]), (bytes16, Parser.BitcoinTx, MerkleProof.BitcoinTxProof, bytes[]));
        headers.record(proof);
        uint256[5] memory settling = [uint256(2), 3, 4, 6, 7];
        for (uint256 i = 0; i < 5; i++) {
            (,, proof) = abi.decode(tail(calls[settling[i]]), (bytes16, Parser.BitcoinTx, MerkleProof.BitcoinTxProof));
            headers.record(proof);
        }
        for (uint256 i = 8; i < calls.length; i++) {
            Dispute memory d = decodeDispute(calls[i]);
            headers.record(d.startProof);
            headers.record(d.finishProof);
        }
    }

    /// Request, answers, peg-in and two graphs on the same peg-in.
    function open() internal {
        recordProofs();
        accept(address(0xD), requestCall());
        accept(member, answerCall());
        vm.roll(block.number + gateway.responseWindowBlocks() + 1);
        accept(member, peginCall());
        accept(member, postCall(1, GRAPH));
        accept(member, postCall(5, TWIN));
        check(IGateway.PeginStatus.Withdrawable, IGateway.WithdrawStatus.None, IGateway.WithdrawStatus.None);
    }

    // ---- scenarios ----

    /// One graph is canceled, the other settles, and the first one can still be disproved.
    function shared() internal {
        open();
        reject(member, postCall(1, GRAPH), IGateway.GraphAlreadyPosted.selector);
        accept(operator, initCall(GRAPH));
        reject(operator, initCall(TWIN), IGateway.NotWithdrawable.selector);
        accept(address(this), cancelCall(GRAPH));
        check(IGateway.PeginStatus.Withdrawable, IGateway.WithdrawStatus.Canceled, IGateway.WithdrawStatus.None);
        accept(operator, initCall(TWIN));
        reject(operator, initCall(GRAPH), IGateway.NotWithdrawable.selector);
        reject(member, calls[7], IGateway.WithdrawStatusInvalid.selector);
        uint256 supply = pegBTC.totalSupply();
        accept(member, calls[6]);
        assertEq(supply - pegBTC.totalSupply(), uint256(AMOUNT) * 1e10, "burned");
        reject(address(this), cancelCall(TWIN), IGateway.WithdrawStatusInvalid.selector);
        reject(member, calls[3], IGateway.WithdrawStatusInvalid.selector);
        accept(member, calls[7]);
        check(IGateway.PeginStatus.Claimed, IGateway.WithdrawStatus.Canceled, IGateway.WithdrawStatus.Complete);
        reject(member, calls[7], IGateway.WithdrawStatusInvalid.selector);
        reject(operator, initCall(GRAPH), IGateway.NotWithdrawable.selector);
        accept(member, calls[8]);
        check(IGateway.PeginStatus.Claimed, IGateway.WithdrawStatus.Disproved, IGateway.WithdrawStatus.Complete);
        reject(operator, initCall(GRAPH), IGateway.WithdrawStatusInvalid.selector);
    }

    /// Whether a transaction built for one type also satisfies the checks of another.
    function matches(uint8 built, uint8 claimed) private pure returns (bool) {
        return built == claimed || (built == 1 && claimed == 2) || (built == 2 && claimed == 1)
            || (built == 0 && claimed == 3);
    }

    /// Every dispute transaction under every type, with and without the challenge.
    function disputes() internal {
        open();
        for (uint256 i = 8; i < calls.length; i++) {
            Dispute memory d = decodeDispute(calls[i]);
            uint8 built = uint8(d.kind);
            Parser.BitcoinTx memory none;
            Parser.BitcoinTx memory start = d.start;
            for (uint8 claimed = 0; claimed < 6; claimed++) {
                d.kind = IGateway.DisproveTxType(claimed);
                for (uint256 omit = 0; omit < 2; omit++) {
                    d.start = omit == 1 ? none : start;
                    uint256 snapshot = vm.snapshotState();
                    (bool ok,) = send(member, encode(d));
                    assertEq(ok, matches(built, claimed) && (omit == 0 || claimed != 0), "dispute type");
                    if (ok) disproved(encode(d));
                    vm.revertToState(snapshot);
                }
            }
            d.start = start;
            d.kind = IGateway.DisproveTxType(built);
            if (built == 0 || built == 4) {
                d.index += 1;
                (bool other,) = send(member, encode(d));
                assertFalse(other, "index");
            }
            // Take2 spends connector D and the guardian output but is no dispute.
            (, d.finish, d.finishProof) =
                abi.decode(tail(calls[4]), (bytes16, Parser.BitcoinTx, MerkleProof.BitcoinTxProof));
            (bool take,) = send(member, encode(d));
            assertFalse(take, "Take2 as a dispute");
        }
    }

    /// Compare every status pair and entry with the table evaluated by Lean. A cell holds
    /// success, the withdraw status and the peg-in status after the call.
    function matrix(bytes memory table, uint256 pegins, uint256 withdrawals) internal {
        open();
        accept(operator, initCall(GRAPH));
        assertEq(table.length, 11 * 6 * 7 * 3);
        uint256 at;
        for (uint256 entry = 0; entry < 11; entry++) {
            bytes16 graph = entry == 3 ? OTHER : GRAPH;
            for (uint8 w = 0; w < 6; w++) {
                for (uint8 p = 0; p < 7; p++) {
                    uint256 snapshot = vm.snapshotState();
                    setStatus(keccak256(abi.encode(graph, withdrawals)), w);
                    setStatus(keccak256(abi.encode(INSTANCE, pegins)), p);
                    assertEq(withdrawStatus(graph), w);
                    assertEq(peginStatus(), p);
                    (address from, bytes memory data) = entryCall(entry);
                    (bool ok,) = send(from, data);
                    assertEq(ok, table[at] == 0x01, "success");
                    assertEq(withdrawStatus(graph), uint8(table[at + 1]), "withdraw status");
                    assertEq(peginStatus(), uint8(table[at + 2]), "peg-in status");
                    at += 3;
                    vm.revertToState(snapshot);
                }
            }
        }
    }

    /// Both status fields occupy the lowest byte of the first slot of their record.
    function setStatus(bytes32 slot, uint8 value) private {
        uint256 word = uint256(vm.load(address(gateway), slot));
        vm.store(address(gateway), slot, bytes32((word & ~uint256(0xff)) | value));
    }

    function entryCall(uint256 entry) internal returns (address, bytes memory) {
        if (entry == 0) return (address(0xD), requestCall());
        if (entry == 1) {
            vm.roll(1000);
            return (member, answerCall());
        }
        if (entry == 2) return (member, peginCall());
        if (entry == 3) return (member, postCall(5, OTHER));
        if (entry == 4) return (operator, initCall(GRAPH));
        if (entry == 5) return (address(this), cancelCall(GRAPH));
        if (entry == 6) return (member, calls[2]);
        if (entry == 7) return (address(this), unlockCall());
        if (entry == 8) return (member, calls[3]);
        if (entry == 9) return (member, calls[4]);
        return (member, calls[8]);
    }

    function disproved(bytes memory again) private {
        check(IGateway.PeginStatus.Withdrawable, IGateway.WithdrawStatus.Disproved, IGateway.WithdrawStatus.None);
        reject(member, again, IGateway.AlreadyDisproved.selector);
        reject(member, calls[3], IGateway.WithdrawStatusInvalid.selector);
        reject(member, calls[4], IGateway.WithdrawStatusInvalid.selector);
        reject(operator, initCall(GRAPH), IGateway.WithdrawStatusInvalid.selector);
    }
}
