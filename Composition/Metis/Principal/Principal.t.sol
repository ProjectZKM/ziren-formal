// SPDX-License-Identifier: MIT
pragma solidity 0.8.39;

import {Vm} from "forge-std/Vm.sol";
import {BridgeFixture} from "./BridgeFixture.sol";
import {BridgeCodec as B} from "../contracts/shared/bridge/BridgeCodec.sol";
import {
    AssetKind, AssetTransfer, Envelope, IDispatcher, IOutbox, MessageRange, MessageType, StateOpening
} from "../contracts/shared/bridge/Bridge.sol";
import {L2_OUTBOX, L2_OPERATIONS_VAULT} from "../contracts/l2/system/SystemAddresses.sol";

contract PrincipalTest is BridgeFixture {
    struct Observation {
        uint256 tag;
        uint256 fee;
        address tokenAddress;
        address from;
        address to;
        uint256 amount;
    }

    function _snapshot() private {
        emit log_bytes(abi.encode(
            escrow.lockedERC20(address(token)), token.balanceOf(address(escrow)), rep.totalSupply(),
            address(vault).balance, L2_OPERATIONS_VAULT.balance,
            token.balanceOf(address(this)), token.balanceOf(RETURN), rep.balanceOf(USER), rep.balanceOf(RETURN)
        ));
    }

    function _observe(bool deposit, AssetTransfer memory a) private {
        Vm.Log[] memory logs = vm.getRecordedLogs();
        address sender = deposit ? address(this) : USER;
        bytes32 id = B.messageID(deposit ? em : me, 0, Envelope(sender, MessageType.AssetTransfer, abi.encode(a)));
        Observation memory o;
        bool moved;
        for (uint256 i; i < logs.length; ++i) {
            Vm.Log memory entry = logs[i];
            bytes32 eventId = entry.topics[0];
            if (eventId == keccak256("Transfer(address,address,uint256)")) {
                // The Amsterdam system address also emits Transfer for native value.
                // Native fees are checked against MessageAppended and both vault balances.
                if (entry.emitter == address(type(uint160).max - 1)) continue;
                require(!moved, "multiple transfers");
                moved = true;
                o.tokenAddress = entry.emitter;
                o.from = address(uint160(uint256(entry.topics[1])));
                o.to = address(uint160(uint256(entry.topics[2])));
                o.amount = abi.decode(entry.data, (uint256));
                continue;
            }
            uint256 tag;
            if (eventId == IOutbox.MessageAppended.selector) {
                tag = 1;
                require(entry.emitter == (deposit ? address(hub) : address(outbox)), "wrong outbox");
                require(entry.topics[2] == 0 && address(uint160(uint256(entry.topics[3]))) == sender, "nonce or sender");
                (MessageType kind, bytes memory payload,, uint256 fee) =
                    abi.decode(entry.data, (MessageType, bytes, uint64, uint256));
                require(kind == MessageType.AssetTransfer && keccak256(payload) == keccak256(abi.encode(a)), "payload");
                o.fee = fee;
            } else if (eventId == IDispatcher.MessageExecuted.selector) {
                tag = 2;
            } else if (eventId == IDispatcher.AssetCancelled.selector) {
                tag = 3;
                (uint256 code,) = abi.decode(entry.data, (uint256, uint64));
                require(code == 2, "cancellation");
            } else if (eventId == IDispatcher.PrincipalRefunded.selector) {
                tag = 4;
                require(address(uint160(uint256(entry.topics[2]))) == a.refundRecipient, "refund account");
                require(abi.decode(entry.data, (uint256)) == a.amount, "refund value");
            } else continue;
            if (tag != 1) {
                bool l1Side = tag == 4 ? deposit : !deposit;
                require(entry.emitter == (l1Side ? address(l1) : address(l2)), "dispatcher");
            }
            require(o.tag == 0 && entry.topics[1] == id, "identity");
            o.tag = tag;
        }
        require(o.tag != 0 && moved == (o.tag != 3), "missing log");
        emit log_bytes(abi.encode(deposit, o));
        _snapshot();
    }

    function _send() private returns (AssetTransfer memory a, bytes32 id) {
        bytes32 c = _both(AssetKind.Standard);
        a = AssetTransfer(c, 30, USER, RETURN);
        emit log_bytes(abi.encode(
            c, address(token), address(rep), address(escrow), address(vault), L2_OPERATIONS_VAULT,
            address(this), USER, RETURN
        ));
        _snapshot();
        token.approve(address(escrow), a.amount);
        vm.recordLogs();
        id = hub.sendAsset{value: 17}(a, em, 1);
        _observe(true, a);
    }

    function testDepositRefund() external {
        (AssetTransfer memory a, bytes32 id) = _send();
        MessageRange[] memory ranges = _range(true, 0, address(this), a);
        vm.recordLogs();
        vm.prank(USER);
        l2.cancelAsset(ranges[0]);
        _observe(true, a);
        (bytes32 root, StateOpening memory proof) = _slot(address(l2), _m(id, 0));
        (uint64 h, bytes32 anchor) = _accept(root);
        vm.recordLogs();
        l1.refundAsset(0, address(this), a, h, anchor, proof);
        _observe(true, a);
    }

    function _withdraw() private returns (AssetTransfer memory a, bytes32 id) {
        (a,) = _send();
        MessageRange[] memory ranges = _range(true, 0, address(this), a);
        vm.recordLogs();
        l2.executeMessages(ranges, 0, true);
        _observe(true, a);
        a.recipient = RETURN;
        vm.deal(USER, 13);
        vm.startPrank(USER);
        rep.approve(L2_OUTBOX, a.amount);
        vm.recordLogs();
        id = outbox.sendAsset{value: 13}(a, me, 1);
        vm.stopPrank();
        _observe(false, a);
    }

    function testWithdrawalRefund() external {
        (AssetTransfer memory a, bytes32 id) = _withdraw();
        MessageRange[] memory ranges = _range(false, 0, USER, a);
        vm.recordLogs();
        vm.prank(RETURN);
        l1.cancelAsset(ranges[0]);
        _observe(false, a);
        (bytes32 root, StateOpening memory proof) = _slot(address(l1), _m(id, 0));
        bytes32 origin = _apply(root);
        vm.recordLogs();
        l2.refundAsset(0, USER, a, origin, proof);
        _observe(false, a);
    }

    function testRoundTrip() external {
        (AssetTransfer memory a,) = _withdraw();
        MessageRange[] memory ranges = _range(false, 0, USER, a);
        vm.recordLogs();
        l1.executeMessages(ranges, 0, true);
        _observe(false, a);
    }
}
