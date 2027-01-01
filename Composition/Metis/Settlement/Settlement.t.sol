// SPDX-License-Identifier: MIT
pragma solidity 0.8.39;

import {BridgeFixture} from "./BridgeFixture.sol";
import {AssetKind, AssetTransfer, IDispatcher, MessageRange, StateOpening, ResultCode}
    from "../contracts/shared/bridge/Bridge.sol";
import {L2_OUTBOX} from "../contracts/l2/system/SystemAddresses.sol";

/// Test inputs consist only of direction and action order. The harness reads
/// every result and balance directly from the fixture contracts.
abstract contract Settlement is BridgeFixture {
    uint256 private constant AMOUNT = 30;

    function _send(bool deposit) private returns (AssetTransfer memory t, bytes32 id) {
        bytes32 c = _both(AssetKind.Standard);
        t = AssetTransfer(c, AMOUNT, USER, RETURN);
        token.approve(address(escrow), AMOUNT);
        id = hub.sendAsset{value: 17}(t, em, 1);
        if (deposit) return (t, id);

        l2.executeMessages(_range(true, 0, address(this), t), 0, true);
        t.recipient = RETURN;
        vm.deal(USER, 13);
        vm.startPrank(USER);
        rep.approve(L2_OUTBOX, AMOUNT);
        id = outbox.sendAsset{value: 13}(t, me, 1);
        vm.stopPrank();
    }

    function _destination(bool deposit) private view returns (IDispatcher) {
        return deposit ? IDispatcher(address(l2)) : IDispatcher(address(l1));
    }

    function _tryRefund(bool deposit, bytes32 id, AssetTransfer memory t) private returns (bool) {
        IDispatcher dst = _destination(deposit);
        (ResultCode status,) = dst.result(id);
        // No cancellation opening is available until the recipient cancels.
        // An early attempt submits empty evidence to the real refund entry.
        StateOpening memory proof;
        uint64 h;
        bytes32 anchor;
        if (status == ResultCode.CancelledByRecipient) {
            bytes32 root;
            (root, proof) = _slot(address(dst), _m(id, 0));
            if (deposit) (h, anchor) = _accept(root);
            else anchor = _apply(root);
        }
        if (deposit) {
            try l1.refundAsset(0, address(this), t, h, anchor, proof) { return true; }
            catch { return false; }
        }
        try l2.refundAsset(0, USER, t, anchor, proof) { return true; }
        catch { return false; }
    }

    function _record(bool deposit, bytes32 id, bool ok) private {
        (ResultCode status,) = _destination(deposit).result(id);
        emit log_bytes(abi.encode(
            ok, deposit ? hub.debit(id) : outbox.debit(id), status,
            escrow.lockedERC20(address(token)), token.balanceOf(address(escrow)), rep.totalSupply(),
            token.balanceOf(RETURN), rep.balanceOf(USER), rep.balanceOf(RETURN)
        ));
    }

    function play(bool deposit, bytes memory steps) internal {
        (AssetTransfer memory t, bytes32 id) = _send(deposit);
        _record(deposit, id, true);
        IDispatcher dst = _destination(deposit);
        MessageRange[] memory ranges = _range(deposit, 0, deposit ? address(this) : USER, t);
        for (uint256 i; i < steps.length; ++i) {
            uint8 op = uint8(steps[i]);
            bool ok;
            if (op < 2) {
                try dst.executeMessages(ranges, 0, op == 0) { ok = true; }
                catch { ok = false; }
            } else if (op == 2) {
                vm.prank(t.recipient);
                try dst.cancelAsset(ranges[0]) { ok = true; }
                catch { ok = false; }
            } else {
                require(op == 3);
                ok = _tryRefund(deposit, id, t);
            }
            _record(deposit, id, ok);
        }
    }
}
