// SPDX-License-Identifier: MIT
pragma solidity 0.8.39;

import {BridgeFixture} from "./BridgeFixture.sol";
import {AssetKind, AssetTransfer, MessageRange, StateOpening, DebitStatus, ResultCode}
    from "../contracts/shared/bridge/Bridge.sol";
import {L2_OUTBOX} from "../contracts/l2/system/SystemAddresses.sol";

/// Additional checks against the same deployments and authenticated fixture roots.
contract StandardRefundTest is BridgeFixture {
    function testRecipientRefundAfterBurn() external {
        bytes32 c = _both(AssetKind.Standard);
        AssetTransfer memory a = AssetTransfer(c, 30, USER, RETURN);
        token.approve(address(escrow), 30);
        hub.sendAsset{value: 17}(a, em, 1);
        l2.executeMessages(_range(true, 0, address(this), a), 0, true);
        vm.deal(USER, 13);
        vm.startPrank(USER);
        rep.approve(L2_OUTBOX, 30);
        bytes32 id = outbox.sendAsset{value: 13}(a, me, 1);
        vm.stopPrank();
        assertEq(rep.totalSupply(), 0);
        assertEq(escrow.lockedPrincipal(address(token)), 30);

        MessageRange[] memory rr = _range(false, 0, USER, a);
        vm.expectRevert();
        l1.cancelAsset(rr[0]);
        vm.prank(USER);
        l1.cancelAsset(rr[0]);
        (ResultCode code,) = l1.result(id);
        assertEq(uint8(code), uint8(ResultCode.CancelledByRecipient));
        l1.executeMessages(rr, 0, false);
        assertEq(escrow.lockedPrincipal(address(token)), 30);

        (bytes32 state, StateOpening memory p) = _slot(address(l1), _m(id, 0));
        bytes32 origin = _apply(state);
        l2.refundAsset(0, USER, a, origin, p);
        assertEq(rep.totalSupply(), 30);
        assertEq(rep.balanceOf(RETURN), 30);
        assertEq(uint8(outbox.debit(id)), uint8(DebitStatus.Refunded));
        vm.expectRevert();
        l2.refundAsset(0, USER, a, origin, p);
        assertEq(rep.totalSupply(), 30);
        assertEq(escrow.lockedPrincipal(address(token)), 30);
    }
}
