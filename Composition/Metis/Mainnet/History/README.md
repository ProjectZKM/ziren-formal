# Legacy principal reconciliation

These records extend the [three legacy samples](../README.md). The ETH
and Metis standard bridges match the legacy runtime fingerprints at the
sampled endpoints. The [current ERC20 model](../../Principal/README.md)
has separate prefix theorems. Its production status remains **Unknown**.

## Ethereum to Metis

The [LINK lock](../evidence/lock.json) increased escrow and the recorded
deposit by 296317761233803264 base units. The [relay](../evidence/mint.json)
minted exactly that amount to the intended beneficiary. The payer equation
includes an earlier transfer in the Ethereum block.

Two additional [observations](history.json) account for the difference
between escrow and `deposits(LINK,1088,l2LINK)`.

| Ethereum block | Transaction | Incoming LINK base units | Change in deposits |
| ---: | --- | ---: | ---: |
| 23466212 | [0x72c1fd34…](https://etherscan.io/tx/0x72c1fd348ed4657922f825ded503309a40fdd94f2eacd9712d98242aec5957d6) | 10000000000000 | 0 |
| 25055160 | [0x427550a6…](https://etherscan.io/tx/0x427550a695df771a30684574f6031b77b9d56d5cb8f3435a3588fe5a4374fba0) | 1400000000000000 | 0 |

The first transaction created the contract that sent LINK. The second
called the sending contract. Each successful receipt contains one LINK
transfer involving the bridge. The corresponding block query returns
the same movement, no other LINK transfer involving the bridge and no
bridge log. Both balance increases match those amounts exactly. The
opening excess was zero. The two increases sum to 0.00141 LINK, the
full excess before and after the later sampled lock. These measurements
establish the net reconciliation at the sampled boundaries. Sender
intent and any offsetting flows between samples remain unknown.

## Metis to Ethereum

### Confirmed transfer

The [paired records](payment.json) link a [Metis burn at block 23579224](https://andromeda-explorer.metis.io/tx/0x72b6273238d69e25b89fe4e52652b669d5eed4e19984c289b31b73010c9c3f74)
to an [Ethereum payment at block 26746335](https://etherscan.io/tx/0x11632303593ed442c33bb5250ada23b36521a0f34d1bb432903edcf2dc9f12e2).
The Lean decoder reconstructs the message from the burn, checks the
outgoing request and incoming relay with nonce 108487, then checks the
payment and finalization events. The Ethereum relay's proof argument
remains opaque. Its event hash is checked against the observed topic.
The relay proof and message hash computation remain outside the model.

| Measured USDT base units | Before | After |
| --- | ---: | ---: |
| Metis sender | 3419443598 | 0 |
| Metis supply | 1305682246014 | 1302262802416 |
| Ethereum recipient | 0 | 3419443598 |
| Ethereum deposits | 1305682246014 | 1302262802416 |
| Ethereum custody | 1310742248720 | 1307322805122 |

Each block contains exactly one relevant transfer. All five deltas agree
in magnitude. The Ethereum custody excess of 5060002706 USDT base units
remains unchanged. The separate custody check below accounts for it.

### What accounts for the custody difference

[The USDT replay](custody.py) compares the bridge token balance with
`deposits(USDT, domain, remoteToken)` at blocks 26746334 and 26746335.
The balance is shared by multiple keys. Subtracting only domain 1088
and token `0xbb06dca3ae6887fabf931640f67cab3e3a16f4dc` leaves
5,060.002706 USDT at both blocks.

| Ethereum block | Change in USDT | Observed credit |
|---|---:|---|
| 13652939 | 40 | 1088, token `0x7c6b91d9be155a6db01f749217d76ff02a7227f2` |
| 15615129 | 20 | 1, token `0xbb06…f4dc` |
| 18983723 | 5,000 | 59901, token `0xbb06…f4dc` |
| 24255779 | 0.000666 | Direct USDT transfer |
| 24273452 | 0.002040 | Direct USDT transfer |

Each alternate deposit moves its own key from zero to the stated amount.
The three keys retain those amounts on both sides of the payment. The
two direct ERC20 transfers have no corresponding bridge event in their
blocks. Their sum explains the remaining 2,706 base units. No change in the
selected deposits key occurred at any of the five credits.

[Recorded observations](custody.json) bind the five transaction hashes to
the receipts, Transfer logs, calldata, parent hashes and archive calls. The
search sampled historical balance differences, then narrowed unequal
endpoints to adjacent blocks. This explains the measured net difference.
Offsetting flows between observations, the senders' intentions, ownership
of the residual and liabilities outside these keys remain unverified.
The historical proxy and RPC assumptions above apply. This observation
does not establish solvency of any deployed bridge.

Run `python3 Composition/Metis/Mainnet/History/custody.py` for the offline
replay and ten negative controls. Add `--compare` for a read-only RPC check.

### Separate unresolved transfer

The [other USDT withdrawal](../evidence/burn.json) burned 3098420557 units.
The debit and supply reduction match the outbound calldata and request.
The search covers all Transfer events to the requested beneficiary on
Ethereum and to the sender on Metis, including transfers from third
parties. Both roles name the same address in this sample.

| Chain | Inclusive blocks | End in UTC | Recipient balance at both ends | Inbound transfers |
| --- | --- | --- | ---: | ---: |
| Ethereum USDT | 26751422–26757060 | 2027-01-01 11:18:11 | 0 | 0 |
| Metis USDT | 23716896–23721372 | 2027-01-01 11:16:27 | 0 | 0 |

The request for 3,098.420557 USDT carries nonce 108498. The earlier
3,419.443598 USDT payment has nonce 108487 and a different beneficiary.
The new windows start directly after 26756545 and 23720972. The checks
compare parent hashes and observed balances across both joins.

A separate scan of all 113 pages of logs from the Ethereum messenger
`0x081d1101855bd523ba69a9794e0217f0db6323ff` returned three outbound
SentMessage events and no relay events. The same filter at the earlier
payment block reproduces its RelayedMessage log. This check assumes the
same route and event semantics. It cannot exclude other routes or
unlogged attempts. Payment and refund remain **Unknown**.

The Ethereum search begins at the L1 origin reported by the Metis
transaction. The Metis search includes the burn block. Any inbound
transfer requires separate review of its source and message identity.
Payment and refund remain **Unknown**. The amount is unresolved in the
observations. There is no claim about later settlement, different assets,
finality, liveness or a protocol loss. Native fees are outside this ledger.

## Checks

Run from the repository root with the pinned Lean toolchain.

```sh
lake build +Composition.Metis.Mainnet.History.Balance
lake env python3 Composition/Metis/Mainnet/History/verify.py
```

The offline check reuses the existing ABI decoder and verifies the
evidence digest, historical runtimes, log provenance, complete pagination
and a known positive transfer on each chain. Twenty-three adapter mutations
and fifteen kernel controls must fail their respective predicates. The
[proofs](Balance.lean) and concrete replay allow only `propext` and
`Quot.sound`. The five kernel checks require no axioms. The generated
replay and report are in `.work/metis-mainnet/history/`.

To compare fresh archive RPC responses with the stored records, run
`python3 Composition/Metis/Mainnet/History/observe.py` explicitly.
The [adapter](observe.py) queries the two named public archive providers
in ranges of at most 50 blocks, with 114 Ethereum and 90 Metis search
pages. It does not overwrite the evidence. These checks rely on RPC
completeness, honest event reporting, token semantics and the reduction
to recorded fields. No state proofs authenticate those responses.

### Additional search for nonce 108498

[The follow-up observations](extension.json) join the previous endpoints
by parent hash. The block intervals are inclusive. The recipient balance
was zero at both ends of each interval. Neither interval contains an
inbound USDT Transfer to the specified account.

| Chain | Blocks | End in UTC | Pages |
| --- | --- | --- | ---: |
| Ethereum | 26757061–26758107 | 2027-01-01 14:48:47 | 21 |
| Metis | 23721373–23722394 | 2027-01-01 14:48:40 | 21 |

The same Ethereum interval contains two RelayedMessage events.
The successful bridge calls in blocks [26757699](https://etherscan.io/tx/0x14952ee68ed2c7a1c02a7b60cd2377f04947aa49f31dffa9dbd226c51520cc1a)
and [26757700](https://etherscan.io/tx/0xb551d1fd4c2a86e1a9bd6f2859d75e67d7e0f6d98d942c83d49e71474eaaf1f6)
carry nonces 108489 and 108490. Neither identifies the request for
3,098.420557 USDT. Payment and refund remain **Unknown**. The historical
control payment of 3,419.443598 USDT has nonce 108487.

Run `python3 Composition/Metis/Mainnet/History/extension.py` offline.
Add `--compare` to repeat the read-only public queries. The check binds
receipt and log identities and decodes the relay header under the assumed
legacy ABI. It trusts the RPC reduction and does not verify the relay proof,
the message hash or the completeness of responses. It makes no claim about
later blocks or the current ERC20 bridge.
