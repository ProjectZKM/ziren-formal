# Take1 maturity

Take1 is the happy path. It spends the peg-in output and all four Kickoff
connectors, so it races every spend listed for it in the
[graph results](../Graph/README.md#results). The race starts when Kickoff confirms.

## Extraction

The [graph extractor](../Graph/src/sequence.rs) follows each input of the
[Take1 constructor](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/transactions/take1.rs#L57-L138)
through its connector, leaf and stored delay to the timelock configuration. The
[generated module](Extraction.lean) holds the transaction version and the five raw
sequence values. Input 1 carries `connector_a`. The other four carry the final
sequence. The extractor also requires the CSV operand in the leaf script to be the
same stored delay as the input sequence.

## Results

[Proofs.lean](Proofs.lean) interprets the sequences with the height-based rules of BIP68.

- `delays` and `bip68_iff` show for every accepted configuration that relative-lock
  enforcement puts Take1 at least `take1_timelock_blocks` after Kickoff. No other
  input delays it.
- `after_kickoff` shows that a spend strictly inside one action window after Kickoff
  confirms before Take1 can. `tight` shows that the policy admits a delay of exactly
  one action window.
- `after_response` uses the upstream response model described below. On every network
  with a safety block, each accepted configuration leaves Take1 invalid until after
  the last response.
- `after_observation` covers a more conservative allowance, one block to observe the
  event and then a full action window including safety. It needs a delay of at least
  the action window plus two blocks.

## Response model

The upstream specification
[ChallengeBroadcast.tla](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/audit/tla/ChallengeBroadcast.tla#L31-L44)
models the race between Challenge and Take1 on connector A. The challenger first looks
within `reaction_blocks - 1` blocks of Kickoff, and a broadcast at tip `p` confirms in
blocks `p + 1` to `p + 1 + inclusion_blocks`. The last confirmation is therefore
Kickoff plus reaction plus inclusion. The safety blocks remain as an allowance for
reorganizations and transient failures. A tie in the same block goes to Take1.

| Network | Last response | Action window | Default `connector_a` | Beyond the window |
|---|---|---|---|---|
| Bitcoin | 12 | 18 | 144 | 126 |
| Testnet, Testnet4 | 4 | 6 | 6 | 0 |
| Signet | 2 | 3 | 6 | 3 |
| Regtest | 1 | 1 | 2 | 1 |

The claim [`bitvm_take1_response`](../../../../Claims/Take1.lean) proves that a spend
confirmed by the last response excludes Take1. It covers every accepted configuration
on the first three rows and the default on all of them. This agrees with the upstream
invariant `UnbackedKickoffChallenged`, which TLC checks for the default and the
smallest accepted value. Regtest has no safety block. Its default is above the last
response, while its smallest accepted delay of one block permits a tie.
`bitvm_take1_regtest` states both facts. The upstream specification leaves that
smallest value out for the same reason.

`bitvm_take1_margin` states the last column of the table. The window for the
[Assert deadline](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/bitvm-gc/src/timelocks.rs#L107-L113)
is built differently. It counts the first block of observation and a strict final
block in addition to two full action windows, so its margin is larger.

Other upstream specifications touch Take1 in narrower ways. `TransactionGraph` checks
that the default `connector_a` is at least the action window. `DisproveSettlement`
takes as given that Take1 excludes every disprove, and `BridgeSafety` starts from a
confirmed WatchtowerChallengeInit, which excludes Take1. This repository does not run
ChallengeBroadcast.

The Lean result assumes the confirmation height of the competing spend. It covers
neither the decision to broadcast nor fees and relay.

## Reproduction

```sh
make check-bitvm-take1
```

The [check](check.py) compares fresh extraction with the stored module, audits the
theorems, changes the pinned Rust source in three places and requires `delays` to
fail for each, and requires the extractor to stop on four unsupported changes. It
also removes the lower bound on `connector_a` from the extracted validator, which
must break `accepted`. Use `--write` after a reviewed source update.
