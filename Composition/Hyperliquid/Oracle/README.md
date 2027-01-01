# Historical HyperEVM price provenance

`python3 Composition/Hyperliquid/Oracle/probe.py` is a read-only diagnostic
of the public HyperEVM mainnet RPC. It takes roughly a minute and prints
a new observation to stdout. The default check replays the recorded
[observations](mainnet.json) offline. Never use the returned quotes as a
settlement oracle merely because the EVM header has the requested timestamp.

On 1 January 2027 UTC we took the final EVM block strictly before the
second of each [funding record](../mainnet.json). We checked its number,
hash and timestamp, sampled the BTC oracle (`0x807` with asset 0) twice
using that fixed block tag, and bracketed each sample with the Core height
(`0x809`). The oracle words are in tenths of a quote unit per BTC. The
[read precompile documentation](https://hyperliquid.gitbook.io/hyperliquid-docs/for-developers/hyperevm/interacting-with-hypercore)
describes the scaling. The mark (`0x806`) is a different quantity.

All twelve reads were bracketed by heights **later** than the corresponding
funding block. For 04:00 and 06:00 UTC even the price changed on the second
read of the same EVM tag. Agreement on the other four prices cannot establish
historical identity. The probe only characterizes this endpoint and sample.
It does not establish which Core state a particular implementation uses
inside an RPC call. Even a repeatable aligned sample would need confirmation
of the funding transition's pre-state and oracle selection.

No price here feeds the account replay. Its separate comparison uses earlier
validator reports, conditional on rounding. The actual aggregate remains
unknown. Ledger credits are never used to select the price.
