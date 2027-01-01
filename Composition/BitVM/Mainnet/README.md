# BitVM reference contract builds

Run `python3 Composition/BitVM/Mainnet/test_templates.py` to check the
local template substitutions, source revision and reference signatures.
The [builder](build.py) uses the pinned Foundry project. These are
reference builds for protocol testing. There is no deployment prerequisite.

The [historical query](historical.json) retains only the original event
filter, scope and empty response for offline regression. It has no role
in protocol safety or in the [native receipt audit](../../GOATNative/README.md).
