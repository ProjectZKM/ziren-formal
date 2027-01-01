# Reviewing generated changes

The repository sets `linguist-generated=true` for individually registered,
automatic outputs. This lets GitHub collapse their diffs. The files remain
available for review. Other files keep their normal Git behavior.

The policy excludes assumptions, mixed files, templates and untracked samples.
Changes to extraction code, hand-reviewed models, proofs and
new files remain visible. After changing a producer, inspect the results
before refreshing the attribute list.

```sh
python3 tools/generated/changes.py --base origin/main --head HEAD
python3 tools/generated/changes.py --base origin/main --json
python3 tools/generated/changes.py --write
python3 tools/generated/changes.py
python3 tools/generated/test_changes.py
```

The summary compares committed inputs and outputs. It reports changes even
when a modified generator produces identical bytes. The digests are computed
from the files of the two revisions. When an optional sample is absent from a
revision, its digest is `null` in JSON and `-` in the text summary. Its recovery
pin remains in the inventory. Run the inventory and regeneration checks
separately to verify the contents. In a Git checkout the attribute check asks
Git for the effective attributes on every tracked file. In a source archive it
compares the root rules with the exact expected text.
