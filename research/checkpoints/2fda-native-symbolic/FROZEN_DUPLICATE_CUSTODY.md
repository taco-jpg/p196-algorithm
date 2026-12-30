# Frozen CP162 duplicate evidence custody

The [compact exact Git custody manifest](frozen-duplicate-custody-manifest.json) replaces 90 redundant physical archived copies from closed CP162 attempts. Their exact original paths, file modes, Git blobs, SHA-256 hashes and lengths remain in the manifest. Every removed file has an identical retained physical Git blob elsewhere in the current checkout. Original summary/result/failed/uninvoked status and all current native inputs are unchanged. Every compacted path came from a terminal `INCOMPLETE_OR_FAILED` full-originals packet; this is archival packaging, not proof acceptance or a fresh native execution.

The source [immutable custody tag](https://github.com/taco-jpg/p196-algorithm/tree/0d83341252c10cd8648628beb419f62e83c37ae7) identifies the exact original bytes. The repository's historical checkpoint audit independently checks unchanged original manifest rows against the retained source revision. To recover the entire selected original path set in a new external directory:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/2fda-native-symbolic/frozen-duplicate-custody-manifest.json /tmp/cp162-frozen-originals
```

All original status files and linked original providers remain in place. Do not activate an old attempt from this retrieval receipt.

## Second frozen-duplicate batch

The [second exact custody manifest](frozen-duplicate-custody-batch2-manifest.json) replaces a further 322 redundant archived copies (70,461,092 payload bytes). This includes 202 originally present zero-length stage logs, each explicitly pinned in its retained stage receipt and target result with recorded execution status and exit code. An empty output is not inferred to mean uninvoked; ambiguous or absent stage observations were not compacted. The original status, stage receipt, result and terminal summary remain physical, as do current native inputs and linked historical source providers. Every removed blob still has a retained identical physical copy. Restore the second batch separately to a fresh external directory:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/2fda-native-symbolic/frozen-duplicate-custody-batch2-manifest.json /tmp/cp162-frozen-originals-batch2
```

## Third frozen-duplicate batch

The [third exact custody manifest](frozen-duplicate-custody-batch3-manifest.json) replaces another 99 redundant physical archival copies (3,580,766 payload bytes). This includes 81 exact duplicate terminal result receipts; status, target, recorded proof invocation field, stage statuses and exact physical duplicate locators are explicitly recorded per original path. The remaining physical result receipt is byte-identical. All result/stage receipts that support prior compacted empty logs remain physical, as do terminal summaries, current inputs and linked source files. The 8 additional present-empty stage logs each retain their own exact stage and result receipts. No status is inferred from empty output, and no proof acceptance is repeated.

There are 21 pre-existing generic historical manifest rows checked against the exact original retained tree. The other selected paths did not have a generic manifest-row check in the previous canonical audit; their complete exact original identities are now independently checked by the new Git custody manifest. To recover this batch at its original logical paths, use a fresh external directory:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/2fda-native-symbolic/frozen-duplicate-custody-batch3-manifest.json /tmp/cp162-frozen-originals-batch3
```

## Fourth frozen-duplicate batch

The [fourth exact custody manifest](frozen-duplicate-custody-batch4-manifest.json) replaces 17 duplicate archived original copies from the closed GLOBAL002 failed physical recovery and publication010 failed/deferred packets (7,833,589 original payload bytes). The original failed/uninvoked receipts remain physical, as do two linked GLOBAL002 source/integration records, current runtime inputs, and the exact physical duplicate for every compacted file. The status receipts record zero proof invocations; this does not promote any result.

Restore only in a fresh external directory, keeping the original full repository-relative paths:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/2fda-native-symbolic/frozen-duplicate-custody-batch4-manifest.json /tmp/2fda-native-symbolic-frozen-originals
```

The existing retained [exact Git source](https://github.com/taco-jpg/p196-algorithm/tree/0d83341252c10cd8648628beb419f62e83c37ae7) supplies all original bytes. Do not rerun or activate archived work from this custody receipt.

## Fifth frozen-duplicate batch: complete closed subtrees

The [fifth exact custody manifest](frozen-duplicate-custody-batch5-manifest.json) replaces 289 redundant historical intake/result metadata copies (1,970,876 original payload bytes). The [complete subtree index](closed-subtree-completeness-manifest.json) independently checks the exact original recursive Git tree, identity, file count and terminal receipt for 3 fully compacted subtrees (31 original paths). Other roots are partial exact duplicate compactions only: every unique or last retained physical byte copy remains present. The exact results and archived status/intake metadata are recoverable; original terminal summaries, archive receipts and explicit failed/unstarted/zero-native observations remain physical and unchanged. No active or latest runtime inputs, linked source providers, or new proof acceptance are changed. The zero-native attempt is still recorded as never invoked.

Restore all fifth-batch original paths separately to a fresh external directory:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/2fda-native-symbolic/frozen-duplicate-custody-batch5-manifest.json /tmp/cp162-frozen-originals-batch5
```

The per-file manifest verifies every original payload byte; the completeness index additionally rejects omitted original subtree paths and changed status receipts.

## Sixth frozen-duplicate batch: archived source and custody copies

The [sixth exact custody manifest](frozen-duplicate-custody-batch6-manifest.json) consolidates 304 redundant frozen historical copies (5,208,141 original payload bytes). Of those, 237 are original inactive `.lean.txt` source copies with a physically retained exact counterpart; their only prior Markdown links were in the generated formalization catalog. The regenerated catalog records the remaining physical sources. All maintained historical links, active `.lean` sources and live runtime inputs remain unchanged. The manifest restores every original path and exact byte without any new proof claim.

The [complete custody subtree index](closed-custody-subtree-completeness-manifest.json) independently verifies 5 entire older closed custody directories (50 original paths) against original Git tree identity, recursive inventory and unchanged terminal status/archive receipts. Other custody roots are partial duplicate-only compactions: all unique or last physical copies remain. The latest local050/051 inputs and any actual linked or active consumer paths are excluded.

Restore all sixth-batch originals separately in a fresh external directory:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/2fda-native-symbolic/frozen-duplicate-custody-batch6-manifest.json /tmp/cp162-frozen-originals-batch6
```

## Additional exact inactive archived source copies

The [additional exact custody manifest](frozen-duplicate-custody-batch7-manifest.json) consolidates 78 original duplicate historical source/stage snapshots (1,250,892 original payload bytes). The exact original terminal summary, archive or stage receipt remains in place; each removed archived byte stream has another identical retained physical copy, and all maintained human links, current inputs and active Lean modules remain unchanged. Generated inventory links are regenerated from current physical sources. The original paths can be restored exactly. No fresh proof acceptance is claimed.

Restore only in a fresh external directory, keeping the original full repository-relative paths:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/2fda-native-symbolic/frozen-duplicate-custody-batch7-manifest.json /tmp/2fda-native-symbolic-frozen-originals
```

The existing retained [exact Git source](https://github.com/taco-jpg/p196-algorithm/tree/0d83341252c10cd8648628beb419f62e83c37ae7) supplies all original bytes. Do not rerun or activate archived work from this custody receipt.
