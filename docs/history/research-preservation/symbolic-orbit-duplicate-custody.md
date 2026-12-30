# Frozen CP162 duplicate evidence custody

The [compact exact Git custody manifest](frozen-duplicate-custody-manifest.json) replaces 90 redundant physical archived copies from closed CP162 attempts. Their exact original paths, file modes, Git blobs, SHA-256 hashes and lengths remain in the manifest. Every removed file has an identical retained physical Git blob elsewhere in the current checkout. Original summary/result/failed/uninvoked status and all current native inputs are unchanged. Every compacted path came from a terminal `INCOMPLETE_OR_FAILED` full-originals packet; this is archival packaging, not proof acceptance or a fresh native execution.

The source [immutable custody tag](https://github.com/taco-jpg/p196-algorithm/tree/0d83341252c10cd8648628beb419f62e83c37ae7) identifies the exact original bytes. The repository's historical checkpoint audit independently checks unchanged original manifest rows against the retained source revision. To recover the entire selected original path set in a new external directory:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/2fda-native-symbolic/frozen-duplicate-custody-manifest.json /tmp/cp162-frozen-originals
```

All original status files and linked original providers remain in place. Do not activate an old attempt from this retrieval receipt.
