# Exact frozen source and stage-output custody

The [exact Git custody manifest](frozen-source-stage-custody-manifest.json) consolidates 20 duplicate historical source/stage snapshots (34,525 original payload bytes) in this documented inactive Lean checkpoint. Original compile/replay receipts, command, observed exit codes, source/output hashes, and remaining unique original bytes are unchanged. Every removed original blob has an exact retained physical copy. Empty recorded outputs remain distinct from uninvoked stages; this packaging neither reruns native work nor certifies a new theorem.

Restore only in a fresh external directory, keeping the original full repository-relative paths:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/ordinary-temporal-carry/frozen-source-stage-custody-manifest.json /tmp/ordinary-temporal-carry-frozen-originals
```

The existing retained [exact Git source](https://github.com/taco-jpg/p196-algorithm/tree/0d83341252c10cd8648628beb419f62e83c37ae7) supplies all original bytes. Do not rerun or activate archived work from this custody receipt.
