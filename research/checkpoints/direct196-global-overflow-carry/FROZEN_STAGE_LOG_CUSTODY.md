# Exact frozen stage-output custody

The [exact Git custody manifest](frozen-stage-logs-custody-manifest.json) compactly retains 57 duplicate historical output logs in this inactive research packet, including 57 originally present zero-length logs. The original command, output SHA-256 and exit state are independently preserved by each unchanged stage receipt and recorded in the manifest. Original observed exit codes and counts: -9: 1, 0: 56. A present original empty output is not evidence of an uninvoked stage; neither a failed stage nor successful historical exit is reclassified. No new proof acceptance is claimed. All linked files, commands, status receipts and original research/source material remain in place. Every removed blob has an identical retained physical copy.

Restore only in a fresh external directory, keeping the original full repository-relative paths:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/direct196-global-overflow-carry/frozen-stage-logs-custody-manifest.json /tmp/direct196-global-overflow-carry-frozen-originals
```

The existing retained [exact Git source](https://github.com/taco-jpg/p196-algorithm/tree/0d83341252c10cd8648628beb419f62e83c37ae7) supplies all original bytes. Do not rerun or activate archived work from this custody receipt.

## Additional exact inactive archived source copies

The [additional exact custody manifest](frozen-source-snapshot-custody-manifest.json) consolidates 56 original duplicate historical source/stage snapshots (172,715 original payload bytes). The exact original terminal summary, archive or stage receipt remains in place; each removed archived byte stream has another identical retained physical copy, and all maintained human links, current inputs and active Lean modules remain unchanged. Generated inventory links are regenerated from current physical sources. The original paths can be restored exactly. No fresh proof acceptance is claimed.

Restore only in a fresh external directory, keeping the original full repository-relative paths:

```sh
python3 -B tools/prepare_git_evidence_refs.py --repo . --fetch-missing
python3 -B tools/git_evidence_reuse.py --repo . restore research/checkpoints/direct196-global-overflow-carry/frozen-source-snapshot-custody-manifest.json /tmp/direct196-global-overflow-carry-frozen-originals
```

The existing retained [exact Git source](https://github.com/taco-jpg/p196-algorithm/tree/0d83341252c10cd8648628beb419f62e83c37ae7) supplies all original bytes. Do not rerun or activate archived work from this custody receipt.
