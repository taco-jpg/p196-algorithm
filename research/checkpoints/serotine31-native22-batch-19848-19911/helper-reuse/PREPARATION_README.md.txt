# Accepted permutation lemma reuse

## Current status

The isolated revision changes only the proof of `ClausePermutationTransport.clause_eval_of_perm` 和 its required import. It now applies the previously accepted `RupComposition.eval_clause_perm` directly. The theorem statement is unchanged.

All 22 pending action namespace bodies, all 83 endpoint names 和 statement bytes, 和 the other four helper declarations/proofs match the frozen original. The 64 action source presentations remain byte-identical; only the standalone helper presentation changes.

No Lean compilation, official replay, imported audit, solver, Git operation, ref activation, upload, or replacement of the pending gate target occurred during this preparation. Acceptance remains 42 actions / 118 endpoints. The revised combined module remains pending: 22 actions / 83 endpoints. The final planned execution packaging is 43 modules / 64 actions / 201 endpoints.

## Files

- `current/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRupRemaining19848_19909.lean`: revised combined candidate.
- `current/verification_plan.json`: current combined plan, also copied to `current/data/generation_remaining_combined.json`.
- `current/body_equality_report.json`: exact namespace offsets 和 source bindings, also copied to `current/data/remaining_combined_body_equality.json`.
- `current/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRupClausePermutationTransport.lean`: revised standalone helper.
- `current/generate_permutation_transports.py`: same action emitter; only helper-import metadata changes.
- `minimal_delta.json`: the allowed proof/import delta, unchanged action-body hashes, endpoint signature binding, 和 four unchanged helper-proof hashes.
- `source_version_inventory.json`: historical/current mapping of all 65 standalone source presentations 和 the 43-module execution plan.
- `history/original65/`: exact original 65 presentations, relevant plans, 和 source-generation scripts.
- `history/original_pending/`: exact original combined source with SHA256 `669c0ce25d9d18b569da8457bf1664b29f4d19bbf514a6f7321333d25686b491`, original plan, body map, 和 combiner.
- `dependencies/SignedRenaming/`: preserved source/object provenance 和 exact intake receipt.

SignedRenaming's original successful source compilation lacked `-DwarningAsError=true`; the later imported audit used that flag. The preserved provenance retains this qualification. No historical receipt is relabeled.

## Exact preparation command

```bash
python -B /tmp/serotine31-helper-reuse/prepare_revision.py
```

The preparation script reads the unchanged staged source root `/tmp/serotine31-native-bundle` 和 frozen combined root `/tmp/serotine31-pending-combined`. To reproduce in a fresh isolated destination:

```bash
python -B /tmp/serotine31-helper-reuse/prepare_revision.py --output-root /tmp/serotine31-helper-reuse-reproduction
```

Only Python source generation, source concatenation, 和 required byte/hash comparisons run. The current combined generator is unchanged. Input-plan path strings in a reproduction identify that reproduction's actual directory; Lean source bytes remain deterministic.
