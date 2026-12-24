# Direct35 candidate intake source-summary adaptation

This source-only packet extends the existing candidate intake helper at commit e47f6e256bc296b0f937af2b5c79c4fba6da69ea. It accepts the structured `source_union_lean_gate` source record only after validating its complete binding through the unchanged, pinned source-union guard.

The accepted evidence is the actual NativeClosureFactoring five-module / 35-endpoint report from source commit 2ad2c8b410ea7ea0a1948ad1230347da7089112c. Its report SHA256 is ebf278d043ec46d3600922adecdcb6023be58ec4f66afeb1f6da14a63ba1d7ea. The exact logged semantic-audit summary remains bound as separate original evidence; no semantic comparison is repeated.

## Scope

- Every ordinary native source path/hash check is preserved.
- The complete structured binding 和 summary must match their canonical JSON bytes, including numeric/Boolean types.
- Both original proof-evidence JSON files are retained in the resulting candidate package.
- The original terminal rejection, candidate validation, exporter identity, canonical Boolean checker, generated theorem 和 gate specification are unchanged.
- No actual or synthetic candidate is included. No exporter, native record checker, Lean compiler, proof replay, solver or constructor query was invoked for this adaptation.

The retained metadata controls passed two valid cases 和 rejected 15 malformed cases. The control receipt records their exact source hashes. The first draft is retained under `history/`; the final source additionally rejects a Boolean substituted for a numeric summary value.

## Existing sufficient certificate route

The unchanged exporter SHA256 42e484edf6dcf2d6345e4aec3c24aeafbd2f9bd2e7d90745ff92c8d5b243802d emits exactly one candidate module with `.checked` 和 `.decimal196` endpoints. The latter invokes the existing `Agent104.DFASafety.checkBooleanCertificate196_sound` theorem. The complete source-bound route inventory is `route_map.json`.

Actual use requires a completed `CANDIDATE_EXACT_CHECK_PASSED` run. The command has the existing interface:

```text
python prepare_actual_candidate_source_union.py --workspace WORKSPACE --run-dir COMPLETED_RUN --record-checker PINNED_RECORD_CHECKER --record-checker-sha256 REVIEWED_SHA256 --exporter PINNED_EXPORTER --canonical-root EXACT_CANONICAL_CHECKOUT --output-dir NEW_EVIDENCE_DIRECTORY
```

The new metadata fixture has no terminal or candidate, so it cannot satisfy this command's acceptance contract. No candidate module or canonical proof gate has been created. The source change remains subject to the requested independent review.
