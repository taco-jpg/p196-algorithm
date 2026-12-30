# Exact scalar-suffix padding and conditional removal

Status: LEAN-VERIFIED at source `560f40bcedc6988bb15170594e1d8bf4e996e5e9` in [run51534998728](https://github.com/taco-jpg/p196-algorithm/actions/runs/51534998728), with the [exact canonical receipt](../../research/W20ScalarT240ScalarSuffix/verification.json).

For every actual positive-width edge A -> B at phase t, appending scalar(t) to A and scalar((t+1)%240) to B preserves the original complete edgeB at width W+1. Conversely, such a padded edge implies the original W-edge when the actual low exit of A is scalarCarry(t). Both actual normalization exits, coefficient bounds, consumed outer border and both crop cases remain.

The key identity is rawWindow(W+1,t,A++[s_t]) = rawWindow(W,t,A)++[s_next], under the matched actual carry premise. The proof reuses the existing gauge raw-window/normalization adapters and scalar arithmetic; it does not replace physical carries by independent witnesses.

At cycle level every accepted240-row cap can be padded. All-phase matching permits removal of its known scalar tail. Therefore a cap minimal among all accepted widths must have an even phase with a mismatched actual carry immediately before that tail. Existing caps_odd_tail_carry excludes odd phases; existing caps_width_two ensures the retained width is positive. The argument retains all240 independent words and their genuine239-to0 edge.

The minimality statement is conditional. It does not prove that any cap exists, that every tail can be removed, or that all widths are excluded. P196 remains unresolved.

## Source and reuse

- [ScalarSuffix.lean](../../../lean/P196/ScalarCapChecks240/ScalarSuffix.lean)
- [Registry](../../../lean/registry.d/W20ScalarT240ScalarSuffix.json)
- [Source-bound changed-only verification](../../research/W20ScalarT240ScalarSuffix/verification.json)
- [Original complete draft](https://github.com/taco-jpg/p196-algorithm/tree/a444c351d452e242e2bf411b66fbea6dd85908de/research/checkpoints/4363-t240-scalar-suffix) at commit `a444c351d452e242e2bf411b66fbea6dd85908de`.
- Gauge dependency: exact mathematical source55b9d8fc, original full gate51529832744; canonical migrationeba64e89.
- Existing Tail/ExceptionalHead canonical source is inherited from maina65672f0.
- Coordination: [issue481/comment8024117521](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8024117521).

Only the six listed new endpoints are claimed by this package. Dependency verification does not by itself verify this source. The repository's unchanged verifier, official kernel replay, standard-axiom audit, generated catalog and reference gates determine publication readiness.

The [first failed log](../../research/W20ScalarT240ScalarSuffix/failed-attempt1-job.log), [second failed log](../../research/W20ScalarT240ScalarSuffix/failed-attempt2-job.log), [repair history](../../research/W20ScalarT240ScalarSuffix/repair-history.json), and [second repair](../../research/W20ScalarT240ScalarSuffix/repair2.json) preserve the earlier unsuccessful elaborations. Their pending statuses describe those historical attempts. The [semantic reconciliation](../../research/W20ScalarT240ScalarSuffix/semantic-review-reconciliation.json) records unchanged public statements and the accepted repairs; the [main reconciliation](../../research/W20ScalarT240ScalarSuffix/main-reconciliation.json) records preparation provenance separately from the successful source-bound receipt.
