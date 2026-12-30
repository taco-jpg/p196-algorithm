# Terminal16HighTailCut proof-context repair

Status: SOURCE_ONLY_UNCOMPILED_UNREPLAYED. Independent source/API review is pending.

## Observed failure

Fresh4 run 51818093897, job 160198416942, source commit db951be25c4c38aeab6a19d9e3a9d8d675e3803b, timed out while compiling P196.W20ScalarT240.Terminal16HighTailCut. The authenticated original compiler cost is 1200.150590535 seconds. Its prebuild receipt has zero completed rows; canonical verification did not start. This cost stays attached to original source 39bbf01c3e2d2581e49b4bdfd7509d2b4492b908.

The exact theorem or tactic at the timeout is unknown. The original full log is c4483d40b41941c39cfab8fe3d43433870e62217; it was not acquired again. The already authenticated evidence receipt is cb35a46ddf6ca9ffab11cd82e877dde3797034ac.

## Change

The public proof previously invoked omega 23 times in a context containing independent coefficient-domain disjunctions and accumulated row, crop and carry equations. Six new private arithmetic helpers isolate only the relevant natural-number hypotheses. Closed finite arithmetic uses decide after explicit coefficient case splits. A bounded offset lemma and Nat transitivity discharge length and crop obligations. The public proof now contains no omega invocation.

All 19 original statement types, 18 complete original private declarations, six imports and every option remain byte-identical. The public endpoint and its cap, width, prefix and carry hypotheses are unchanged. Existing scalar proofs and original-row equations remain exact. Both coefficient-nine crossings retain their actual carry correlations.

The full source restores byte-for-byte by reversing the 23 recorded public-proof replacements and removing the six new private helpers. No public premise, endpoint, axiom, admission or resource increase is introduced.

## Verification boundary

Original maxHeartbeats 8000000, maxRecDepth 100000 and the native 1200-second / 6-GiB limits remain unchanged. This packet contains only source comparison, mathematical/API inspection and immutable metadata. No Lean compile, kernel replay, axiom audit, fixture, scalar diagnostic, archive pass, cache/ledger operation or ref action was performed. Broad tactic contexts are a plausible cost contributor; no exact timeout location, measured speedup or native acceptance is claimed.

The unchanged original source, successor, complete reversible map and authenticated original failure identities are retained. LOCAL byte validation and any REMOTE publication are distinct records.
