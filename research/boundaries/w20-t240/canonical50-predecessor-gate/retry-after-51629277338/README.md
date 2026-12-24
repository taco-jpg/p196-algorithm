# Canonical retry with preserved partial outputs

Status: source reviewed; hosted retry not yet run. P196 remains unresolved.

The exact failed run 51629277338 is retained in attempts/51629277338. Seven fresh modules compiled but have not received official replay. All four SixFourth arithmetic branches are now repaired, and CarryDomain uses the existing literal JointPair cases. Only these two proof bodies change; statements, imports, options and registries stay exact.

After Generic intake, the retry restores 84 complete modules and 588 files without touching the actual ledger. It preserves all 40 prior accepted keys. Acceptance requires 10 first official replays and all 133 endpoint audits. Known same-object prior, failed-attempt and current costs are summed; missing-object failed costs remain separate history. Unknown older costs are not reset.

The restorer passed 20 bounded Python fixtures; integration passed independent source review c4ff6f59 plus AST/YAML/hash checks. The existing 23 Ports fixtures remain mandatory. The successful 5202-byte bundle body is unchanged.

Current main6af02bce has retired the old research refs. The new ci/494839-w20-predecessor-retry-51629277338 ref serves only this concrete CI retry. Root creates the absent ref at a skip-ci staging commit, then activates only the reviewed workflow change with the staging SHA lease. After publishing jobs, reconcile unique work into main and retire the temporary ref with an expected-SHA check. An additional checkpoint parent preserves excluded future mathematics without adding those sources to this gate tree.
