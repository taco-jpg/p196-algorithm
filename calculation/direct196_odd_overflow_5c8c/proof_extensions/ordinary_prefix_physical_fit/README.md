# Ordinary prefix physical-fit extension

**SOURCE_ONLY_UNCOMPILED. P196 remains undecided.**

The candidate adds five endpoints in `OrdinaryPrefixPhysicalFit.lean.txt` and a complete full5 audit. It replaces the sufficient one-column-per-predecessor fit with exact per-row physical fits, then derives the interval budget `2*n+r+3<=2*W` from the accepted numeric width theorem. For actual196 and `n>=2`, the same bound supplies the required predecessor clock count.

The provider source in `provider/` is an additive successor of source5332 (also selected unchanged in documentation successor97707). Its four new wrappers reuse existing private proofs. The entire 13,405-byte historical baseline, all seven definitions, five public statements and their proofs are preserved verbatim; removing the new wrapper block restores that source exactly. The full9 audit checks all old and new provider endpoints. Baseline copies are retained under `reference/`.

This packet is isolated research source. It does not overwrite the historical provider path, install a Lean module, change a native controller, activate a branch, or claim compilation. The native owner must explicitly select the exact provider source together with the extension when its pending dependency chain is ready.

See `MATHEMATICS.md` for the mathematical statement, derivation and limitations; `foreign_interfaces.json` for complete used foreign theorem headers; and `dependencies.json` for exact provenance. Fifty-eight author source-consistency checks pass, but are not Lean verification.

Research coordination: root owns this extension after repo survey confirmed no competing public per-row-fit exporter. Independent review is pending. Source checkpoint parent aa12e3eb841cc72885cc37ba3c3b1debeb530325 preserves the separate two-row prefix-avoidance work.
