# Completion38 NextFronts proof repair

Original `RootEightPhaseSevenNextFronts` source 7ccad4c5 failed its actual Completion38 compile with the exact log `INTERNAL PANIC: out of memory`. The full original source, builder receipt and complete 30-byte log are preserved under history/. The receipt records exit1, 401.78627596 seconds and 7,864,596 KiB maximum RSS. It has no endpoint audits and no accepted result.

Successor 9a7356fc changes only four proof bodies. The two scalar reductions select the original predicate rows explicitly. Their three impossible rows use the already-supplied bounds and closed inequalities. The two physical pair projections use explicit cases of the actual selected row, retaining the same original B and all whole-word witnesses. All five theorem headers, three predicate definitions, five audit directives, imports, options and every other byte are unchanged.

The original log contains no source location; no precise panic-site attribution is asserted. No resource limit was raised. The successor remains source-only pending independent review and its assigned native gate. No accepted proof was rerun.

The current 2b7b Joint API snapshot is bound separately from the historical c2bd author dependency record. The exact two accepted509 direct API tuples are retained. All 59 source, header, inverse-delta and evidence checks pass; these checks are not Lean compilation.
