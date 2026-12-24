# Sparse certificate scalability: exact API reuse

Source-level conclusion: later228-row certificates can partition the original sparse checks while deriving the unchanged `rowB` 和 `checkB`. No additional chunk-composition Lean module is needed. The existing pending `SparseCoverage` theorem is the required sparse-to-full-row bridge; it remains uncompiled.

## Shortest reuse route

Keep `C := sparseCertificate rows periods` fixed. For phase `t`, keep the predicate `P entry := nodeAtB C s t (unpackedCode entry.code)` fixed. Each later leaf can assert `(rows t).all P (lo j) (hi j)=true` over the original array. No alternate certificate or copied data is needed.

Stock Lean4.19 `Array.all_iff_forall` extracts the fact for an in-bounds index in a checked range. A coverage premise supplying such a range for every original index then lets `Array.all_eq_true` establish the full array equation. Overlapping ranges are safe; coverage is mandatory. This is ordinary Boolean conjunction composition already present in the library.

If later generated files use explicit chunks, `Array.all_flatten` or `Array.all_append` composes them, provided their flatten/concatenation is proved exactly equal to the original phase array. Every chunk must still evaluate the original global certificate. A chunk-local sparse lookup is not a drop-in replacement.

The existing pending `SparseCoverage.rowB_of_sparseRowB` converts the full sparse equation into the unchanged all19^4-source `rowB`. `checkB_of_sparseRows`, or original `Finite.checkB_of_rows`, then requires all228 rows plus the unchanged original `rootB`.

## Existing fallback 和 pilot reuse

Original `Finite.blockB` 和 `rowB_of_blocks` already divide a dense row by its first two coefficients. Original `Lookup.rowB_congr_at` transports a row result when the source labels, successor labels, 和 complete period lookup agree. Therefore a later accepted original Pilot129 result can be reused for a global certificate with exactly the same129/130 rows 和 periods. The original pilot source/configuration/data were not edited or executed here.

## All physical obligations stay

Every sparse entry invokes the full original `nodeAtB`. Its head condition 和 original19-by-2 `edgeCheckB` are retained. The unchanged `successor?` checks the complete physical moved prefix, while target validity, target-label availability, rank monotonicity, 和 color conditions remain in `edgeTargetB`/`stepB`. Existing `List.all` lemmas would also assemble finer witness leaves, without a new transition evaluator.

Phase227 still targets phase0. All228 equations are required. Unchanged `Soundness.checkB_forces_head` uses all684 actual rows 和 the original683→0 edge; reducing lookup phase modulo228 never identifies actual cap rows.

## Data 和 proof status

The pending lookup-origin/base19 inversion proof handles duplicate or malformed entries without assuming sorting or sufficient search fuel. It checks the actual certificate lookup result, not a convenient rank copied from an entry. Missing-label behavior is unchanged, 和 roots/successor checks remain mandatory.

The stock Array/List APIs are existing Lean4.19 sources. The project source APIs are identified exactly; this audit does not turn the running Finite gate or uncompiled Lookup/SparseCoverage into accepted results. It supplies no numerical row/root/checkB equation or runtime estimate. All copied bodies, original pilot/data byte pins, API signatures, provenance limits, 和 the initial workspace ENOSPC receipt are preserved in the JSON records.

No new Lean wrapper, alternate benchmark, numerical emission, native query, compiler call, or remote ref action occurred.
