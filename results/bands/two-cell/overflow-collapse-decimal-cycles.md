# All-radix two-cell cyclic bulk collapse
**LEAN-VERIFIED.** Converts `reports/obstructions/band-renewal/two-cell-overflow-bulk-collapse.md` and the overlapping period-two bulk obstruction in `reports/periodic/bulk/exact-maps-and-obstructions-paper.md` and `reports/periodic/bulk/spatial-periods-one-through-four-paper.md`.
For every radix `b >= 2`, actual opposing cyclic carries and the exact overflow-shifted pair update force every two-cell bulk to become uniform at its first overflow.
Uniformity then holds for all later times under either overflow bit; no cycle containing overflow returns a primitive two-cell bulk.
For decimal nonuniform rows, exactly three ten-cycles and two thirty-cycles exhaust all recurrent states, as in REPORT_204 Theorem 3 and REPORT_214 Section 4.2.
The proof connects actual cyclic-carry edges to doubling modulo 99, disjoint coverage of all 90 nonuniform recurrent rows, arbitrary-length paths, and exact return-time divisibility.
The proof includes carry existence, nonneutral uniqueness, both neutral carry choices, the exact carry-sum formula, and the no-overflow doubling formula.
The lower and upper digit streams are identified with the repository's existing schoolbook normalizer.
Scope: stationary cyclic bulk only. No finite integer realization, moving interface exclusion, finite-template run-count bound, period-three/four classification, or decimal Lychrel number is claimed.
Modules: `lean/P196/Periodic/Bulk/TwoCell/{Main,DecimalCycles}.lean`. Registry: `lean/registry.d/periodic/bulk/two-cell/TwoCell.json`.
Primary endpoints: `PaperTwoCell.overflow_collapse`, `PaperTwoCell.uniform_forever_after_overflow`, `PaperTwoCell.no_primitive_growing_cycle`.
Cycle endpoints: `PaperTwoCell.DecimalCycles.recurrent_iff`, `PaperTwoCell.DecimalCycles.closed_path_classification`, `PaperTwoCell.DecimalCycles.bulk_returns_iff`.
