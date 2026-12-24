# Complete aligned bulk fixed-point classification
**LEAN-VERIFIED.** Converts `reports/periodic/bulk/exact-maps-and-obstructions-paper.md`, Theorem 2, and `reports/periodic/bulk/spatial-periods-one-through-four-paper.md`, Section 3.
In every radix `b >= 2`, the exact opposing schoolbook carries and fixed bulk equation admit exactly three constant rows: `0`, `b-1`, and `2(b-1)`.
Both directional carry streams must be constant; the neutral row `b-1` requires opposite carry bits.
The classification is an iff with explicit witnesses, for arbitrary integer-indexed rows and every fixed mirror shift, including overflow shifts 0 and 1.
Thus every spatial period is covered; periodicity is not needed in the proof. The decimal constants are `0`, `9`, `18`.
Normalization bridge theorems identify the local digits and carries with the repository's schoolbook normalizer.
Scope: aligned stationary bulk fixed points. No finite integer realization, rotated return, multi-step-cycle exclusion, moving interface result, or decimal Lychrel number is claimed.
Module: `lean/P196/Periodic/Bulk/BulkFixedPoints/Main.lean`. Registry: `lean/registry.d/periodic/bulk/bulk-fixed-points/BulkFixedPoints.json`.
Primary endpoints: `PaperBulkFixedPoints.classification_iff`, `PaperBulkFixedPoints.neutral_requires_opposite`, `PaperBulkFixedPoints.decimal_classification`.
