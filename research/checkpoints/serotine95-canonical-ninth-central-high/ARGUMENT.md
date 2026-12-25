# Canonical ninth-prefix central high coefficient

Status: paired Lean source/audit at d1dcc287ab27cd955e0082737929e0aca9b9f773. Native compilation 和 independent source review are pending. Original196 remains unresolved.

## Statement

The new endpoint is `P196.Actual196NongrowthAdjacency.OuterElevenNineActual196NinthPrefixWidth.actual196_nine_step_ninth_prefix_central_high`. It preserves the exact original8/622-byte callers 和 concludes:

```lean
19 ≤ W 0 ∧ ∃ i, 9 ≤ i ∧ i + 9 < W 0 ∧
  10 ≤ columnSum (D 0) (W 0) i
```

All original exact clock/head/terminal premises remain explicit. No high coefficient, width bound, firstness assumption or new selector is supplied by the caller.

## Existing information on the SAME initial row

The previously composed canonical ninth endpoint supplies coefficients6,7,8 equal9. The retained Actual1 endpoint supplies the singleton tuple containing initial coefficients3 和4, coefficient2=9, coefficient5=1 和 reflected-sixth carry1. The original heads supply coefficients0,1 equal7,4. Thus the first9 coefficients are [7,4,9,9,9,1,9,9,9], all≤9, while carry at W0-6 equals1.

The actual canonical witness supplies reflection through the unchanged canonical_admissible provider. All calls use the identical T,D,W history.

## New argument

There must be an in-range coefficient≥10. Otherwise every column is≤9, 和 the existing DecimalCarry.small_digit_sums_give_palindrome theorem forces every actual carry to0. Its actual column equation is supplied by FoldedDecimal.column_equation; its initial carry is definitionally0. This contradicts the retained carry1 at W0-6, whose index is bounded by W0.

Choose such a high coefficient i. Since every coefficient before9 is≤9, i≥9. Its reflected coefficient at W0-1-i is equally high. The same low-prefix fact therefore gives W0-1-i≥9, hence i+9<W0. Together these imply W0≥19.

The witness is a required high coefficient inside the uncovered middle. It is not claimed to be the first high coefficient, a realizable row, or a contradiction by itself. It supplies a precise target for the separate nine-tail propagation investigation: forcing this whole middle to remain low would close the conditional lane.

## Preservation 和 implementation

The entire earlier width16/ne17 source, its private helper, its public proof 和 complete1205-byte audit prefix remain unchanged. One insertion adds two small private helpers 和 the new public endpoint. The public composition contains no omega; arithmetic occurs only in the explicit finite-prefix 和 high-column helpers. Existing carry-zero, symmetry 和 normalization proofs are reused.

Initial uncompiled pair94e5e932 used convenience contradiction tactics. Before any Lean execution, a narrow4-edit successor replaced those with explicit Core Classical.byContradiction 和 decidable Nat by_cases. The public statements 和 audit did not change. No Lean failure or native acceptance is claimed.

Author verification records26 pre-refinement source/API checks plus7 fresh refinement checks. These are source checks, not Lean compilation. Both current source/audit files have complete exact readbacks.
