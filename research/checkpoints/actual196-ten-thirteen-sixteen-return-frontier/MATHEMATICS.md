# Actual [10,13,16] return

Status: SOURCE_ONLY_UNCOMPILED. Independent source/API review and Lean acceptance remain pending.

The new theorem assumes an actual canonical row at clock k, width W≥5, with first three exterior columns [10,13,16]. It derives fourth9 and three actual nongrowing predecessors at the same width W:

[10,13,16,9] ← [5,6,18,9] ← [2,13,8,9] ← [1,6,14,9].

All three canonical maps, admissibility facts, nextWidth equations, complete column joins, low/high carry vectors, and exact nested predecessor clocks are retained in the public type. The last clock is strictly earlier than k.

## Why the fourth column is selected

The first three paired cells force the high carry at the first predecessor's W−3 port to0, so its fourth column is at most9. The next fourth cell bounds the second predecessor's fourth column by14. The third predecessor is the SAME actual [1,6,14] row, where the existing imported lower bound gives fourth≥8. Its low1/high0 cell then forces the x9 wrap and output9. Propagating those exact paired cells forward forces all four fourth columns to9.

This uses the complete quotient/emission constraints. Neither the first fourth9 x4/x9 split nor the second fourth9 x9/x14 split is discarded by local projection; the actual lower-bound theorem selects the wraps.

## Relation to the full a0 supplier

The existing TenFourTwelveEighteenReturnFrontier keeps an e0 growing terminal [10,4+9*a,7+9*b,2+9*c] and an e1 growing terminal [10,4+9*a,16,9]. Applying this result to the SAME terminal excludes e0/a1/b1 for either c bit and returns e1/a1 to actual [1,6,14,9]. The other arms remain. The e0/a1/b0 branch is Root's separate direction.

The Task40 OneSixFourteenNineReturnFrontier destination interface is documented but not imported. Its held status is author-only and native-pending. No finite-family closure is inferred from this return alone.

## Proof reuse and limits

Nineteen private utility declarations are literal donor reuse. The existing five_six_sixteen_forces_nongrowing proof is adapted only by its private name and third-output literal16→18. Six new paired-cell lemmas, three prefix transports, one isolated Nat clock lemma, and the actual composition are authored here. No donor suite, scalar census, original terminal, archive, native process, workflow, or ref action is performed.
