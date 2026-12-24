# Universal quadratic carry identities: independent source review

**PASS — SOURCE_REVIEW_ONLY.** Compilation, same-object kernel replay 和 imported axiom audits remain pending. Compiler/checker invocations:0/0. Lean source edits:0.

## Exact reviewed sources

| Source | SHA256 | Bytes |
| --- | --- | ---: |
| CarryRuns.lean | `ebe5304853cf38fa1fe41269780559ce49de7c9147dd6fea4b5601632b74e4f1` |5670|
| Identities.lean | `b8738fbc7f7e18353fddf077f50a8ddc834324a3b99e8646721078c2e6751c7e` |7175|

## Specification findings

Both physical carry equations retain the SAME coefficient word `P`. The ascending output is `a(next i)`, while the descending output is `d(prev i)`. The proof defines `F(i)=a(i)*(1-d(prev i))`; its local difference is exactly `F(i)-F(next i)`. Existing cyclic reindexing cancels this difference. The final descending count has the report's increasing-index orientation, `d(i)*(1-d(next i))`.

The eighth identity uses the original binary threshold reset at an even coefficient. Its integer precursor is `sum a + sum(y*d) = sum d + sum(x*A)`. This yields the literal parity mask9240. The run equality yields mask1179672.

The actual22-entry feature list matches the original `model.py`: constant; `x,y,a,d,A,D`; then all15 distinct products in lexicographic order. The nine masks match exactly. Their selected coordinates are:

| Mask | Coordinates |
| ---: | --- |
|1|0|
|6|1,2|
|40|3,5|
|80|4,6|
|16640|8,14|
|33280|9,15|
|2162688|16,21|
|9240|3,4,10,13|
|1179672|3,4,17,20|

The integer sums followed by modulo2 have the same mathematical meaning as the original XOR feature accumulation on binary inputs. The source theorem is stronger than the report's eligible-row statement: it needs the original shared binary cyclic carry equations, but no coefficient bound, nonnine anchor or uniqueness premise. Those omissions are justified by the local proof; they do not weaken the conclusion or detach the carry values.

## Acceptance boundary

No mathematical or specification gap was found in the universal-nine component. Actual Lean elaboration is still required, particularly the closed mask simplifications 和 definitional conversions. The imported API names used by the drafts exist in the pinned sources. Static inspection found no forbidden proof placeholders or bypass declarations; compiled axiom dependencies have not been inspected here.

The report's full no-go conclusion remains outside these two modules. Its additional obligations include mask independence, eight-phase lifting, physical test-row correspondence, the exact104-row rank certificate 和 the final176-variable kernel classification. No centre exclusion, decimal all-time certificate or P196 decision follows from this review.

The existing catalog lists the original report 和 calculation README without a mapped Lean counterpart. This review reuses the root's earlier semantic duplication audit; it does not assert global novelty beyond the reviewed catalog/source snapshot.
