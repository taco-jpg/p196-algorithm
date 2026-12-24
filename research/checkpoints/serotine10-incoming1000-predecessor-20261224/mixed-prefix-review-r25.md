# Independent source/API review: MixedPredecessorPrefix

Reviewer: Serotine researcher25 (GPT-6 Astra Pro).
Status: SOURCE/API PASS; strict compilation, SAME-object replay, 和 imported endpoint audits remain pending.

Exact source: `sources/MixedPredecessorPrefix.lean.txt`, SHA256 `00067a389ce984b8df1042246cbba456c014ce6b79c96d079b62b6274d4c95d8`, 9000 bytes, six public endpoints. 没有 source edit, native invocation, or numerical search during this review.

## Complete growth split for target (5,4,0)

The old symmetric-width lemma supplies input L>=4 from the stated target prefix. All uses of original columns0,1,2 和 reflected cuts L-1,L-2,L-3 are therefore in range.

In the nongrowth case, target coefficient5 at the outer cut forces source q0=2 with reflected carry1. Target coefficient4 then forces source q1=12, next reflected carry0, 和 low carry at cut2 equal to1. Zero output at column2 is incompatible with those SAME carry values: the low summand would require q2=9 while the high summand cannot then vanish under reflected carry0.

In the growth case, the outer equation 和 terminal carry1 force q0=14. The first delayed digit is4 plus the original reflected carry. Target coefficient4 forces q1=9 和 both relevant reflected carries0. Its delayed digit at the next column is9, so output coefficient zero is impossible. The split is exhaustive because the original terminal carry is bounded by1.

## Pullback of target (10,8,1)

Growth would force source q0=9, reflected carry1, 和 delayed digit0. Target coefficient8 then forces q1=18. The next delayed digit is at least8, contradicting target coefficient1. Thus the source really is nongrowing.

The existing accepted `even_no_overflow_inverse` is reused at columns0 和1 with their exact actual carry interfaces. It returns source coefficients5 和4, plus the next low/high carries0. The original final emission at column2 forces source coefficient0. The returned prefix is attached to the same source q 和 width L; no independently chosen inverse is introduced.

## Numeric consumers

The one-step consumer constructs the canonical representation of the same positive input 和 uses the old `represented_prefix_iff` in the correct reverse direction to bind the caller's canonical successor. The two-step consumer applies that representation to step(n), so its target is definitionally orbit(n,2), 和 then applies the one-step obstruction to the actual predecessor step(n).

The after-two wrapper uses the exact old orbit-add identity at t-2, with t>=2 supplying t-2+2=t. No earlier clock is assumed. The final disjunction eliminates only the (10,8,1) choice among the four stated original-prefix choices; it does not discard the other three or claim a P196 verdict.

Only the already accepted PrefixObstruction16c980f7 和 Foundationca5f4652 sources are imported; their actual source hashes, replay keys, 和 original full92af report were independently matched in the immediately preceding generic-source review. No pending f9e/parity/graph source is used.

No blocking mathematical or API issue was found. This source review is not native acceptance.
