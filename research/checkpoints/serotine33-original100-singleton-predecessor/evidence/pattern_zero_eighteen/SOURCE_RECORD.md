# PatternZeroEighteen source record

Status: source-only proof attempt. No Lean compilation, checker replay, imported axiom audit, numerical trajectory search, or external publication was performed in this task. The imported RunCompletion source is awaiting the root-controlled gate.

## Statement

For a bounded symmetric original coefficient word q of width L, suppose its actual addition overflows, its first successor does not overflow, and every coefficient of its second successor is at most nine. Then no index j with j + 4 < L can carry the consecutive pattern (0,0,18,9,9). Canonical and actual196 wrappers turn this into exclusion of a palindrome after three steps under the complete 100 carry history.

The four adjacent edges of this five-coefficient pattern satisfy the already established AllowedPair relation. The new obstruction therefore uses coherence of the actual successor carry rather than another independently witnessed adjacent-pair test.

## Argument preserved in the Lean source

1. Write r = nextColumns q L. The existing overflow_interior_eq_mix and mix_ordinary give r(j+1)=0 and r(j+2)=9 from the original three coefficients 0,0,18. The actual carry of r is binary. Passing its zero coefficient sets carry r (j+2)=0; passing the following nine leaves carry r (j+3)=0.
2. The existing hundred_outer gives q(0) in 10..13. Symmetry gives the same at q(L-1), so both outer coefficients differ from nine.
3. maximal_nine_run_exists applied to j+3 produces an interior maximal nine run [a,b). Its previous coefficient is q(j+2)=18, so a=j+3. Its second supplied nine q(j+4)=9 and its non-nine right flank force a+1<b.
4. overflow_long_run_second_iff applied to the same q and the same actual successor r yields LongRunGuard 18 (q b) (carry r (j+3)) (carry r (L-b)). Its first two alternatives exclude left flank18. Its high/high alternative requires carry r (j+3)=1, contradicting step1.
5. canonical_hundred_palindrome_iff_small transfers a hypothetical third-step palindrome to the smallness premise. The actual196 wrapper uses the accepted orbit_add identity.

## Source review

The imported interface argument order was read directly from RunCompletion, Physical, Actual, Scalar, and LychrelDigitSums. The two carry recurrence changes match the recursive definition with natural-number indices j+2 and j+3. All uses of overflow interior equations are strictly inside the original width. The maximal-run end lies below L; hence the whole local closed successor interval lies below L+1. No independent carry witnesses, independently constructed source words, or trajectory membership assumptions are introduced.

An independent source review was requested from frontier_audit. Its eventual report must remain distinct from machine verification.

## Exported declarations

- ZeroZeroEighteenNineNineAt
- zero_zero_eighteen_projected_pairs
- hundred_no_zero_zero_eighteen_nine_nine
- canonical_zero_zero_eighteen_nine_nine_obstruction
- actual196_zero_zero_eighteen_nine_nine_obstruction

The private prefix reset lemma is retained in the same source. All proof bodies are supplied; there are no placeholders or new axioms. This source does not establish occurrence of the pattern in every relevant actual196 history and does not resolve P196.
