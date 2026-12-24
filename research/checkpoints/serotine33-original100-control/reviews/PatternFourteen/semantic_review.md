# PatternFourteen independent source review

Reviewed source: P196/Direct196History100/PatternFourteen.lean

Source SHA256: `09487149cc5cc7832772601c4517ace02fab92aa5c7eecc1051780e0d212bffc`

Dependency RunCompletion SHA256: `407780cda675065dba226113854893c7a89a512b8921ba98073ea78a262bdc84`

Verdict: PASS for the read-only mathematical, indexing, and imported-interface review described below. This is not Lean compilation or kernel verification. No native execution, numerical enumeration, source modification, or external publication was performed. RunCompletion and PatternFourteen still require their root-controlled machine gates.

## Actual forced-one carry

The helper uses the original pair q(j),q(j+1)=x,14 with x not equal to nine and digitWeight(x) at least five. The accepted overflow_interior_eq_mix is applied at j+1, a strictly positive index below L. Its exact original pair is q((j+1)-1),q(j+1), and its actual inlets are carry q j and carry q (L-1-(j+1)).

The accepted mix_ordinary identifies the first-successor coefficient r(j+1) with digitWeight(x)+digitWeight(14), at least ten because digitWeight(14)=5. overflow_bound gives the same coefficient at most eighteen. The accepted carry_after_non_nine at a=j+2 therefore yields carry r (j+2)=r((j+2)-1)/10=1. It uses the actual same r=nextColumns q L, not an existential inlet.

All predecessor and reflected carry indices satisfy the required width bounds. No hidden j>0 hypothesis is required: j+1 and j+2 are positive for every natural j.

## Maximal original nine run

The main theorem derives q0 in10..13 from the accepted hundred_outer under the stated generic100 smallness premises. Original symmetry makes the opposite outer coefficient equal q0. Both endpoints are therefore nonnine, satisfying maximal_nine_run_exists.

The maximal run contains j+2. If its start were at most j+1, the original fourteen at j+1 would be inside the nine run, a contradiction. Hence the start equals j+2. The given nine at j+3 and the actual nonnine right flank forbid the end from being j+3. Since the end exceeds j+2, the run has at least two positions, precisely the positive-interior hypothesis required by overflow_long_run_second_iff.

The run's left original flank is q((j+2)-1)=14. Applying overflow_long_run_second_iff uses smallness on the same closed successor interval, with its end below L. In LongRunGuard, a left flank14 excludes the low-left and high/high alternatives; the remaining mixed-flank alternative requires the actual left inlet carry r (j+2)=0. This directly contradicts the helper's forced-one result.

## Canonical and actual196 wrappers

The canonical theorem retains Canonical n d L, actual original overflow, both actual later nongrowth hypotheses, and all four original position hypotheses. canonical_hundred_palindrome_iff_small translates a hypothetical palindrome at orbit n3 into exactly the generic theorem's second-successor smallness condition. columnSum_bounded and columnSum_symmetric supply the generic source properties.

The actual196 wrapper uses Canonical (orbit196 t) d L. Its orbit_add rewrite converts the requested clock t+3 to orbit (orbit196 t)3 before invoking the canonical obstruction. The clock is unchanged and no claim is made about earlier palindrome times.

## Generality and limits

The result applies to every bounded symmetric original word with the stated100 smallness premises, and canonically to every source n satisfying the stated100 carry history. It is not limited to a single literal x, a prescribed run length, a chosen right flank, or a particular actual196 time. Its existing x bound is supplied by the global original bound; its nonnine and digitWeight premises are explicit.

The source does not assert that such a pattern occurs in every relevant196 source, does not remove the explicit carry-history premises, and does not resolve P196. The pending imported RunCompletion gate is a dependency verification obligation, not a semantic or index defect found by this review.
