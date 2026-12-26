# Same-history [9,14,1,11] four-predecessor cover

## Statement and scope

The sole endpoint keeps the explicit canonical row `Canonical (orbit 196 k) d W`, the original prefix `[9,14,1,11]`, `4 ≤ k` and `5 ≤ W`. It returns four actual canonical predecessors, their admissibility, all four exact `nextWidth` equations, and every in-range `nextColumns` equality between adjacent rows. The earliest row is at time `k-4` and width `W-1`. No row occurrence, exhaustive selector, or impossibility is asserted.

Write each row's low cuts as carry at depths 0 through 4, and its reflected cuts as carry at width minus depths 0 through 4. The necessary profiles are:

| Actual time | Width | First four folded coefficients | Low cuts | Reflected cuts | Top carry |
| --- | --- | --- | --- | --- | --- |
| k-1 | W | [4,17,0,5] | [0,0,1,0,0] | [0,1,0,0,1] | 0 |
| k-2 | W | [2,8,10,2] | [0,0,0,1,0] | [0,0,1,0,0] | 0 |
| k-3 | W | [1,4,5,1] | [0,0,0,0,0] | [0,0,0,0,0] | 0 |
| k-4 | W-1 | [10,3+9*b,11,9] | [0,1,b,1,1] | [1,b,1,0,0] | 1 |

The table is ordered backward from the target, so its top-carry list is `[0,0,0,1]`. In chronological order from time `k-4` to time `k`, the four growth values are `[1,0,0,0]`.

The final `b ≤ 1` is the actual reflected cut at depth 1 of the same earliest row. It is not an independently supplied bit.

## Three nongrowing steps

For the first row, a growing predecessor of head 9 and second coefficient 14 forces a delayed third contribution at least 4, incompatible with third output 1. The actual nongrowing cell equations force the [4,17,0,5] profile, including reflected depth-4 cut 1.

For [4,17,0,5], a growing head 4 forces old outer coefficient 13. Its delayed second contribution is at most 4 and its other contribution at most 9, so second output 17 is impossible. Nongrowing equations give [2,8,10,2] and the displayed cuts.

For [2,8,10,2], the growing equations first force old coefficients 11, 6+9*b, and 4+9*c with their actual lower cuts. The delayed fourth contribution is 3, 4, or 5, so fourth output 2 is impossible. Nongrowing equations give [1,4,5,1], with all displayed low and reflected cuts zero.

In each actual pullback, the shared `actual_predecessor` helper supplies a genuine canonical predecessor and complete column join before a growth case is selected. The derived top carry 0 makes its width equal to W. No independent witness replaces that predecessor.

## The final growing step

A positive admissible nongrowing predecessor cannot emit outer coefficient 1. The last predecessor therefore has top carry 1. Its growing first three equations give

- old outer coefficient 10 and lower cut 1;
- second coefficient 3+9*b and next lower cut b;
- third coefficient 2+9*c and next lower cut c.

Here b and c are actual reflected cuts. Let d and e be the next two reflected cuts, and x the fourth old coefficient. The SAME fourth emission and reflected transition are
`(x+c)%10 + (2+9*c+d)%10 = 1` and `d=(x+e)/10`.
With the actual binary carry bounds, these equations force `c=1,d=0,e=0,x=9`. Thus the third coefficient is 11 and the fourth lower cut is 1. The exact width equation gives `L+1=W`, hence `L=W-1`, while the inherited fit bound gives `4 ≤ W-1`.

Both remaining b values satisfy these displayed local equations. The cover preserves that alternative. The diagnostic is not a claim of a complete folded word or an original196 occurrence. A further predecessor restriction would require its own actual-time premise and proof.

## Source reuse and status

Twenty-eight complete private declarations are copied byte-for-byte from root's source pair `61b56fcda020a8e197c6ee20ff374c3b0e7cea14`. Two complete returned scalar declarations are copied from `b974ad9b1ad2d388c83647c63d3e37e5d3642ce5`, whose genuine source review is `6414afa305d86a267fc3add46782c64eb2de968a`. This module imports only accepted Foundation; no pending-source object is assumed.

The three new small scalar implications were checked on 268 bounded assignments; 60 displayed local transition/emission equalities also pass. These are supplementary author diagnostics. The 51 static author checks authenticate the complete audit, exact helper bodies, original ten callers, and all four history joins. Native compilation, official replay and imported-type/axiom execution remain pending.

The root-owned [9,14,1,2] exclusion remains a separate endpoint and source. This cover does not modify it or any current native cohort.
