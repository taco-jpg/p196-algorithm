# Actual [10,12,11,9]: a forced growing predecessor

Status: SOURCE_ONLY_NATIVE_PENDING. The original25a8 first endpoint and its complete audit prefix remain unchanged. The new full10-caller endpoint assumes k>=4 and W>=5 on the SAME canonical row of orbit196. It supplies necessary history; it does not establish occurrence or exclude the remaining branch.

## First edge and the nongrowing alternative

The original first edge forces a nongrowing predecessor P at time k-1, width W, with coefficients [5,6,5,9+5c0], actual c0=carry P4 in {0,1}, low cuts [0,0,0,0,c0], and reflected cuts [0,0,0,1,1]. Both corner cases are initially retained.

If P itself has a nongrowing predecessor, the SAME canonical history gives [2,13,2,4+3c0], then [1,6,11,1+2c0], all at width W. Growth into [2,13] is impossible. The last word cannot have any predecessor: nongrowth cannot emit outer1; growth forces old outer10, old second5 or14, and old third6 or15. Its delayed contribution to the fourth output is at least5, whereas 1+2c0<=3. The positive-time guards needed for these actual predecessors follow from k>=4. Thus P must be the image of a growing row R at time k-2 and width W-1.

## Fourth14 is excluded by an accepted SAME-row theorem

Suppose c0=1. The growing equations into [5,6,5,14] force R3=9, carry R4=0, and carry R((W-1)-4)=1. The already accepted growing-nine boundary theorem, applied to this exact R at index3, forces carry(nextColumns R (W-1))(W-4)=0. The actual full-column join to P transports that carry by Foundation.carry_congr_upto. But the first edge gives carry P(W-4)=1. This contradiction forces c0=0.

The boundary theorem is NOT a blanket claim that a growing image cannot contain a coefficient9. A tentative informal interpretation in that direction was discarded when the exact saved public type was read. The valid application is to the growing INPUT R and its actual next row P, with precisely the index3/low4/reflected4 ports.

## Surviving correlated profile

P is exactly [5,6,5,9], with low [0,0,0,0,0] and reflected [0,0,0,1,1]. The SAME R has [14,1+9b,4+9c,5+9e], low [0,1,b,c,e] and reflected [1,b,c,e,f]. All four bits are explicitly tied to actual cuts. Both complete canonical representations, exact widths, growth values, nextWidth equalities, and all in-range nextColumns joins are retained. These sixteen local bit assignments are not claimed to be independent realizable whole words; the conclusion is an existential profile of the actual history.

## Reuse and validation limits

Fifteen private helper bodies come verbatim from the authenticated current ReturnedFourth source4c5589; the original twelve private declarations and first public proof remain unchanged. Seventeen private declarations and one public endpoint are new in this extension. The imported accepted boundary induction is not repeated. Author validation consists of55 static checks and1144 bounded arithmetic assignments across ten scalar diagnostics. It is not Lean compilation or an independent review.

The existing Foundation and GrowingNineUpperCutBoundary imports must be restored as their original accepted objects for any future verification. Boundary object custody lookup remains explicitly pending in this packet. No native process, original artifact/log endpoint, validator, or ref operation was performed. The current frozen native cohorts are unchanged.
