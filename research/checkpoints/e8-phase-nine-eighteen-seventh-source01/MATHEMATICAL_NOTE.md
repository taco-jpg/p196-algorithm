# Phase-nine sixth-eighteen / seventh-cell refinement

Status: SOURCE ONLY, UNCOMPILED. The exact current source imports accepted UpperTail SOURCE03 和 accepted Seventh SOURCE03. No pending Q13 endpoint is imported.

## Same actual trace

Every coefficient 和 carry uses the same k>0, ReturningRightCaps(304*k) R, width w>=7. Let j=1+w. The seven positions j+i, 0<=i<=6, are the seventh through last cap cells. Low carries enter the current position; the odd edge uses the high carry at the next position. The source reuses the exact accepted SeventhTrace projections for phases9/10. Its additional phase11 edge is attached through right_cap_interior_step at j+1, with zero crop, odd parity, positive source index, exact target index, 和 full-row length j+7.

The supplied phase9 tail is [6,10,10,6], with fifth10 和 sixth18. Accepted Upper supplies sixthLow9=0 和 fifthLow11=1. The accepted suffix row helpers, applied on those actual positions, give phase10 sixth17/fifth1 和 phase11 last5=[9,6,6,2,5].

## First endpoint: accepted-provider early profile

Write p=A9(seventh), ell=low9(seventh), m=low10(seventh), v=A10(seventh), f=low10(sixth), C=A11(sixth), s=low11(sixth). The actual equations are
- (p+ell)/10=0;
- v=(p+ell)%10+(p+1)%10;
- f=(v+m)/10;
- C=7+f+(v+1)%10;
- (C+s)/10=1;
with every entering carry in {0,1}.

The p=9 boundary would yield ell=0,v=9,C<=8, conflicting with (C+s)/10=1. Therefore p<=8, v=2*p+ell+1, 和 9<=C<=17.
At p=4, ell=0 would give the same C<=8 conflict. Hence ell=1,v=10,f=1,C=9,s=1.
At p=0 with ell=0, v=1,f=0,C=9,s=1.

## Second endpoint: explicit actual fifthLow12=0

This endpoint adds only the stated actual phase12 fifth low-carry premise. It does not silently use the pending Q13 generic low12 theorem.

Let D=A12(sixth), n=low12(sixth). The exact phase11 high scan through [9,6,6,2,5] has high11(fifth)=0. Thus
D=(C+s)%10+C%10, with (D+n)/10=0.
The already accepted Sixth zero_prefix_sixth_fiber applies directly to C,s,D,n with right high carry0. Its conclusion is 9<=C<=14.

Pulling this upper bound through the first endpoint:
- p=3 gives v in7..8, f=0, C in15..16; therefore p!=3.
- p=8 gives v in17..18, f=1, C in16..17; therefore p!=8.
- p=7 with ell=1 gives v=16,f=1,C=15; therefore p=7 implies ell=0.
Together p<=7 和 p!=3. The necessary seventh values are consequently among {0,1,2,4,5,6,7}; no realization is asserted.

At p=4, or p=0 with ell=0, the derived C=9,s=1 yields D=9,n=0. These boundary assignments remain consistent with the explicit low12-zero premise. This package does not assert their contradiction.

## Exact dependency distinction

The actualSixth625 map is preserved whole. Both accepted native masters bind every one of its 625 complete source/object/provenance records exactly. The 105 required common records are unchanged. The two additional accepted target pairs are recorded separately through their original target receipts, source bindings, object metadata, 和 acceptance roots. The resulting 107 prerequisites are a logical import closure, not a successful runtime map or an inferred 627-pair union.

A controlled successor input remains necessary before compiling this new source. Neither accepted provider is recompiled or replayed by this author unit. No original artifact, ownlog, opaque object, or LOCAL commit was requested.

## Verification boundary

The two public types, all complete declaration bodies, exact private supplier targets, every actual coordinate, 和 complete shared-record bindings are included in the API/dependency documents. Author checks verify those bodies 和 metadata. They are not a Lean kernel result. No old cap census or new exhaustive return search was executed.
