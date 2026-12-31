# H6/P14 departure: immediate SAME low exit

Status: SOURCE_ONLY_UNCOMPILED.

The only new mathematical case is the H6/P14 alternative of ReversedHDepartureAt from source c3ed5ef496a8cf812b993b1f091b2191160cd1c4. The H4 alternative remains unchanged.

## Genuine inlets and next room

The original H6 alternative gives current Q5 or14, ordinary/reflected Q cuts q(s)/10, H outgoing0/1 and P outgoing1/1. These are actual carry functions, not additional caller inlets. Current G(s)=9 and the original low G(j)<=4 imply s<j. Therefore s+1<=j<W before any next Q/U/V map; P=W+1 supplies H/P room.

At index s+1, the growing Q equation has previous+ordinary=5+10*outer. It reduces to H+10*Qout=Q+5+Qback. If Q>=10, the true ordinary quotient gives Qout=1 and H<=14; if Q<=9, the equation and bit bound give H<=15. Both original Q5/14 possibilities remain.

## Exact H/P domain

The next H cell has inlets0/1 and P has1/1. The reflected recurrences force H>=9 and P>=9. For H9, the exact cells force P9,G0,Hout0/1,Pout1/1. For H>=10, Hout=1 and P+20=2H+Hback_next. P>=9 then forces H>=14. H14 gives P9,G0,Hout1/1,Pout1/1. H15 gives P=10+Hback_next and G=1+2*Hback_next+Pback_next, with ordinary H/P outlets1. Thus every branch gives G<=4, without first assuming continued G9 or any independent low-domain premise.

## Complete Q correlation

Combining each H value with the same growing equation and the true forward/reflected quotients gives:

* H9/P9/G0: Q4 with Qout/back0/0, or Q13 with1/1. The following reflected Q bit remains constrained only by the retained entire true cell.
* H14/P9/G0: Q9 requires previousQ5 and incoming0/0, with Qout/current-back/next-back0/0/0; or Q18 with Qout/current-back1/1 and its complete true cell retained.
* H15: Q9 requires previousQ5, incoming0/0 and Qout/current-back/next-back0/1/1. P=10+the true next H reflected bit and G=1+2*that bit+the true next P reflected bit. Both bits and all quotient/emission constraints remain.

H6FollowingPorts includes the full original phase, entire growing Q cell, entire H/P cells, all bit/coefficient bounds and these complete alternatives. H6FollowingAt substitutes the actual carry functions and also retains TrueUVAt for the same U/V rows. The four genuine H/P inlet equalities are explicit.

## SAME exit, not a new return

Once the actual next G is at most4, a strict earlier next position would contradict the original before record. Therefore the original j equals s+1. The proof rewrites the supplied entire GrowingCoupledLowExit to that position; it does not select or reconstruct a different exit. The full context, guard and prior departure remain.

The new low configurations are not cast into ReversedHLowAt, whose earlier one/ten-mode low values were H4..5. A separate H6FollowingAt preserves the correct H9/14/15 cases.

## Composition into the existing variable-depth result

reversed_h_exit_resolve_six consumes an existing ReversedHExitData once and keeps it first. It retains the exact old count, positivity, bound, full actual-U/V walk and entire last step. An existing terminal low remains unchanged. An H4 departure remains unchanged. An H6 departure retains the same endpoint and is proved to be exactly one position before the supplied j, with H6FollowingAt at that next position.

reversed_h_to_existing_exit_resolve_six has the exact22 original generic binders, calls the parent uniform theorem once, and applies only this refinement to its existing output. No count, first exit or return is reselected. No deeper ancestor, H4 research, fixed-index sweep, Actual wrapper or new raw17 wrapper is introduced; Root retains their integration.

## Evidence

The selected source is f47860f156de9cabd9bfb0f416d3dbc92e7d520d. Five primitive private adapters are literal c3ed copies with exact provenance. The public audit is6/97/3; the full audit330/2875/184 retains the entire parent324/2778/181 byte-for-byte. All source/query/body checks remain distinct from Lean elaboration and kernel validation, which were not run. There is no universal k bound or whole A6=15 exclusion. Only the H6 departure's continuation is closed to the SAME immediate low exit.
