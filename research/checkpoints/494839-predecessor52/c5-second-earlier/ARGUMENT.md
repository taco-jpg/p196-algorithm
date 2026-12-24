# Second C5: shared earlier rows

Status: complete Lean source; canonical compilation, official replay 和 axiom audit remain pending.

The [source](Terminal48C5SecondEarlier.lean.txt) concerns the actual rows Q(s)=rows.getD(b+s)[] at each independent offset b in {0,80,160}. Its general endpoint assumes original capsB, width at least7 和 actual43.take6=[11,10,6,8,15,8]. The C5 endpoint additionally assumes actual48.take5=[7,3,14,10,5] 和 derives width7 from C5Earlier.

## Necessary conclusion

| Actual object | Forced data |
|---|---|
| Q41.take6 | [2,7,10,8,8,5] |
| H41(6) | 0 |
| Q42.take6 | [4,15,0,17,16,10] |
| Q40.take3 | [2,0,7] |
| Q40[3] | 3 or12 |
| Q40[4] | 5 or14 |
| Q40[5] | 3 or12 |
| Q40[6] | 2 or11 |

The coordinate alternatives are necessary restrictions on the same actual Q40. The result does not assert that every Cartesian combination extends to an edge or a cap.

## Source proof

Terminal43TenSixHistory supplies actual40.take3=[2,0,7], actual41 second7 和 actual42 second15. Its third42=0 alternative leaves the actual carry unassigned.

The actual42→43 six-prefix edge restricts the remaining source coordinates. The actual41→42 four-prefix edge, intersected with the same actual40→41 seven-prefix edge, leaves three coherent possibilities for (third41,fourth41,H41(4),third42,fourth42):

- (10,3,1,0,8).
- (10,8,0,0,17).
- (14,13,1,9,8).

The first possibility forces fifth41 at least13 through actual41→42, while actual40→41 bounds it by10. The third possibility first forces fifth41=13, H41(5)=0 和 fifth42=7. Its sixth41 is at most4 through actual41→42 和 at least6 through actual40→41.

The remaining possibility has (third41,fourth41,H41(4),third42,fourth42)=(10,8,0,0,17). Its actual five-prefix edge permits fifth41=3 or8; the same actual40 edge bounds it below by4, fixing fifth41=8, H41(5)=0 和 fifth42=16. Its actual six-prefix edge permits sixth41=0 or5; the same actual40 edge bounds it below by2, fixing sixth41=5, H41(6)=0 和 sixth42=10. Projection of that same actual40 edge gives the four stated coordinate alternatives.

Every edge uses prefixes of the same original rows. Typed normalization recurrences connect H41(4) to the actual H41(5) 和 H41(5) to the actual H41(6). The moving40 projection consumes the actual seven-cell source prefix 和 six-cell target prefix.

## Scope

This narrows the second C5 profile. It proves neither a complete C5 exclusion nor a cap construction. The first C5 profile is a separate continuation. No new census, normalization enumeration, DFS, native query, propagation control, compiler invocation or ref mutation was performed. The fixed23/fixed31/fixed6 packets remain unchanged.
