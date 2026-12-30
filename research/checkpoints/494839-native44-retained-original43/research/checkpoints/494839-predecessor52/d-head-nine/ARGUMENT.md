# D head9 history and D5 branch exclusion

Status: SOURCE ONLY; independent review and canonical compilation/replay/audit pending.

The sibling `Terminal45DHeadNine.lean.txt` contains three endpoints.

## Original45 four-prefix family

Assume original capsB, b in{0,80,160}, actual45 head9, actual46 second15, third6 or15, fourth8 or17. Symbolic normalization of the same stationary45 edge gives:

| Actual45 take4 | Actual H45(4) |
| --- | --- |
| [9,7,3,4] | 0 |
| [9,7,3,8] | 1 |
| [9,7,7,14] | 0 |
| [9,7,7,18] | 1 |

The existing Head45EarlierSeconds endpoint fixes the actual44 second coefficient6. On moving44, target45 second7 then fixes source44 third1 or10. If target45 third7, source44 fourth is6 or15. Its high digit is at most7, while the low digit contributing to target45 fourth is at most9. Thus target fourth is at most16, excluding the last row.

## New fifth-coordinate bound

For the remaining target45 prefix[9,7,7,14], the same moving44 five-cell edge forces source44 fifth8 or17. A six-cell observation of that exact same source row gives target45 fifth as a nonnegative low digit plus the high digit of source44 fifth. The latter is at least7: it is8 or9 for source8, and7 or8 for source17. Therefore actual45 fifth>=7.

The width>=6 premise is explicit in this generic endpoint. The depth5 and depth6 inlets are both actual suffix carries of the same source44 row; no independent compatibility assumption is introduced.

## D5 consequence

Existing Terminal48D5Back gives width>=6 and the needed actual46 family from original48.take5=[7,12,5,10,5], without an actual49 premise. Suppose the remaining third7 branch at45 occurs. The first endpoint gives actual H45(4)=0. Its true recurrence implies (v+H45(5))/10=0, where v is the actual45 fifth coefficient.

The stationary45 fifth coordinate is (v+1)%10+(v+H45(5))%10. Existing D5 history says this same actual46 fifth is4 or13. The linked quotient and binary inlet then imply v<=6, contradicting the moving44 lower bound. Thus D5 with actual45 head9 retains only [9,7,3,4]/H4=0 or [9,7,3,8]/H4=1.

## Scope

This removes one D5 head9 branch. It does not exclude the complete D5 history, the actual head4 alternative or a complete D14 route. The generic lower bound can be reused by a later D14 consumer; this packet does not formalize that consumer.

No finite domain table or census is generated. Every new equation is symbolic. The original offsets remain distinct and all time transport comes from caps_window_partial_edge. No compiler, replay, constructor, solver or reference mutation was used.
