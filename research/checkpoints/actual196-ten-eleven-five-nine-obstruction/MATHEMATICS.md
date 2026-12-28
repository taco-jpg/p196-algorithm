# Actual [10,11,5,9] obstruction

Status: **source-only, uncompiled**. The Lean source is a complete candidate with no placeholder proof. Independent source/API review 和 native verification remain pending. P196 remains unresolved.

## Mathematical statements

For an admissible physical input of width at least 4, an output beginning [1,6,7] has fourth column at most 12. The actual-orbit lift requires a canonical row of width at least 5 和 uses its own immediate canonical predecessor.

An actual canonical row of width at least 5 cannot begin [10,11,5,9]. Consequently the SAME actual terminal [10,2+9*a,5,9], with a <= 1, forces a = 0. The surviving terminal is [10,2,5,9]; no exclusion of that arm is claimed.

## Complete necessary history

Columns are folded decimal column sums. Low carries list c(0),...,c(4); high carries list c(W),...,c(W-4). Each predecessor is extracted from the SAME actual orbit row; no independently chosen physical witness is substituted.

| Actual output | Forced nongrowing predecessor | Low carries | High carries |
|---|---|---|---|
| [10,11,5,9] | [5,5,12,14] | [0,0,0,1,1] | [0,0,1,1,0] |
| [5,5,12,14] | [2,12,15,16] | [0,0,1,1,1] | [0,1,1,1,1] |
| [2,12,15,16] | [1,6,7,18] | [0,0,0,0,1] | [0,0,0,1,0] |

All three widths equal the original W. The canonical clocks are k-1, (k-1)-1, 和 ((k-1)-1)-1. Each use retains the complete column join from actual_predecessor; each width equality follows from that witness's zero final carry. The last actual row contradicts fourth <= 12.

Growing alternatives are excluded before selecting these rows. Head 10 with second 11 is impossible in a growing step. For output [5,5,12], the two reflected carry cases force source second 0 with next output at most 10, or source second 9 with next output at most 9. Head 2 with second 12 is impossible because the second output is at most 11.

For the [1,6,7] bound, growth is forced by head 1. With reflected bits a,b,c, the source begins [10,5+9*a,2+9*b]. The fourth output is
`(p 3+b)%10 + (2+9*b+c)%10`.
The first term is at most 9 和 the second at most 3. Both b choices 和 both compatible c choices remain present.

## Exact reuse

Fifteen helper/scalar declarations are literal copies, verified by full body equality. Twelve utilities come from source 58fd806f835f9359dfc09bd2a943ac3106336046. The [1,6] second scalar uses the accepted Task32 identical body. The NgCell(0,1,5) specialization reuses Task46's parameterized scalar; Task46 remains native pending. The NgCell(0,1,16) scalar is copied from accepted source 408cdb157f607d8c222765eefc1ee0ba525d915c. These are source copies, not additional Lean imports, 和 receive no new proof credit.

The only Lean imports are the accepted Foundation 和 PrefixObstruction. No orbit occurrence is inferred from local arithmetic. The new claim is a conditional actual-orbit obstruction.

## Verification boundary

Author checks establish source custody, literal reuse, exact full public/imported types, caller order, 和 structural preservation of the SAME history. Such checks are not Lean acceptance. No old scalar diagnostic, original terminal, archive, opaque object, native process, accepted replay, ref mutation, or workflow action is part of this packet.

The prior incomplete draft remains at edcc15a9c1cb67e45bc5778df9837cb75c210014 under checkpoint/. This source completes its three profile obligations 和 actual contradiction.
