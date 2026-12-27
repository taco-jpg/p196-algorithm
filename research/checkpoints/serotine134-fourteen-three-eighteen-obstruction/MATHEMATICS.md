# Actual canonical [14,3,18] obstruction

Status: SOURCE_ONLY_UNCOMPILED_NATIVE_PENDING. P196 remains UNDECIDED.

The single public theorem takes exactly seven arguments: k, W, d, canonicality of the SAME orbit196(k) digit function, and its three column equalities14,3,18. It concludes False without assuming a separate positive clock, width lower bound, fourth column, or another incoming row.

## Current width and clock

Apply the accepted numeric196_width_bounds at k. Two direct decimalLength_of_canonical calls identify its witness width with the supplied W, so k+11 <= 4W and2W <= k+7 hold for this supplied row. The first bound gives W >=3. At W=3, column0 equals column2, contradicting14=18. At W=4, column1 equals column2, contradicting3=18. Therefore W >=5. The second bound then gives k >=3, in particular0<k.

## One actual predecessor

Apply the existing public Direct196Overflow.ZeroGapASecondActual.previous_columns once, with the derived positive clock and the original canonicality. Retain its one r, L, canonicality at k-1, exact nextWidth join, and all-column join. Set p=columnSum r L. Public canonical_admissible applies to that SAME r. The width join and nextWidth's two branches give L >=4; therefore indices0,1,2 and the reflected cuts are valid.

## Nongrowing branch

The original terminal carry has the two possible bit values. When it is0, the first emitted14 cell is NgCell(p0,0,0,14,low1,high1). The literally reused accepted ng_zero_zero forces p0=7,low1=0,high1=0. The second emitted3 cell, on the SAME p and carried cuts, forces p1=1,low2=0,high2=1. Thus the third emitted18 cell is NgCell(p2,0,1,18,low3,high3). The literally reused accepted ng_0_1_eighteen_impossible closes it. Neither scalar is re-enumerated or re-proved.

## Growing branch

Apply the existing public folded_emission_overflow at index0. The reflected delayed digit is the appended terminal carry1, so the outer emitted column is (p0+carry(p,0)) mod10 +1. Nat.mod_lt bounds it by10. It cannot be14. This directly applies the existing public emission identity and does not add another generic growing-head lemma.

## Scope and provenance

All history, width and carry terms belong to the one actual predecessor returned by previous_columns. Current widths3 and4 are excluded before extracting it; no arbitrary small-width assumption is added. There is no finite orbit computation, scalar census, native_decide, Lean invocation, original log access or binary read.

Root95 supplied the proposed obstruction and its intended significance. R134 checked the historical ownership matches, recovered the accepted interfaces, implemented this source, and created its literal full audit. Two prepublication static-checker issues were corrected only in documentary verification: the saved receipt uses origin_commit/origin_path fields, and the source header uses the English word decide in a disclaimer. Both original checker failures are preserved.

The old#474 occurrences concern interior words or junctions of general reverse-add constructions; they do not state an actual orbit196 prefix theorem. This new theorem does not decide the global196 problem. Root's174/1912 compositions remain separately owned.
