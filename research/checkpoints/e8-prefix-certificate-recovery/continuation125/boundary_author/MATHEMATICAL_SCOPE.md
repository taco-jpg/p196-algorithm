# Arbitrary-leading Phase8 boundary obstruction

## Source-only result

The single public endpoint states that one positive returning history `ReturningRightCaps (304*k) R`, with `6 <= (R 0).length`, cannot have `R 8 = [a,18,18,18,18] ++ T` for any leading coefficient `a` and suffix `T`. The source is uncompiled. It does not assert that an eighteen interval occurs.

The complete Lean source is bc031f6c442c7a6e283bb807519731d4509d7106, SHA256 902dc95c779ecbbb164d197d347688a42a6b7fbf4d00ae7c1c94b18edba7a279, 26255 bytes. It remains byte-identical to the previously preserved draft.

## New implication and reused results

The accepted Crop endpoint already excludes the leading value10. That case is reused directly. The new arms keep the exact same positive lap, row family, cap width, actual forward scans, and actual reverse scans. They extend the supplied-prefix obstruction to every leading value. The existing literal10 Core/consumer result is not re-proved.

The actual columns at complete-row indices7 through13 provide the early trace. Index7 is the last fixed bulk cell, index8 is the first cap cell, and index13 is the sixth cap cell. Width6 supplies every finite margin. The fourth following value18 supplies the reverse-scan information needed at the previous cell; no reverse inlet is chosen independently.

The phase8 first coefficient lies in the accepted range 0..7 or10..16. Its phase9 first two cells are x and x+9, followed by three18s. The actual phase9 reverse scan at complete index9 is1. This is the very scan paired with the first-cell alternative in the accepted Crop profile, so x must be4,5,6,or7.

| Phase9 first x | Phase10 first four | Phase11 first four |
| ---: | --- | --- |
| 4 | [10,7,18,18] | [1,8,16,18] |
| 5 | [12,9,18,18] | [3,3,9,18] |
| 6 | [14,11,18,18] | [5,7,11,18] |
| 7 | [16,13,18,18] | [7,11,13,18] |

A single actual `BoundaryTrace` supplies the subsequent phase11 through15 equations. All outgoing edges11,12,13,14 have zero crop. The forward inlet at complete index8 is1 at odd11/13 and0 at even12/14. These are the same literal premises used by the accepted Crop profile.

For [1,8,16], the trace gives phase13 first two [3,11]. The second cell forces the actual reverse scan at index9 to1, while the accepted paired profile requires0 when the first cell is3. For [5,7], the second cell forces the actual phase11 reverse scan at index9 to0, while the paired first5 alternative requires1.

For [3,3,9,18], the trace gives phase12 [7,7,9,16 or17], phase13 [7,14,17], phase14 [16,9], and phase15 second cell at most7. Its actual reverse scan at index9 is therefore0. For [7,11,13,18], the trace gives phase12 [16,3,8], phase13 [7,10,11], phase14 [16,1], and phase15 second cell8, again forcing that reverse scan to0. Both contradict the accepted Crop condition that the phase15 reverse scan at index9 equals1.

## Provider and acceptance boundary

The dependency closure contains the complete100 original622 records plus the separately accepted Crop record. The corrected Core source95487bd1 and unchanged consumer9351bcbf remain pending external providers; this package does not admit either module. The first Core native attempt failed on an unrelated terminal projected-chain guard. Its exact +60-byte repair has genuine source review14d6fce4, and every interface consumed here is unchanged. The consumer was blocked in that run.

No executable merged input or native plan is created. This new source is outside the separately frozen temporal6/18 scope. Crop623, Tail623, Left623, and suffix623 are not unioned. Compilation, kernel replay, axiom audit, and independent source acceptance are still required before any new theorem credit.
