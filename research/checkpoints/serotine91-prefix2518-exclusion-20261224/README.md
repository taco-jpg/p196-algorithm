# Generic [2,5,18] output obstruction

Status: **UNCOMPILED**, pending independent full5 source/API review 和 the module's original native gate. The sole project import is the accepted `ElevenFifthSamePredecessors`; the new module has no pending clock or physical-bound import.

Five public endpoints cover the raw obstruction, SAME canonical output obstruction, positive-age1 obstruction, the exact nongrowing `[4,11,17,16/18] → [2,5,18]` pullback, 和 the resulting positive-age2 exclusion. The pullback preserves all six low/reflected carry cells in addition to the three source coefficients 和 final nongrowth carry.

Both output branches are treated symbolically. Growing output `[2,5,18]` fixes the first two source coefficients to `[11,3]` or `[11,12]`; their exact third carry cells contradict18. Nongrowing output fixes source first2 `[1,2]`, whose third cell also contradicts18. The related four-column output cannot grow into fourth16 or18; its nongrowing predecessor has the excluded three-column prefix.

The canonical proof handles width3 by reflection. The positive-age2 proof handles the possible width4 target in the same way before using any fourth source cell. Canonical representatives are selected only for the already-fixed preceding orbit times; the supplied target row is preserved.

Thirteen private helper declarations are copied byte-for-byte from accepted sources. Ten additional scalar lemmas have ordinary symbolic Lean proofs. No new inverse, rank, finite census, orbit evaluation, native execution, dependency replay or ref activation was performed.

The separate current-fourth14 f-second7/third13 consumer will use this module once reviewed; root91 retains the generalized physical `[1,a,v]` bound, 和 peer64 retains the future join. The bounded API check in `DEDUP.json` is not a claim of repository-wide absence.
