# Actual196 returned-prefix obstruction candidate

Status: SOURCE_ONLY_UNCOMPILED. Original decimal196 P196 remains UNDECIDED.

The full public statement assumes the SAME canonical row of orbit196 at k>=4, width W>=5, with folded prefix [9,14,1,2], and concludes False. There are no extra predecessor, clock or carry assumptions.

For a nongrowing predecessor cell, the proof retains both actual carry cuts and uses y+10(a+hi)=2x+lo+b, a=floor((x+lo)/10), hi=floor((x+b)/10). Four consecutive cells force the predecessor prefixes [4,17,0,1], then [2,8,10,0], then [1,4,5,0]. Each total carry is proved zero, so each predecessor retains the exact width W.

The alternative growing steps are excluded separately. Growing into [9,14,1,...] forces predecessor head18 and next coefficient5+9b; its third emitted value is at least4, contradicting1. Growing into [4,17,...] has predecessor head13; its second emitted value is at most13, contradicting17. Growing into [2,8,10,0] forces predecessor coefficients11,6+9b,4+9c, making the fourth emission positive. All b,c here are the actual reflected carry cuts, and the low carries are proved equal to the corresponding cuts.

The last prefix [1,4,5,0] cannot be a nongrowing image because an admissible predecessor has a positive first coefficient. Its only potential growing shape starts10,3+9b,2+9c, again forcing a positive fourth emission. This supplies the final contradiction.

The wrapper calls the exact canonical predecessor construction four times, at k, k-1, k-1-1, k-1-1-1. The time bound supplies positivity for each call; the first three proved nongrowing steps preserve width. No unrelated symmetric word is substituted for an actual orbit row. The full imported example retains all ten arguments. Forty executed author checks cover source/type/reuse bindings and bounded local scalar sanity; they are not Lean acceptance. Independent source review, native compilation, official same-object replay and complete imported audit remain pending.
