# TenFourThreeUpperBoundSelection

Status: SOURCE_ONLY_UNCOMPILED. P196 remains unresolved.

The new physical statement says that an admissible incoming row of width at least4 with exterior [10,4,3] has fourth emitted column at most17. The exact actual-orbit lift assumes a canonical width W>=5 and applies the bound through the SAME actual predecessor and complete nextColumns join.

The literal source-reviewed growing exclusion shows that incoming [10,4,3] cannot grow. The first three nongrowing transitions fix low carry at column3 to0 and reflected carry there to1. For the fourth cell, x<=18 and binary outgoing carries a,b satisfy a=x/10 and y+10(a+1)=2x+b. If a=0 then x<=9; if a=1 then the equation subtracts20. Both cases yield y<=17. A separate computational check enumerates the19 feasible local cells and finds maximum17; the Lean scalar lemma is the intended formal proof and has not yet been compiled.

The full c740 fourth4 frontier is preserved byte-for-byte and gains only a=0 -> b=1. Under a=0,b=0, its existing a=0 -> c=1 sets c=1 on the SAME retained q, whose exterior becomes [10,4,3,18]. Its canonical clock and retained L>=7 supply the actual upper bound and produce18<=17. All38 prior witness/proof fields are returned, with one new field appended. The a=1 cases remain open.

Twelve private utility declarations are literal accepted Task42 reuse, without new mathematical credit. The ten_four_three_forces_nongrowing helper is literal source-reviewed efe9 reuse and remains native-pending along with its originating module. The only direct Lean import is the c740 selection module. All three complete imported audit types and7/8/9 callers are included. This separate source does not alter the current3/7/9 native cohort.
