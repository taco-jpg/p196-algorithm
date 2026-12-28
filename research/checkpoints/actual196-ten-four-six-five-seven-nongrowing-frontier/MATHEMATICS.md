# Task52 low-fourth nongrowing continuation

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED.

For a canonical actual 196-orbit term with leading folded columns [10,4,6,5+2e], e≤1, Task52 supplies width W≥8 和 the SAME incoming witness p. Both initial alternatives remain explicit: the growing predecessor [9,14,1+9a,4+2e+9v], 和 the nongrowing predecessor [5,2,3,2+e].

For that SAME nongrowing p at k−1, the written continuation is

[10,4,6,5+2e] <-NG [5,2,3,2+e] <-NG [2,11,1,1] <-NG [1,5,10,10] <-G [10,4,6+9b,4+9c].

The first three predecessors retain W. The fourth is canonical at ((((k−1)−1)−1)−1), width W−1. Every positive clock, strict predecessor inequality, carry word, nextWidth equality, 和 full nextColumns join is in the public result. The parameter e survives in the high fourth carry of the [2,11,1,1] predecessor; it is not replaced by a fresh existential bit.

The final incoming inversion initially gives second column4+9a. The source width is at least5: width4 would reflect column0=10 onto column3=4+9c, impossible for binary c. The actual-orbit low-fourth exclusion then forces a=0. At the standalone boundary W=6, reflection forces c=0 和 central parity forces b=0. The full Task52 result already has W≥8.

The growing alternative remains unresolved. A return to this prefix family at an earlier clock does not by itself establish impossibility, because its outgoing branches still need coverage. No orbit occurrence, invariant, or P196 resolution is asserted.

Only the two new scalar cells received fresh finite diagnostics: 76+152 states, 1+8 satisfying assignments, zero counterexamples. The generic two/three cell uses the existing ng_zero_zero theorem directly. Native Lean verification remains required.
