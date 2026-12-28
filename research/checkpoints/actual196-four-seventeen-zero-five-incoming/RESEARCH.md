# Task46 — forced nongrowing predecessor of the Task45 NG port

**SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED.**

For an actual canonical orbit196 row with width W≥5 and first four column sums [4,17,5a,3+10(1−a)+5b], a,b≤1, the public theorem candidate retains the SAME actual predecessor at clock k−1 and the SAME width W. It gives positive clock and strict decrease, W≥7, full column equality under nextColumns, and the following correlated data:

| Predecessor column sums | Low carries c0…c4 | High carries cW…c(W−4) |
|---|---|---|
| [2,8,10+2a,6+5a+2b] | [0,0,0,1,a] | [0,0,1,a,b] |

The actual predecessor is forced nongrowing by the existing first-two [4,17] obstruction, reused literally. At width7, central parity forces a=0, and identification of carry(W−4) with carry3 forces b=1. Width5 requires a carry check in addition to symmetry: carry(W−4)=carry1=0 forces b=0, after which the symmetric column constraints contradict the remaining values. Width4 and width6 are excluded by symmetry.

Public endpoint: `P196.Actual196NongrowthAdjacency.FourSeventeenZeroFiveIncoming.actual196_four_seventeen_zero_five_incoming`.
Source and imported audit each carry its full explicit type and one axiom-print command. The13 caller arguments and all four type maps are complete. Only Foundation LychrelDigitSums and PrefixObstruction are imported; the minimum new native cohort is one module, one endpoint and three stages.

Twelve private helpers are literal reuse from1501dd9cd919f7dc9c859c3edf43334d8f7d8588, including the first-two forced-nongrowth proof. Two new scalar diagnostics ran once:2 and4 satisfying valuations, zero counterexamples; complete rows are in NEW_SCALAR_EVIDENCE.json. No prior arithmetic suite, original log, accepted proof or native execution was replayed. These finite diagnostics are not Lean verification.

Current author checks: 40/0. The checker authenticates complete files/API, literal helper reuse, exact imported/public type identity and the retained carry/width conditions. Independent source review and strict compilation/kernel/imported-audit acceptance are pending. No occurrence of any listed column row is claimed, and this local predecessor condition does not resolve P196.
