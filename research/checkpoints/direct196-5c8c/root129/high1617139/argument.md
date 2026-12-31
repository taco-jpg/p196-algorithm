# High [16,17,13,9]: exact two-step nongrowing ancestry

Status: SOURCE_ONLY_UNCOMPILED. This is a proposed necessary-history theorem, not an exclusion of the high branch and not a solution of P196. Its complete Lean source and full assertion/predicate audit are preserved separately. The author executed only the bound 18-check static run; no native action is claimed.

## Statement

For any actual canonical decimal reverse-and-add orbit row D at time t, of width n, with column-sum prefix [16,17,13,9], there are the actual canonical rows R at t-1 and S at t-2, both of the identical width n, such that:

* R has prefix [8,8,16,14], is nongrowing, and its full nextColumns map equals D.
* S has prefix [4,4,8,7], is nongrowing, and its full nextColumns map equals R.
* n is at least 9 and t is at least 5.
* R's four low carry cuts are (0,0,1,1) and four reflected carry cuts are (0,1,1,0).
* S's four low and reflected carry cuts are all zero.
* Both fifth column sums R_4 and S_4 are at most 9.
* At width exactly 9, (S_4,R_4,D_4) is one of (0,0,2), (2,4,10), (4,8,18).

The predicate includes the original current canonical row and complete prefix, both predecessor canonical facts at their exact times, admissibility, full nextColumns maps, nextWidth equalities, nongrowth modes, whole four-column NoOverflow relations and all eight actualState values. It does not replace the shared predecessors with unrelated existential witnesses.

## Proof structure encoded in Lean

The accepted head-sixteen mode lemma forces the predecessor of D to be nongrowing. Accepted inverse uniqueness for output columns 16,17,13 determines the first three source sums and carry bits. Output column 9 is treated directly from its complete nongrowing cell equations; the non-nine inverse lemma is not applied to 9. This gives R=[8,8,16,14] with its stated cuts.

For the predecessor of R, the accepted eight-eight high-growing obstruction rules out growth because its third output is 16. Four non-nine inverse steps then determine S=[4,4,8,7], with all four cuts zero. Both transitions retain the actual full-width maps supplied by the accepted actual nongrowing relation theorem.

Reflection rules out S widths 5 and 6. At width 7 its odd middle sum 7 violates the existing even-center condition. This gives width at least 8. At width 8 the fourth low and reflected cuts of R refer to the same carry position but have values 1 and 0; hence the common width is at least 9. The accepted own-width time lemma at S then gives t-2>=3, and thus t>=5.

At width 9, the fifth column is the middle column in each of the three rows. The existing carry bounds and fifth-cell equations give R_4=2*S_4 and D_4=4*S_4+2. Symmetry makes S_4 even, while the fifth reflected-cut constraints bound it by 4. The three stated center triples follow. These are necessary conditional center values; actual occurrence is not asserted.

## Dependency and scope

The plan copies all 151 accepted provider rows, authority tables and historical qualifications literally from the earlier accepted-only high-bound plan. It has no pending provider, and adds exactly this one target: 152 project nodes and 235 project-import edges. It does not import the pending high-fourth bound or the pending low-fourth bound.

Further backward possibilities remain open: [4,4,8,7] has both nongrowing and growing local predecessors in the corrected original-equation diagnostic. Existing 4194-tree membership is only a membership observation and does not eliminate this branch. No repeated supplier proof, accepted object rebuild, accepted proof replay, new branch or reference mutation is part of this source packet.
