# Guarded actual [10,2,7+9b] chain

Status: SOURCE_ONLY_UNCOMPILED. Module P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenNongrowingChain; endpoint P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenNongrowingChain.actual196_ten_two_seven_sixteen_nongrowing_chain.

For the supplied canonical orbit row at time k and width W>=5, with b<=1, the first three folded columns are [10,2,7+9b]. Under the explicit additional disjunction b=1 or fourth column<=2, the two exact actual predecessors have the same width W and columns [5,1,3+5b] and [2,10,11+2b]. Both predecessor clocks, admissibility, nongrowth, full pointwise joins and the four low/high carry ports are retained in the public type.

The first growing mode would force incoming outer9 and second12. Its third output is at most12, so b=0. The third incoming column is 4+9u with u a carry bit; the reflected summand in the fourth output is at least3. This contradicts the retained fourth-column guard. After the first nongrowing row is constructed, the existing accepted FiveSmallIncoming cover excludes growth into [5,1]. The remaining columns and carry ports follow from the four new scalar lemmas and the unchanged generic cell relation.

The proposed unguarded reduction was rejected before publication: growing predecessors for third7 and larger fourth columns are not excluded by these equations. This file does not claim an actual196 counterexample or occurrence of that family. It does not resolve P196, Entry, First228, or physical realizability.

Twelve complete private helper bodies are literal from the cited donor, with zero new proof credit. Only the accepted foundation and FiveSmallIncoming modules are imported. Four fresh bounded scalar checks cover456 states and9 satisfying assignments with zero counterexamples; they are computational diagnostics, not Lean acceptance. They were evaluated once; no old proof, scalar, parser, original or archive was replayed.
