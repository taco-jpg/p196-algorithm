# SAME predecessor lower bound and the B0 growth restriction

Status: SOURCE_ONLY, native NOT_RUN. This file explains newly authored statements; it is not an independent review.

## Two supplied edges into a large even second coefficient

Let q → p → r be the supplied PhysicalStep maps. Suppose r begins [2,2*m,T] and m≥6. Growth on p would make the second output at most11 by the accepted overflow_outer_two_second_le_eleven theorem, contradicting2*m≥12. Thus p is nongrowing and its width equals r's width.

The two accepted even inverses give p0=1, p1=m, and both low and reflected carries through the second position equal0. The same reflected carry equation at position2 says p2+high3<10. Nongrowth therefore gives T=2*p2+high3. The accepted output_outer_one_next_bound theorem applies to the supplied q→p map and yields m≤p2+2. These two statements imply2*m≤T+4. The complete result retains both maps, original prefix, admissibility, widths, and all ports used by this implication.

This gives contradictions for the exact rows [2,16,5] and [2,18,10] when they possess the two supplied predecessors. No arbitrary inverse word is selected.

## Three supplied edges into the B0 head-five alternatives

Now s→r→q→p are supplied and p begins [5,12+5*A,11−10*A], with A≤1. If q were nongrowing, the three scalar carry equations force q=[2,16+2*A,5+5*A], with the corresponding low/reflected carries retained in the proof. Applying the preceding two-edge result to s→r→q gives16+2*A≤9+5*A, impossible for either value of A. Thus q grows.

Its output head5 forces q0=14 and low1=1. The second output is the sum of a residue below10 and the residue of14+high1, at most5. Therefore it is at most14, excluding p1=17 and giving A=0. The original prefix becomes exactly [5,12,11]. The same physical growth equations then give
q1=7+9*high1, q2=4+9*high2,
low2=high1, low3=high2.
The target width is at least5 by the existing prefix-width theorem, so q's width is at least4.

The result retains the entire supplied caller, propagated admissibility, A=0, the exact [5,12,11] prefix, and the complete growing profile. This packet does not reproduce the existing [5,12,15]/[5,17,5] classifier, create canonical predecessors, or assert a current native selection.

## Original custody boundary

The four dependency modules are the three established Foundation/Prefix/Physical sources plus the already accepted IncomingPredecessorPrefix source. Its prior ordinary custody, full canonical report identity, member metadata, original audit, and incomplete-global-publication qualification are preserved. It is outside the current selected229 restore view. This packet adds no original descriptor, acquires no object, and changes no global admission count.
