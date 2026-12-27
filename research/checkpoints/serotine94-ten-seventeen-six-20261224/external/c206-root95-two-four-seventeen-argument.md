# SAME two-step [2,4,17] fourth bound

**Status: complete candidate Lean source, uncompiled. P196 remains UNDECIDED.**

The main endpoint `physical_two_step_two_four_seventeen_fourth_le_fifteen` has ten explicit arguments: three rows, three widths, initial admissibility, two physical edges, 和 final prefix[2,4,17]. It concludes `a 3 ≤ 15` with no additional width or clock premise.

## Reuse 和 new conclusion

The accepted c55 source contains the first-three inverse segment for [2,4,17] inside its exact-fourth17 theorem. The new public producer retains that segment 和 removes the exact-fourth premise. The SAME incoming edge is nongrowing; its predecessor begins [1,2,8], with low carry3=0 和 reflected carry3=1. Width at least5 follows from the existing admissibility/prefix argument.

The accepted public theorem `SevenOneNineSmallIncomingObstructions.physical_prefix_one_two_eight_fourth_le_seventeen` applies directly to the SAME earlier edge 和 supplies `p 3 ≤ 17`. Its proof is reused without a new census or replay.

The final nongrowing fourth coefficient is `p3%10 + (p3+h)%10`, where `p3≤17`, `h≤1`, 和 `(p3+h)/10=1`. If p3<10, then p3=9,h=1, giving9. Otherwise both terms subtract10, giving at most15. The complete candidate Lean proof preserves the supplied q→p→a chain.

## Sources 和 verification

The first-three segment comes from accepted blob `9cd6933e85db231b15c14da82d2b61a419d3386b` at commit `85b0fe62b615d9511dfd1aaaff668214fa8cee72`. Six private helper bodies 和 that segment remain literal, apart from deleting unused fourth-coordinate setup.

The direct accepted supplier is8995B/Git `095e361e125b4c05908a90123e62c2a69ab34f16`/SHA `ccaa0215087910e328b1a99ef1d25cd7015d8d6252cc10438f4f48fc8ac5b939`, original run51772936476/job160054406009/attempt1. Its complete source 和 saved acceptance are retained in ACCEPTED_SUPPLIER.json. No original endpoint was requested.

The audit contains two complete imported examples, full7/full10. Compilation, official same-object replay, imported type/axiom audit 和 independent source review remain pending. R94 is the designated sole fresh native owner after review in a future compatible scope; current74, Root FIVE 和 Root SIX remain unchanged.

Initial draft `af6ae14c79c8e7119735a9aaef409ab0a6537eea` independently derived the [1,2,8] bound before R94 identified its accepted public supplier. This revision removes that duplicate theorem 和 applies the accepted API. The prior draft is historical, uncompiled, unselected 和 receives no acceptance credit.

This supplies the requested candidate dependency for R94's retained [4,9,15] fourth13/14/18 conditional consumer. No global entry result or P196 resolution is asserted.
