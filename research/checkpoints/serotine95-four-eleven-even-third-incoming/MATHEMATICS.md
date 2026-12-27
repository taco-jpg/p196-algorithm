# FourElevenEvenThird: necessary SAME actual predecessor cover

Status: complete proposed Lean source with literal imported type, source-only author checks62/0. Native Lean compilation has not run. The two finite scalar checks are computational evidence only. P196 remains UNDECIDED.

For bits b,c, an actual canonical row at positive clockk with widthW>=4 and column prefix [4,11+2b,5+5b+2c] has W>=5. The complete theorem retains one actual predecessor r at k-1, its canonical widthL>=5, admissibility, exact nextWidth=W and every column transition.

## Nongrowing predecessor

The SAME r has L=W and prefix [2,5+b,12+3b+c], low carry cut [0,0,0,1], reflected cut [0,0,1,1-b]. If L=5, the overlapping second/reflected-third carry gives b=1 and even central column gives c=1. If L=6, the third carry overlaps its reflection, forcing b=0.

## Growing predecessor

The SAME r has L+1=W. For b=0, c=1 and exactly the surviving alternatives are [13,7,0], [13,16,0], [13,16,9], with distinct low/reflected carry cuts. The first zero-third branch has terminal reflected bitt=0 at both L5 and L6. The second has t=1 at L5 and t=0 at L6. The odd-third9 branch requires L>=6.

For b=1, retain [13,18,1+2c+9z], low cut [0,1,1,z], reflected [1,1,z,t], both bits bounded. L5 forces z=t=1; L6 forces t=z. This branch must not be discarded merely from positive current clock: the accepted [13,18] obstruction needs a positive predecessor clock. No stronger clock or fourth-column premise is silently inserted.

## Reuse and new work

Eleven generic/scalar helper declarations are literally reused from the corrected FourElevenThirteen source accepted in run51965385590. The original eed931 source was not the accepted whole-source version; the exact accepted donor is21421B/SHA0259b8dd50abe28f626d545deb31cd1aae5fe7ebaa495f3927e865f2289e8c71 at packet6268906b87101f310c42e3c0a05b3d94b17aea33. The twelfth helper high_transition is literal from accepted FiveNineNine. Full saved acceptance records are bound in AUTHOR_INPUT.json. No old original endpoint, parser, proof replay or scalar census was rerun.

Only two new scalar implications were checked computationally, each exactly once: nongrowing304 assignments/4 antecedents/0 counterexamples; growing1216/13/0. Their complete witnesses and executable diagnostic are saved. AUTHOR_CHECKS.json checks these saved results without re-executing them. Native compilation/replay/audit remains an open obligation.

## Connection to the accepted actual196 chain

The accepted EighteenFiveFour profile leads to NineTwoSevenEvenThird, whose pending public conclusion is exactly this new input family. All joins refer to actual canonical predecessors. A later separately formalized stronger-clock consumer can combine width5/6 overlaps and the accepted positive-time ThirteenEighteen obstruction. No occurrence, Entry supplier, First228 witness or whole-orbit impossibility is claimed here.
