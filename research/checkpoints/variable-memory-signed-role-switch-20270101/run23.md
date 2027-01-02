# Run 23 — joint four-port cap obstruction, including changed defect mask

2027-01-02. Recovered main README/check.py and Run19/21/22. Issue506 is open and its accepted FrozenVectorExclusion receipt explicitly disclaims solution of P196; public MathWorld and OEIS remain conjectural. No existence theorem verified. Serotine registration rejected AGENT_LIMIT. No Lean execution.

## Exact local reduction

Retain Run22's compensated pump, lambda=3, all exterior coefficients except a8..a11, and k>=1. Allow all four cap coefficients and both odd signed-mask bits e9,e11 to vary, with their reflected bits changed as well. Put b_j=a_(s-4-j). Then a_j+b_j=P_j, where P_j=12 for even j and 6+9e_j for odd j. Nonnegativity bounds every cap coordinate by its P_j. The fixed neighboring coefficients are

j:       6  7  8  9  10 11 12 13
a:       9  6  x  y  z  w  10 12
b:       3  0  12-x 6+9e9-y 12-z 6+9e11-w 2 3

The exact binary normalization carry sequences along a and b in increasing j are A,B; those in decreasing j are Ar,Br. The incoming carries from j5 and j14 are respectively 1 for a and 0 for b, because a5=a14=10 and b5=5,b14=2. Thus every local carry is independent of k and distant stock. These are actual normalization carries of the p tape, not abstract carry choices.

At overlap j, q_(u+j)=a_j+b_(j+1), with its reflection the SAME sum in reverse order. Positive-factor retention C=(1+x^u)D forces, in each direction,
- a_j+b_(j+1)<=18;
- the two component outgoing carries sum to at most 1;
- floor((a_j+b_(j+1)+incoming_a+incoming_b)/10) equals that sum.

Apply to all seven bonds j6..12 in both orientations. For physical minus-factor integration, the three actual raw lanes at residue j8..12 are (a_j,a_(j-1)+b_j,b_(j-1)). Their exact digit-split interval must contain t_j=9+10e_j-e_(j-1). These tests are necessary, not a claim that all locally accepted caps globally realize a physical source. In particular the reflected bond a6+b7=9+0 is a new sharp constraint: Ar6=Br7=0, Ar7=0, so retention forces Br8=0. Hence b8<=9, a8>=3; equality a8=3 further requires Br9=0. This explains why replacing the reflected zeros without including BOTH orientations of the neighboring bonds gives false candidate repairs.

## Universal exclusion within the four-coordinate redesign

The exact recentered G transition and starting state are as in Run19/22. The fixed prefix through a7 leads to {(0,0,0),(9,1,1),(10,1,0)}. The local finite certificate in run23_cap_check.js considers only four cap symbols and two bits (no seed-width or stock grid). Counts after each successive necessary gate:
- nonempty G through forward cap: 21176;
- exact local binary retention: 354;
- local signed digit interval: 255;
- nonempty compensated high pump after fixed entry: 25.

Crucially, for EACH of the 25 survivors the first high pump maps its entry set to itself, and the first low pump maps its complementary-center set to itself. Therefore these same sets apply for EVERY k>=1, by exact set composition, not by testing k values. The fixed exit followed by the reflected cap b11,b10,b9,b8 empties all 25 sets. The failure position counts (e9,e11,position in reflected cap) are (0,0,3):10; (0,1,1):3; (0,1,2):7; (0,1,3):3; (0,1,4):1; (1,0,4):1. No survivor with (1,1). This is an all-stock necessary obstruction within the specified four-coordinate interface, not an exclusion of all signed grammars. The cap is strictly before true center, so no center convention can repair it. No physical seed grid was enlarged.

## Pivot

The next redesign MUST change at least one fixed neighboring coefficient/mask or the paired folded totals, or change the pump itself. Prefer moving the asymmetric exterior 9 at a6 together with a7 and the paired bits, while maintaining both forward and reverse normalization gates. The exact reflected 9+0 constraint Br8=0 must be enforced or removed by that joint redesign, not by merely adjusting a8..11 again. For arbitrary replacement paired totals P8..P11 the high/low cap's net charge contribution after reflection is P8-P9+P10-P11 modulo11, independent of a8..11 (derive via t+t'=v+11(b-a)); thus changing the alternating totals directly changes the terminal charge. Use that necessary equation to choose new totals, then exact ports, actual signed digit intervals and genuine center closure. A growing inverse alone still does not give a forward inductive return. Require a closed physical rank/width/quotient renewal and all-time safety.

Evidence: run23_cap_check.js commit 29dd84ef1a42f940cb09271cf5dc4c301f6b0de6; fetched blob 86da608d0ba9906ddec404195a6117ab165ebfd4; exact remote source executed with all assertions PASS. Analytic reduction plus finite local transition certificate only. No new original integer trajectory, no Lean proof, no all-time claim.
