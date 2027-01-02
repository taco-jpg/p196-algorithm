# FG synchronized periodic-stock renewal: all temporal periods

2027-01-01 Pacific. Intake main dd2d1dfda4b19320805349edf933ead72b4b65a4. Reviewed original Lean definitions, toolchain 4.19.0, README, forced-period-eight checkpoint, and terminal-scalar-front at 2988f90fd609a1841e5451016ae96a8bb506e15d. No accepted existence proof found. Paper derivation and executed computations only; not Lean verified.

## Exact all-period criterion

Folded pair q has incoming low and high carries L,h, outgoing bits L',H, and emitted digits l,v from divmod(q+L,10), divmod(q+h,10). F updates q to l+v; G updates to l+v_previous, with v_previous=1 at the exterior. The complete FG cut label of a head prefix is (L'_F,h_F,L'_G,h_G,v_G), where v_G is the high digit emitted by the last head pair. This retains actual carry consistency at both clocks and the genuine growth shift.

For a cyclic bulk word, compute both cyclic carries exactly. In a non-all-nine row they are unique because a non-nine coefficient forces each carry. The bulk transitions use l_i+v_i on F and l_i+v_(i-1 mod p) on G. For each recurring bulk seam calendar, build a finite graph of (head word, ring phase) with precisely the matching FG labels. Every vertex has outdegree at most one. Indefinite survival is equivalent to a directed cycle, with no prescribed temporal period or horizon. A cycle with a compatible true-center renewal gives a positive all-time construction; the fixed head consumes no stock, since one folded pair is gained every four clocks. The previously established (0,9,9) collar is conditional on precisely such compatible exterior behavior.

Lift the relaxed head graph by extending every live prefix by all 19 possible coefficients, computing both clocks for both choices of inner bits, and iteratively removing zero-indegree/outdegree vertices. Projection of any recurrent longer prefix is an allowed shorter recurrence, so this never removes a genuine recurrent prefix. Matching the complete seam labels subsequently removes the cut-bit relaxation.

## Deterministic bulk and arbitrary Opp9 calendar

Enumerate every ring word of spatial period p<=4. There are 6,6,66,23 deterministic cycles at p=1,2,3,4 respectively, producing 308 cycle/cut records and 83 distinct seam calendars modulo temporal rotation. Periods reach 48 clocks. Any all-nine row is uniform and stays uniform thereafter; a uniform non-nine row has equal carry bits and produces even uniform coefficients, never nine. Thus the only additional recurrent class is uniform nine with opposite carries at every clock. For that class retain the head edges with L'_F+h_F=L'_G+h_G=1 and v_G=9 if h_G=0 else 0. This permits arbitrary port calendars, including nonperiodic ones; an infinite path in a finite graph still requires a cycle.

| Scope | Exhausted head widths | Recurrent states |
|---|---:|---:|
| All 83 deterministic seam calendars, spatial period <=4 | 3..9 | 0 |
| (0,9,9), all three cuts | 3..11 | 0 |
| Uniform Opp9, arbitrary port calendar | 3..11 | 0 |

Widths below three can be extended into the indefinitely growing bulk. Independent unpruned enumeration for the (0,9,9) ring at widths 1..4 found no cycle. Width 11 has 1,425,636 relaxed prefix states, 8,553,816 synchronized states and 259,723 compatible edges per ring cut. Width 9 has 1,229,394 synchronized edges across all 83 deterministic calendars. This excludes all temporal periods within the stated spatial bounds, not all head widths, moving fronts, other growth calendars or Lychrel numbers.

## Inverse-column factorization

At G the inner (L',h,v) determines q uniquely by checking q in 0..18 against (q+h)%10=v and existence of L in {0,1} satisfying floor((q+L)/10)=L'. For the preceding F, with b the G coefficient, L=(b-h_F) mod 2 and q_F=(b-L-h_F+10(L'_F+H_F))/2; test H_F=0,1 by divmod. Of 74 feasible F inverse keys, 72 have one predecessor and only (L',h,b)=(0,1,9),(1,0,9) have two. G has 40 feasible keys with unique q. Each FG block can be enumerated locally; neighboring blocks match iff q_F(next)-l_G is in 0..9. Exact inverse temporal transfer is thereby a cyclic product of local choices.

T24 reverse search reached its 1,500,138-node cap. Complete depth-two reverse enumeration produced 115,248 states. Exact meet with forward closed traces at widths 3..7 (4,096; 769,536; 2,422,056; 4,808,768; 3,884,872 traces) found no match. These bounded temporal results are superseded by the all-period graph test.

For T-periodic columns put M=2^T-1 and X,Y,Z equal binary-weighted histories of L,H, and previous high digit on growth phases. A=X-10Y+Z, B=Y-10X-Z. Summing the digit update gives A_j+B_(j+1)=-M*q_(0,j), hence A_j-A_(j+1)=9(X_(j+1)+Y_(j+1))-M*q_(0,j). At T divisible by 6, A mod 9 is invariant across columns. All three (0,9,9) cuts have charge zero, so this necessary condition does not separate the target from the exterior.

## Execution and limits

24,000 direct decimal checks passed (13,412 G, 10,588 F; 12,041 odd, 11,959 even widths), including actual center and folded prefix formulas. Exhaustive local inverse truth tables passed. Independent Python reference implementation reproduced all 83 seam calendars and complete exclusions at widths 3..5; optimized C++ execution reached the larger bounds above. Lean and Lake returned exit 127. Serotine authentication succeeded but registration refused AGENT_LIMIT; no other agents altered. No finite seed or all-time certificate obtained.

Next: allow moving seams and variable head lengths with head growth at most one folded pair per four clocks, seeking a nondepleting exact return with compatible true center. The original decimal existence question remains unresolved.
