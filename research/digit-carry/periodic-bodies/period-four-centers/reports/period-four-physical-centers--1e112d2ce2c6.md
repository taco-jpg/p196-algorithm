# Period-four physical centers and exact GFF head obstruction

2026-12-31 Pacific. Exploratory exact arithmetic; not Lean checked. No decimal Lychrel witness.

## Local true center dynamics

Measure folded pair index j from the actual center outward; let l_j be the normalized digit on the low side, r_j on the high side. Low carry is propagated toward the actual center; if odd, normalize its doubled digit 2c with the arriving low carry. The resulting carry enters the high side; for even width the arriving low carry directly enters the high side. Let d denote the normalized old center when odd. F gives q'_j=l_j+r_j and preserves parity. Even G gives q'_j=l_j+r_(j+1) and new center r_0. Odd G gives q'_0=d+r_0, q'_j=l_(j-1)+r_j for j>=1 and no center. Thus odd G increases halfwidth by one. A periodic tail containing a non-nine has unique actual incoming low carry; the formulas are exact at the center and periodic outside a finite collar.

A finite exterior/center return can be assembled if the absolute exterior profile and center-relative profile agree at the current halfwidth residue modulo four, the actual outer clock and low/high carries match, and both collars remain bounded. Starting sufficiently far apart, each periodic interior contains carry resets, so the exact local steps paste; halfwidth never decreases, and a full repeat of collar states, true center, body phase and halfwidth residue gives a physical all-time renewal. A body with some q>=10 and some q outside {0,11} in each phase excludes both original palindrome-output patterns. The first actual output can be chosen as seed. No such simultaneous repeat was found.

## New analytic obstruction: the two GFF head cycles

For a genuine exterior coefficient h, actual G occurs iff h+b>=10, where b is the high incoming carry. For F the next h is 2h+b; for G it is (h mod 10)+1. Consider the next folded coefficient x (column 1, zero-based from the exterior), with width sufficient for two interior pairs throughout.

**Head 11 -> 2 -> 5 -> 11.** Both F clocks require incoming high carry 1 at the head. At G let b be the actual high carry emitted from column 1 toward the head and let c be the high incoming carry at column 1. Then b=floor((x+c)/10), and the first interior output is y=(x+1) mod 10 + 1+b. In particular y<=11. At the first F, high carry 1 implies y>=9; at the second F its input z must also be >=9. If y is 10 or 11 then z=y mod 10+(y+d) mod 10 <=3, impossible. Hence y=9, d=1, z=9, and the second F must use high incoming carry 1, producing x'=9. But x=9 at the next G gives y=1 or 2, contradicting y>=9. Therefore two consecutive such full GFF macros are impossible, independent of exterior cap width or temporal multiple.

**Head 12 -> 3 -> 6 -> 12.** Both F clocks require head high incoming carry 0. At the G, y=(x+1) mod 10 +2+b. At F1, y+d<=9 and z=2y+d; at F2, z+e<=9 and x'=2z+e. Exact enumeration of x=0..18 and b,c,d,e in {0,1}, with b=floor((x+c)/10), gives the complete projected macro relation:
 x=0 -> {12,13,14,15}; x=1 -> {16,17,18}; x=9 -> {8,9,10,11,12,13,14,15}; x=10 -> {16,17,18}.
 There are no other edges. Its only possible infinite path eventually has x=9 at every G. For the recurrent edge 9->9, the carries are uniquely b=c=d=0,e=1, and the first interior q at G,F,F is 9,2,4. At column 2 the G incoming low carry is 1, outgoing high carry 0, previous high digit 9; the two F incoming low carries are 0 and outgoing high carries 0,1 respectively. If X is column 2 at G, X+C<=9. Its G output is Y=(X+1) mod 10+9. First F requires Y+D<=9, forcing Y=9, D=0, X=9, C=0. Then Z=18 at the second F; next G input is 16+E>=16, contradicting the required high outgoing carry 0. Hence this head cycle also cannot persist. This proof does not assume a temporal period of the interior, so excludes every temporal lift and every collar width, including all short GFF center cycles below. It does not exclude other head schedules.

## Center cycles and synchronization search

The controlled cyclic-body SCC search (not the adversarial-clock classifier) found 986 primitive period-four head/body states on components admitting both F and G, and 738719 for period five. Actual infinite exteriors with primitive period-four bulk, initialized with all these head classes, all four orientations, and all head caps of length <=3, yielded no exact repeat: length-3 sweep 1,423,784 roots, 22,271,283 steps, 1,422,440 unsafe/body-period stops, 1,344 width-cap stops, zero cycles. Period-five length-one sweep was interrupted after at least 3.4 million roots; zero cycles reported before interruption. Neither result is an all-width exclusion.

The true center graph (center caps <=5, initial cap empty, both head bits allowed, exact center dynamics) reached a 2,000,000-state cap with 1,619,108 expanded. The expanded graph contained 16 genuine cyclic components with 478 vertices: fourteen short GFF components (six/twelve clocks), a 34-vertex component, and a 348-vertex component. The short cycles are excluded by the analytic head argument above. The graph is capped: absence of further cycles is not established.

Example genuine center-only six-cycle, using head 11/2/5 and no center collar. Row data are (head, center or -1 for even, periodic q in order from center outward, next growth):
 (11,-1,[16,4,4,16],1)
 (2,7,[11,8,11,14],0)
 (5,5,[3,18,3,10],0)
 (11,0,[8,16,8,0],1)
 (2,-1,[8,15,15,8],0)
 (5,-1,[17,11,11,17],0)
 Return adds one folded pair, if exterior were compatible. The exact head obstruction proves it is not.

Next, synchronized each expanded cyclic center SCC with all exterior prefixes of K pairs, including genuine low carry zero and both possible actual high carries at the unobserved cut. Retain only paths in the same center SCC; compute greatest subset having at least one outgoing edge.
 K=1: 478 states, 478 survivors, 16 components.
 K=2: 9082 states, 5696 survivors, 8 components.
 K=3: 172558 states, 91944 survivors, 1 component (348-vertex SCC).
 K=4: 3278602 states, 1456488 survivors, same component.
 This is a necessary prefix abstraction, not a finite seed. The K=4 extracted product cycle has 386 clocks and 148 growths, with true centered collar empty, but its actual full exterior continuation is missing.

Finally enforce the exact periodic continuation immediately after the four-column exterior, not adversarial carry: enumerate all 348 center states, all 19^3 possible remaining exterior coefficients and all four halfwidth residues, with the actual carry supplied by the periodic body. Advance an exact head segment of K+7 columns, require all output columns beyond K to equal the updated centered body in absolute phase, enforce actual center graph transition, and follow the resulting deterministic finite partial map. All 9,547,728 states processed; no cycle. This excludes a physical stationary cap of width <=4 **for this particular discovered 348-state center SCC**, not larger caps, moving cuts, other SCCs or other bodies.

Next useful target: the surviving 348-state center SCC with larger/moving exterior cap, using the exact synchronized prefix gate and actual periodic port, or a different nonperiodic renewal. No Lean executable or original checker run was available in this session; nothing above is labeled kernel accepted.
