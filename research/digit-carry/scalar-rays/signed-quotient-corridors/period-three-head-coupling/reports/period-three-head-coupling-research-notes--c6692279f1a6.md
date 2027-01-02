# Period-three signed quotient bulk coupled to the genuine exterior

2027-01-01. Mathematical derivation and executed exact arithmetic, not a Lean kernel replay or a decimal existence certificate. Read d0c384a524a19522b45249c5908c39fd1d463bca, 967857dc2df8c415779af78bc4226239cabfa9f5, and current main README/recent commits; no accepted existence proof located. This is a different whole-stock period-three search, not a repeat of the staggered-wall graph.

## Exact cyclic equations

For a genuine padded quotient K of N=11K, M=width(N)-1, write the folded digits (x_i,y_i)=(a_i,a_{M-1-i}). In a settled periodic interior take phase indices mod 3. Let l_i=c_i and h_i=c_{M-1-i} be the incoming multiplication carry at the low and high positions, respectively, and let U_i=u_i, V_i=u_{M-1-i} be the analogous ordinary quotient addition carries. These are local phase names, with the common offset into the folded word suppressed. The multiplication scans are
    l_(i+1) = floor((x_i+x_(i-1)+l_i)/10),
    h_(i-1) = floor((y_i+y_(i+1)+h_i)/10).
Using hdigit_j=a_(M-1-j)+c_(M-j)-c_(M-j+1) from the global binary reduction, the two addition coefficients are
    P_i=x_i+y_i+h_(i-1)-h_(i-2),
    R_i=x_i+y_i+l_(i+1)-l_(i+2).
The incoming ordinary carry scans obey
    U_(i+1)=floor((P_i+U_i)/10),
    V_(i-1)=floor((R_i+V_i)/10).
At the reflected boundary i, the exact compensation predicate is
    T_i=U_i+V_(i-1)-h_(i-2)-l_(i+1) >=0.
In particular, the two offsets on the multiplication bits are essential: the high reflected boundary is not the high digit at phase i. This follows directly from b_i=u_i-c_(M-i+1). The virtual output digits at phase i are X_i=(P_i+U_i) mod 10 and Y_i=(R_i+V_i) mod 10. For actual product width increment g in {0,1}, the new folded stock is (X_i,Y_(i-g)). This includes an added leading padded zero if the product grows without a quotient digit-count growth.

For each binary scan, enumerate the two possible incoming bits at phase zero and retain precisely the ones that return to themselves after one block. Every sufficiently deep interior of an actual finite periodic stock satisfies one of these possibilities: composition of the three monotone binary carry updates is constant zero, constant one, or identity, hence idempotent. This argument applies first to the two multiplication scans and then to the two addition scans with their now-periodic coefficients. All six digits and both true g possibilities are enumerated. The graph excludes constant stocks to study persistence of nonconstant period-three bulk. Allowing independent choices at subsequent steps is an overapproximation, not an exact global closure assertion.

## Couple to the true product exterior

If the actual product N has leading digit A in 1..9, units B in 0..9, and incoming carry e at the leading column, the necessary outer transition is
    g=[A+B+e>=10],
    A'=1 if g=1 else A+B+e,
    B'=(A+B) mod 10.
This is valid for all widths >=2 (as is the case for the long stocks here). No autonomous interior growth calendar can violate this relation. For example, four successive G clocks are impossible: after the first G the leading digit is 1; any following G requires units 8 or 9 and gives units 9 or 0, respectively. From 9 the next G gives 0, and from 0 a G is impossible. Thus a bulk SCC whose only edges are G cannot represent a sustained genuine finite orbit.

Take the direct product of the nonconstant bulk graph with this 90-state head automaton, nondeterministically allowing e=0 or 1. Remove nodes of zero indegree or zero outdegree iteratively, then compute SCCs by two-pass DFS. Removing these nodes is sound for every cycle; it is not a claim about arbitrary transient prefixes. Any infinite path remaining in a finite graph eventually stays inside an SCC. For an actual indefinitely growing finite orbit with a persistent nonconstant period-three stock and these settled equations, the eventual SCC must contain growth. The product still ignores the exact linkage of head carry to interior and ignores center compatibility, so surviving SCCs are necessary candidates only.

Executed bulk3.cpp:
    checked 1002870 good 695973 edges 1379646 active 689823 toConstant 12300
    core 3354 5496
    sccs 477 recurrent 27 growth 16 growth+charge 16
    product 301860 505332 trimmed 5742 9540 projected 1494
    product sccs 1080 recurrent 12 growth 12 growth projection 1314
The first count enumerates settled carry tuples; each graph edge is deduplicated by destination, clock, and local multiplication charge. Product edges may have parallel representations. The 1314 projected words are the narrowed candidate phases in growth-containing SCCs. The code writes core3.txt and growth3.txt. This is not a proof that any of them has a finite exterior or actual recurrent center.

## Exact lifting attempt with the true center and arbitrary repetition

Let the folded quotient be P B^r S, B a three-pair block, and z=-1 for even M or an actual digit z in 0..9 for odd M. Use the previously derived repeated-stock pumping (d983a571 and 967857dc): for r>=25 every necessary scan settles on a repeated interior, with finite prefix and suffix independent of r. Each elementary shift loses at most one marked block from either end; each binary scan loses at most one more block at either end, since the complete-block bit map is idempotent. The reflected signed carry is a difference of two binary streams, and the width and palindrome tests depend only on fixed caps and presence of a violation in a nonempty repeated block. Twelve trim copies per end suffice, so r=25 is a representative with one marked output block, and all other exponents share its terminal classification and have output P' D^(r-24) S'. Use full ordinary integer digits of N and N+rev(N) for an independent exact check of every representative transition; then check the two extra exponents 26 and 31 on every accepted edge.

Normalize by absorbing full matching blocks from either cap. Also use the exact phase-shift identity c(abc)^r=(cab)^r c, where c is the final letter of the old block and the last letter of the left cap. Absorb additional matching blocks after the phase shift. This gives exact integer gain da in the repetition counter. A closed safe control walk of nonnegative total gain would be sufficient for an all-time finite witness by taking the initial exponent large enough for all negative prefix gains. No such walk is asserted here.

Enumerate each of the 3354 nonconstant words in the unrefined two-sided trimmed bulk graph (a superset of all 1314 projected growth SCC phases) as the entire initial folded stock B^r, with all eleven genuine center choices and no caps. Follow the deterministic exact symbolic control, allowing arbitrary generated caps and even collapse of the marked block into a constant. The finite recursion records minimum prefix gain, flags repeated controls, and has explicit emergency cap/depth exits. All cases resolve; neither exit occurs.

Executed finite3.cpp:
    roots 36894 resolved 36894 states 61398 terminal 7601 13170 11657 949 maxlen 13 minGain -4 threshold 29 cycles 0 nonneg 0 exits 0 audits 56042

Terminal categories: invalid padded width, negative compensation, zero multiplication charge, literal palindrome. Counts are distinct memoized control states. Consequently for each *valid* bare B^r root in this enumerated subset, with r>=29 and any true center, at least one required corridor predicate fails by transition 14. This includes arbitrarily large finite widths, not just the sampled exponent. It is not an exclusion of all period-three roots: outside-core initial blocks, short exponents, and nonempty initial caps are not covered. Nor does exiting the corridor imply a palindrome.

The follow-on exhaustive single-cap exploration of the 1314 projected growth phases was attempted but timed out; no result is claimed for those roots. Next constructive target: use the reduced head-product SCCs to constrain simultaneous cap and actual center return, rather than unrestricted clocks or assuming a local cycle suffices.

## Reproduction

    g++ -O3 -std=c++17 bulk3.cpp -o bulk3 && ./bulk3
    g++ -O3 -std=c++17 finite3.cpp -o finite3 && ./finite3 core3.txt
    python3 audit3.py

Independent seeded Python literal-integer audit: 8112 valid random finite stocks with arbitrary caps and actual centers; 4492 genuine G clocks; 5687 satisfy all three local compensation tests. All local scan equations, reflected signed index equations, and physical output folded digits match exact integer arithmetic. The 56042 C++ audits additionally check affine finite lifting at two distinct exponents each. These finite checks validate the implementation; the all-width lifting rests on the symbolic repeated-stock argument.

Executed file hashes independently fetched from main and matched:
    bulk3.cpp a62e52dcbc62c65320e63f3309d906123adcbc8f
    finite3.cpp 718afa53c9b15e0851200b69a36337a2074adccf
    audit3.py eba73abf54bc51af26384969b794d9002b3ff352

Lean 4.19.0 not installed locally; no new kernel acceptance, no all-time seed, no Work/Codex or paid credits used.
