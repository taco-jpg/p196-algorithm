# Free-calendar centered periodic bodies (2026-12-31)

**OPEN. Paper construction criterion and exact computed results, NOT Lean-verified. No finite decimal Lychrel seed found.** Original operation and definitions unchanged. At entry main 03af772f26bd472602753d3949e46629d5ef1442 and repository README did not report an existence proof. Previous checkpoints: [periodic quotient](../free-calendar-periodic-quotient-20261231/README.md), [joint SMT](../free-calendar-joint-smt-20261231/README.md). This search fixes an exact centered periodic body while leaving the actual growth calendar free, rather than fixing a P53 exterior.

## Sufficient all-time construction

Let the symmetric raw coefficient row be Q=C ++ w^infinity[0:M] ++ reverse(C), where C is a nonempty fixed-width folded exterior cap, all coefficients in [0,18], C[0]>0. The body word w has period p, M>=2p, and w[j]=w[(M-1-j) mod p]. If M is odd, w[(M//2) mod p] is even: the actual central digit is that coefficient divided by two. The full raw row is realizable as genuine mirrored decimal digit sums.

For non-all-nine w the forward carry l at the cut is the sign (>9) of the nearest non-nine to its left in the periodic word, and the backward carry h is the sign of the nearest non-nine to its right. Normalize the period with these two incoming carries, obtaining low digits A and high digits B; both scans close their carries. The body map is w'[i]=A[i]+B[(i-g) mod p] for actual overflow g. Reflection of the period is preserved about the axis for M+g, and the new true center when present equals twice its actual normalized digit.

Scan C low-to-high from zero; require the outlet to equal l. Scan C high-to-low from h; this yields the actual exterior overflow g and high digits b. If g=1 require b[-1]=B[-1], the original pending-high seam. The new C consists of low digits plus b (F), or low digits plus [1]++b[:-1] (G). The full original folded successor is C' ++ w'^infinity[0:M+g] ++ reverse(C'). This equality holds for every M>=2p of the required residue: every complete period returns both carries; the first G position is precisely the tested seam; reflection and the genuine center are obtained by actual normalization.

A cycle of (C,w,M mod 2p) has total growth a multiple of 2p. This is positive: otherwise the full raw row returns with the same M, its normalized positive integer repeats, and ordinary reverse-add strictly increases positive integers. If every w contains a coefficient >=10 and a coefficient outside {0,11}, the original two Bad patterns cannot occur at any phase. Choose any sufficiently large finite M of the initial residue and realize Q by genuine digits. Its first ordinary image is an actual positive Lychrel seed by induction on the number of laps. This conditional paper proof lacks a physical returning cap.

## Necessary graph on head and body

Choose the actual high incoming bit v at the head coefficient q>0, set (g,b)=divmod(q+v,10), q'=q mod10+(1 if g else b). Combine the periodic body map and m'=(m+g) mod 2p. This finite graph relaxes only the requirement that a single cap realize all chosen head carries. Restrict to minimal spatial period p and robust high/non-{0,11} body. Every physical periodic solution lies in a growth SCC.

| p | vertices | edges | growth SCCs (vertices,edges,growth edges) |
|---:|---:|---:|---|
|1|234|216|(36,54,20)|
|2|4824|3434|none|
|3|20736|21327|2 x (12,12,6), 4 x (18,18,6), 2 x (24,24,6)|
|4|231696|259880|8 x (24,24,8), 1 x (1392,2080,680)|

All p3 growth SCCs are simple cycles, with fundamental calendars (GF)^6, (GFF)^6, (GFFF)^6. The p4 large SCC supplies genuinely variable clocks. There are 1584 live p4 states in total. Both g and actual next head must select the successor; g alone is insufficient.

## Unbounded-width bridge searches at specified temporal periods

The adjacent bidirectional search uses complete temporal port tuples (l,h,z), z=-1 on F and the pending high digit on G. Outer root (0,g,1) on G, (0,0,-1) on F. Every spatial column is a cyclic temporal coefficient path, with exact forward/inverse digit equations; temporal bitset reachability prunes only impossible closing q values. With a nonzero growth count an outer-root cyclic head cannot contain zero: positive q stays positive and every G emits a positive q. Thus the head positivity filter does not eliminate a valid bridge that revisits that exact port. EMPTY means exhausted frontier, not width cutoff.

The three p3 robust fundamental calendars ended EMPTY: T12 forward 641/backward 1728; T18 forward 130/backward 384; T24 forward 269777/backward 127896 retained states. T24 P53 Opp9 root independently closed at 65 states without any of 18 p3 centered targets. The open-block relations for T12 and T18 have nontrivial SCCs (15 values and {9,11}), so no elementary lifting to all temporal multiples.

Sixteen p4 calendars from shortest cycles in the live SCC all ended EMPTY at their exact temporal periods, unrestricted finite cap widths:

| calendar G=1,F=0 | forward | backward |
|---|---:|---:|
|100001010101001011|129|1088|
|100001010101010101|257|1408|
|10000101010101011|129|1664|
|100001010111000101|65|80|
|100001011100001011|65|224|
|100001011100010011|3233|3488|
|100001011100010101|65|512|
|100001110001001011|65|800|
|100010001010101011|129|2176|
|100010010101001011|129|192|
|100010010101010011|129|144|
|10001001010101011|129|1664|
|100010011100010101|65|144|
|100010100111000101|65|80|
|10010101010101010|6137|5952|
|1010101010101010|39169|14976|

## Free-calendar physical synthesis

Enumerate every cap of width 1..4 at every live p4 state fixing only its actual first coefficient. Deterministic partial update calculates g and next head from actual cap carry and requires a live successor. Exhaustive scout: 11,468,160 starts, 3,941,050 accepted transitions, every path failed the gate, max passing depth 12, no horizon reached. For each width 5..30 sample 200000 caps: 5,200,000 starts, 1,788,534 accepted transitions, no surviving path, largest depth 13. Samples do not exclude larger widths. Independent arithmetic control: 100000 attempted edges, 29752 accepted, 119008 exact full integer reverse-add comparisons (four lengths per accepted edge), all agreeing and nonpalindromic.

Moving-cut scout directly normalized a complete symmetric reference row, found maximal p-periodic suffix through the true center, and removed complete periods retaining at least 4p folded periodic pairs. Candidate cycles would require exact per-edge pump checks; the scout alone is not a proof of closure. For p=1..24: 359236 canonical starts and 6059499 visited states, no candidate. Targeted moving-cut scout from live p4 states, random cap width 1..60: 500000 starts, 2480662 visited states, no candidate, every run lost safety or periodic suffix by 29 states. Neither is an all-width exclusion.

## Replay

The adjacent source files contain the finite graph, bidirectional carry search, and free-calendar cap scout. Python requires networkx. Profile producer is consolidated from original scripts; it prunes nonrobust phases before closing rather than filtering the final safety mask. Build and run:

    python centered_body.py
    python centered_body.py --live 4 > live4.txt
    g++ -O3 -std=c++17 free_calendar_cap.cpp -o free_calendar_cap
    ./free_calendar_cap 4 200000 < live4.txt
    g++ -O3 -std=c++17 body_bridge.cpp -o body_bridge
    python centered_body.py --p 3 --targets 101010101010 | ./body_bridge 1500000
    python centered_body.py --p 3 --targets 100100100100100100 | ./body_bridge 1500000
    python centered_body.py --p 3 --targets 100010001000100010001000 | ./body_bridge 1500000

Repeat --p 4 with each calendar above. Source/output order may alter intermediate retained counts if smaller-frontier choice changes; EMPTY remains checkable.

## Next constructive gate

The 1392-state p4 SCC supports variable clocks but the fixed cap fails at its exact seam. Seek a moving collar remaining in the same recurrent component and permitting local seam repair, or a two-period body with variable interface motion. A candidate need not repeat the shortest calendar. Temporal multiples and longer variable calendars remain open. No Lean 4.19 executable was available, so no kernel verification is claimed. Serotine registration rejected at capacity; no other agent stopped.
