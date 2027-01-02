# P53 moving-cut (sheared temporal cylinder) connector — 2027-01-01

OPEN; no decimal existence witness, not Lean checked. Main README 883cd9f73b9cb847899faca442af6a76dc0c1275 and recent main commit 623e28c5b95156d78ea6943d9af70174884e2240 checked. Required free-calendar-periodic-quotient README blob 6a3479530600c012fd178632b52cd794058515f7 read, as well as p53-bidirectional-exterior and p53-nested-free-port-core.

## Exact moving-cut reduction

Fix the P53 12-clock exterior and take T a multiple of 24, so true parity returns. Let G_t denote its genuine growth flags and P_t its outgoing low stock carry. For an exterior-indexed coefficient q(t,i), an inward port is (l,h,z) where z is the previous high emitted digit on growth (or -1 on flat). Let u,A=divmod(q+l,10); choose binary v with B=q+v-10h in [0,9]. The output q' is A+B on flat or A+z on growth; the next inward port is (u,v,-1) or (u,v,B). These are the original physical normalization equations, not projected carry-only dynamics.

Allow the connector to move inward by d columns per lap: q(T,i)=q(0,i-d). Carry a queue of the preceding d phase-zero coefficients in the spatial graph. Each edge enumerates all q_0,...,q_(T-1) meeting the local equations with q_T equal to the first queue entry; then shifts the queue and appends q_0. At either homogeneous nine-stock cut the queue is all nines and the ports are (b_t,1-b_t,9b_t) on growth, (b_t,1-b_t,-1) on flat. The source uses b=P. The target may use any binary schedule, in particular any of the three previously discovered free-port genuine center cycles. This graph permits different coefficients and ports in consecutive temporal blocks.

A path to a compatible core is a sufficient construction: attach it after the known returning P53 exterior, pad both sides with nine pairs, and attach the actual free-port center. The finite path gives each phase's connector word; the queue condition ensures the sheared wrap agrees with the nine stocks outside that word. The independent exact center recurrence determines the inner stock width at each phase. All phases fit with sufficiently large initial stocks. Per lap the outer stock gains d, the inner stock gains sum(G)/2-d=T/8-d, since full physical width gains sum(G) and parity returns. Thus 0<=d<=T/8 permits both stocks to remain at least two forever after choosing finite initial reserves. The opposing stock provides an actual digit mismatch (on growth use the shifted high digit inside the stock). Every coefficient row is symmetric with actual center, and the positive exterior and even odd-center coefficient make it realizable by actual decimal digits. The prior exact one-stock argument then takes the first ordinary image as a positive seed. No such compatible path was found.

## Executed finite closure

Run node closure.js. Table reports exact forward graph size where complete; partial counts otherwise. The opposing-stock count includes the initial port and only counts a state when its entire queue is nine.

| T | d | states | edges | processed | complete | opposing stocks |
|---:|---:|---:|---:|---:|:---:|---:|
|24|1|1213|1213|1213|yes|1|
|24|2|11991|11991|11991|yes|1|
|24|3|250121|250121|250121|yes|1|
|48|1|77821|77821|77821|yes|1|
|48|2..6 (each)|150000|150000|8193|no|1|

Hence all admissible positive shear amounts for T24, and d=1 for T48, fail to connect P53 to ANY different opposing stock schedule at any finite connector width. This is stronger than excluding only the three existing core schedules. It is not an all-temporal-period exclusion. The five remaining T48 runs were truncated. Zero-shear was treated in the earlier all-period fixed-cut certificate.

An additional bidirectional search using the same local tables tested 12 (core,d) combinations; no joins. Independently replayed 19,590 sampled forward/inverse edge instances against explicit digit equations and memory shifts, no mismatches. Those controls are auxiliary, not independent proof of graph completeness. The included concise forward closure is the reproducible exclusion computation; it uses the identical forward enumeration from the executed search with the unused reverse routines removed.

No Lean binary available locally. Serotine status authenticated but did not disclose an available slot; no agents interrupted. No unconditional existence theorem claimed. Remaining target: higher shear/period or nonperiodic moving interfaces that are not constrained to one stock schedule per lap.
