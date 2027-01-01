# Physical periodic bulk: exact head/center gates and movable interface scout

2026-12-31. No Lychrel witness or new Lean kernel check. Reviewed affine-contact-and-helical-cap-20261231/README.md and the latest alternating-parity-variable-reserve physical bootstrap (951c136770202864d1c3f76b4bc86a1dabd86146). This direction uses different short odd spatial periods and the autonomous physical calendar, not the closed P53 T24 graph or P53 cap cycles.

## Exact finite attachment gates

Use folded pair sums q, low carry l_i entering position i, high carry h_(i+1) entering from the right, and digits L_i=(q_i+l_i)%10, H_i=(q_i+h_(i+1))%10. With actual growth g in {0,1}, the existing folded positions update to L_i+H_(i-g), with H_(-1)=1 at the actual head on G. A non-nine periodic body R of period p has unique periodic low/high carries, fixed by nearest non-nine in the relevant direction. Start with a finite prefix cap of k cells and a body of m>=p cells. Compute cap L from physical l_0=0; require its outgoing low carry equal the body's ring l_0. Compute cap H from the ring high port h_0; the outgoing high carry is the genuine growth bit g. On G additionally require the cap's last H equal the ring's H_(-1). These are sufficient exact attachment gates; on F there is no pending digit gate. The cap and periodic body then evolve by the same exact formulas, without prescribed clock.

True center gate: with ring indices modulo p, even total digit width requires h_m=l_m; after F remains even and after G becomes odd with center coefficient 2H_(m-1). Odd width with center coefficient c in {0,2,...,18} requires h_m=floor((c+l_m)/10). Define D=(c+l_m)%10. F retains odd width with c'=2D. G makes width even and appends the folded cell D+H_(m-1), so exact ring continuation additionally requires D=L_m. Update m mod p only when a new folded cell appears. This gives an exact finite-state full attachment criterion for fixed k,p and a nondegenerate periodic body. A recurrent state with at least one odd folded coefficient at each phase would yield a genuine positive finite seed by floor/ceil splitting and strong induction; the body length cannot decrease. No such recurrent state was found below.

Independent physical check_interface.py compared these formulas, including real center/parity and actual growth, against Python integer n+int(str(n)[::-1]) for 145475 admissible transitions (130236 F, 15239 G; 13435 even, 132040 odd). These are arithmetic tests, not Lean verification.

## General obstruction: naked periodic attachment cannot persist

For zero cap, require exact periodic low port l_0=0 and, on G, H_(-1)=1. All physical q_0 must be positive. At a G, l_0=0 implies q_(-1)<=9, and h_0=1; H_(-1)=1 therefore forces q_(-1)=0, h_(-1)=0. The following backward zero propagation holds in the periodic extension:

* F: if the output k cells immediately left of the cut are zero, the input k cells there are zero. Starting at -1 with low outgoing l_0=0 and high incoming h_0=0, the two nonnegative residues in the output must both be zero. Since q_(-1)<=9, H_(-1)=0 gives q_(-1)=0; L_(-1)=0 gives l_(-1)=0 and h_(-1)=0. Repeat inward to the left.
* G: if the output k cells immediately left of the cut are zero, the input k+1 cells there are zero. First the growth gate forces q_(-1)=0 and h_(-1)=0. For each output zero L_i+H_(i-1)=0, starting at i=-1, L_i=0 forces low incoming l_i=0 since q_i=0; H_(i-1)=0 with h_i=0 and low outgoing l_i=0 forces q_(i-1)=0 and h_(i-1)=0. Repeat for all k output zeros. This also holds for k=0 by the initial growth gate.

Backward induction from any last G shows r consecutive-in-history matched growth steps (intervening F allowed) require r immediately preceding zero cells at the starting cut. For r>=p this contradicts q_0>0 by periodicity. Thus there are at most p-1 G steps in any exact naked-port-matched history. Also at most four consecutive F are possible: on F the actual leading pair sum updates to 2q_0+h_1>=2q_0, starting positive, while the source q_0<=9 on each F. Hence total matched transitions <=5(p-1)+4. This proof does not assume a prescribed clock, an odd period, or a particular ring profile. It is an analytical exclusion for exact direct attachment, not a global reverse-add obstruction. It motivates a real exterior cap with a different pending residue. The proof is unformalized in Lean.

## Fixed short caps, independent autonomous-clock scan

capring.cpp enumerates all nonuniform-nine odd-period complementary-reflection bodies R=(9,a_1,...,a_s,18-a_s,...,18-a_1), with all rotations, and all k-cell caps with positive q_0. Iterates the exact head gates until a failed gate, uniform-nine ring, or repeated state. No fixed calendar and no center restrictions are imposed in the scan, so any accepted physical full closure in this scoped nondegenerate architecture would have to pass this relaxed head test. No cycles in these domains:

| p | k | seeds (rotations counted) | longest passed head history |
|---|---|---:|---:|
|3|1|972|5|
|3|2|18468|7|
|3|3|350892|11|
|5|1|32400|6|
|5|2|615600|12|
|5|3|11696400|13|
|7|1|864108|8|
|7|2|16418052|12|
|9|1|21111840|10|

Total 51108732 initial configurations. This excludes only these specified stationary-cap exact port architectures staying nonuniform-nine. Degeneration to uniform nine is deliberately not analyzed by this scan because its periodic carries are ambiguous. This is an exact integer computation, not an exhaustive proof about arbitrary exterior caps, other periods, moving interfaces or the existence question.

## Pivot: movable two-interface renewal

Instead of rejecting the first boundary mismatch, mobile.py propagates the complete genuine folded word and real center using original carries, and simultaneously evolves the periodic body by the actual g. At each clock it locates the longest surviving exact periodic interval (at least two periods), allowing both exterior and center guards to change width or absorb mismatches. It searches for a repeated normalized state (prefix guard, suffix guard, true center, absolute-phase ring, body length modulo p) with nondecreasing surviving length. A candidate would still need an insertion certificate along the entire lap; raw normalized recurrence is not sufficient. The certificate can use a periodic p-cell insertion at an internal cut with matching low/high carry and G pending digit. Since p cells return both carry ports and pending digit to their original values, all other original digits, including the true center, remain unchanged; the inserted output cells form one new period. Choose compatible interior cuts at every phase before claiming arbitrary pumping.

Completed seeded scout: 3000 random draws, 2851 positive-leading configurations, six body periods, p in {3,5,7,9,11}, independent head/center guard lengths 0..6, real parity/center, 180-clock limit. 2602 lost the two-period interval; 249 reached uniform-nine degeneration; zero normalized nondepleting returns. Longest tracked interval lifetime 73 clocks (p11, then lost). A separate larger run timed out; no completeness claim for it. Loss of a tracked interval is not a palindrome certificate and not a global no-go. The dynamic guard version is the useful remaining constructive architecture, particularly with known physical 79-cell cap defects rather than these random short guards.

## Reproduce

    g++ -O3 capring.cpp -o capring && ./capring
    python check_interface.py
    python mobile.py

Next gate: use exact moving interface and periodic insertion compatibility with the actual post-bootstrap P53 boundary defects, or derive a variable-width guard recurrence with positive net stock. No proof, no witness, no altered definitions, no new axioms. Lean executable unavailable locally; Serotine authenticated but new registration rejected at agent capacity; no other agent stopped.
