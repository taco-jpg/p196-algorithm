# Free-calendar center/exterior prefix product (2027-01-02)

OPEN. No accepted decimal Lychrel witness. Paper construction and external computation, not a Lean theorem. Entry latest listed commit 9094b95f9c70294ab1ae8d274ed18693da2a23c3; main README reports unresolved. Read required free-calendar-periodic-quotient-20261231 README (blob 6a3479530600c012fd178632b52cd794058515f7), original FoldedCarryTransducer/Definitions.lean, earlier mixed-block-prefix-pruning, p53-nested-free-port-core and exterior_census. Unlike the fixed P53 section or a free-port core with prescribed growth, this couples arbitrary core growth calendars to physical exterior prefixes without enumerating temporal periods.

## Exact all-time construction and product

All coefficient words units first. Write Q = H 9^k C 9^k rev(H), H nonempty with first coefficient positive, C a nonempty symmetric canonical core with first coefficient not nine and even true middle when odd. All coefficients 0..18. Let b be one if C[0]<9, zero otherwise. Normalizing C from b necessarily ends with 1-b: every nonnine resets carry and the final coefficient equals the first. Normalize H from zero to low digits A and require outgoing carry b. Normalize rev(H) from 1-b to digits E and overflow g; put B=rev(E). These are actual physical carries. The two nine stocks transmit their respective carries and emit 9(1-b),9b.

At a flat clock the new outer head is A_i+B_i; at growth it is A_0+1, A_i+B_(i-1) for i>0, followed by 9(1-b)+B_last. Normalize C from b to D. The full new center coefficient row is fold(D) on flat and fold(D appended with 9b) on growth, where fold sums the word with its exact reversal, including the actual extra digit. Strip r outer nine pairs to obtain C'. At growth one stock pair was consumed to generate the enlarged head and inner width, so k'=k-g+r if keeping the enlarged H'. Equivalently k'=k+|H|-|H'|+r after removing any trailing nines from H'. The new true parity is old parity XOR g; the center coefficient is literally twice its actual digit. At k>=2 the stock gives a mirrored mismatch in both flat and growth cases (growth moves the reflected index by one). Normalization of Q is canonical since H[0]>0.

For fixed padded outer width K, retain the first K head coefficients (pad shorter heads with stock nines). Require actual low carry b and high incoming carry 1-b at cut K. On growth require B_last=9b so the extra coefficient at K equals nine and the padded width stays K. Then k'=k+r. Thus a directed cycle of these exact coupled states yields a nondepleting finite seed: choose k>=2 initially, iterate cycle, accumulate nonnegative r, and use the mirror mismatch at each step. Over a cycle of C, 2 sum(r)=sum(g), so the gain is strictly positive: a zero-growth complete return would repeat a positive ordinary integer after strict reverse-add growth. This construction uses arbitrary mixed temporal blocks and both parities, not a prescribed clock. No cycle was found.

For width-limited canonical C (at most W paired columns), generate both possible growth transitions at every C, keeping the exact normalized center, strip and next b. Remove indegree-zero vertices repeatedly; this cannot remove a cycle. Couple every remaining C to a physical exterior prefix of length one, trying both incoming high carries and requiring the actual outer overflow g. More generally at depth K, normalize the prefix from both sides, leaving just the inward high carry free. Its first K target coefficients are exactly A_i+B_i or A_i+B_(i-1), with B_(-1)=1 on growth. For any genuine cycle the prefix is one of these edges. Retain only vertices in cyclic SCCs. Lift by all 19 possible new coefficients at the next depth and repeat. Projection of any genuine wider cycle is a closed walk at every smaller depth, so this pruning is necessary with no restriction on temporal period. Exact edges at each K additionally enforce both stock carries and the growth-delay condition above. A genuine bounded outer cap can be padded to constant width K with nines once the stock is sufficiently long. For an infinite trajectory with both cap widths bounded, the stock tends to infinity because the original positive integer increases without bound, hence eventually permits this padding. The finite exact graph would then contain a cycle. Thus the absence of exact cycles excludes that bounded architecture, even nonperiodic proposed calendars. The relaxed surviving SCCs are NOT physical returns.

## Reproduction and output

    g++ -O3 -std=c++17 core.cpp -o core
    ./core 4 > core4.txt
    OPENBLAS_NUM_THREADS=1 python3 lift.py core4.txt 13
    python3 check.py

Core roots 1433530, edges 1632434, indegree-pruned vertices 110744. The center allows up to 4 pairs (up to nine coefficients total). Product run columns K, tested vertices, relaxed edges, cyclic vertices, cyclic SCC count, exact edges, exact cyclic vertices:

    1 1993392 2317346 31564 2 464692 0
    2 599716 759836 66012 2 136542 0
    3 1254228 1607012 100084 2 288467 0
    4 1901596 2448992 165176 2 427039 0
    5 3138344 4052106 260036 8 700453 0
    6 4940684 6371182 432690 8 1102029 0
    7 8221110 10541370 177332 19 1814762 0
    8 3369308 4240874 166146 14 726481 0
    9 3156774 4037116 134692 26 691113 0
    10 2559148 3369134 334916 29 596045 0
    11 6363404 8488092 933294 21 1508160 0

37497704 tested product vertices across depths, including overlapping projections. No exact cycle. Next lift stopped by 15M-state guard (933294*19 exceeds it); K>=12 not covered. At K=11 the original signed packed key wrapped but remained injective modulo 2^64; the code was changed to explicit uint64 with range guard and the complete 11-layer run repeated, with byte-identical output. Independent check.py passed 102538 center arithmetic controls and 76266 expanded actual integer reverse-add comparisons (36480 flat,39786 growth) including the actual width and digit mismatch. These are sampled controls of formulas, not independent exhaustive graph replay. SHA256 of generated core4.txt: 77fbaed0795b5f13b770d4a8dfdc3569b790ea49d7af4f162da1237fb4a66e6c; output of unsigned run 8dbd6ed608fab04c05dc26139eef11435d89f1b1255250c93e6d328aebf9a47e.

Remaining constructive target: extend coupled products with compressed frontier keys and port-aware SCC restriction; alternatively increase core width and derive exact matching exterior via temporal-column search on selected cycles. Neither relaxed SCC growth nor finite nonpalindromic trajectories establish existence. No Lean/lake executable in local runtime; no kernel verification. Serotine authenticated status did not confirm available slot, no join or interference. No unconditional existence or impossibility result.
