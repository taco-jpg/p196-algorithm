# Bidirectional port product and mixed-calendar core reduction (2027-01-02)

OPEN. No decimal Lychrel witness. Paper argument and external computations, not a Lean kernel proof. Entry latest listed main commit cf0c9968a1440031963736d5630442ea3ab04c3a. Main README explicitly reports unresolved. Read required free-calendar-periodic-quotient-20261231/README.md, preceding free-calendar-center-head-product-20270102 README and lift.py, and affine/alias checkpoints.

## Exact physical construction and bidirectional search

Use Q=H 9^k C 9^k rev(H), k>=2, with C nonempty symmetric canonical core, b=1 if its first coefficient <9, 0 otherwise. Its normalized digits D have incoming carry b and outgoing 1-b. H has positive first coefficient. Normalize H from zero to digits A, require final carry b; normalize rev(H) from 1-b and reverse its digits to B, with actual overflow g. The next head is A_i+B_i on flat steps, A_i+B_(i-1) on growth (B_(-1)=1). On growth require B_last=9b, so the extra outer coefficient is nine. C becomes fold(D appended with 9b if growth), with r outer nine pairs stripped. Thus k'=k+r. The 9 stocks' opposing carries give a genuine mirrored digit mismatch on every phase, also when growth shifts the mirror by one, since k>=2. True center parity and actual overflow are retained. A physical cycle would prove all-time safety by induction, with 2 sum(r)=sum(g)>0 (strict ordinary integer growth excludes zero gain).

Split H into outside prefix P of length i and inside suffix S of length j. Any full head cycle projects to closed walks in every relaxed prefix and suffix graph. Prefix permits free inward high carry. Suffix permits free outward low carry and, at growth, free delayed outward high digit; it enforces inner carry b low, 1-b high, and inner high digit 9b at growth. Removing noncyclic vertices at each depth preserves every full-cycle projection. Restrict suffix graphs to the 140 core IDs surviving width-11 prefix projection. At the join normalize P low from zero and S high from 1-b; outgoing bits l,v are incoming carries to S low and P high. At growth the high digit z at the last P column is the delayed digit into S. Conditioning on (l,v,g,z) determines each target piece independently. Require both targets in the same next core. Cartesian product of compatible pairs is the exact partial functional graph; separate base-19 codes avoid integer overflow. A cycle, not relaxed SCC survival, would be a physical all-time construction.

## Reproduce

From this directory (Python 3, numpy, scipy, networkx, g++):
    g++ -O3 ../free-calendar-center-head-product-20270102/core.cpp -o /tmp/p196core
    /tmp/p196core 4 > /tmp/core4.txt
    OPENBLAS_NUM_THREADS=1 python3 prefix.py 11
    OPENBLAS_NUM_THREADS=1 python3 suffix.py 7
    g++ -O3 cycles.cpp -o /tmp/p196cycles
    for j in 1 2 3 4 5 6; do python3 factor.py 11 "$j" && /tmp/p196cycles; done
    python3 control.py
    python3 temporal.py

Use a dedicated runtime: scripts use fixed /tmp filenames. Largest next.bin ~1.13 GB. Prior core enumeration reproduced: 1433530 roots, 1632434 edges, 110744 indegree-pruned core IDs. Prefix reproduction matches all previous layer counts, 933294 cyclic states at width 11. Restricted suffix graphs have four cyclic SCCs at each depth 1..7; respective cyclic vertex counts 318,714,1748,4836,12712,34634,93286.

Exact joined products (head width, vertices, guard-valid vertices, exact edges, cycle vertices):
    12   1886354   1419361    653256   0
    13   5452692   4985353   2158022   0
    14  13427942  12960949   5180762   0
    15  38383950  37916957  15141921   0
    16  99154472  98686441  40272434   0
    17 283265266 282795159 116268232   0

Total 441570676 product vertices, 179674627 exact edges. Width 18 would have 829468646 vertices; not executed. Widths 12 and 13 independently checked by direct full-head normalization and scipy SCC: identical guards, edge counts, zero cyclic vertices. control.py passed 59811 independent expanded integer checks at reserve sizes 2,5,13 (40230 flat,19581 growth), including canonical width, carry, true center and actual palindrome mismatch. Sampled controls are not exhaustive independent graph replay. Combined with preceding widths 1..11, the computation excludes the stated architecture with core width <=4 paired columns and head width <=17, arbitrary calendar. Not an all-width exclusion.

## Unbounded spatial synthesis on prescribed temporal blocks

The induced 140-ID core graph has 146 edges and four SCCs: simple cycles of lengths 9,9,16, and a 106-vertex SCC with 108 internal edges. Its elementary cycles have lengths 24,42,42. Arbitrary mixed returns need not be an elementary cycle.

For a closed core calendar T, build the head from stock outward. At each phase port (l,h,z) stores low carry exiting current coefficient, high carry entering it, and required current high digit on growth. Initial ports (b,1-b,9b if growth else -1). Choose coefficient q and low incoming u, high outgoing v, digits a,B satisfying divmod(q+u,10)=(l,a), divmod(q+h,10)=(v,B). Flat q_next=a+B and new port (u,v,-1). Growth requires B=z, chooses digit w, q_next=a+w and new port (u,v,w). A temporal cyclic path of q values represents one exact spatial column. Enumerate all such paths, using backward reachability to prune only impossible temporal closures. Outer terminal (0,g,1 if growth else -1), with every outer coefficient positive, is precisely the physical outer boundary. A terminal path gives a finite full head for that calendar at arbitrary spatial width; every such head gives a terminal path. The code retains predecessors to reconstruct candidates.

Direct elementary-cycle searches (period, starting ID, reached states, expanded states, temporal edges):
    9 96     29771 29771 29787 CLOSED
    9 37632  29771 29771 29787 CLOSED
    16 40544 100001 86964 100001 TRUNCATED
    24 3463  100001 12076 100001 TRUNCATED
    42 4609  100001 1 100001 TRUNCATED
    42 41988 100001 1 100000 TRUNCATED

No candidate. Truncated counters may depend on wall time/order. The two completed graphs exclude direct same-period nine-clock returns at all spatial widths, not temporal multiples. Distinct remaining construction: exact port-vector factorization across concatenated 24/42-clock mixed blocks in the 106-core SCC rather than elementary-cycle searches. No physical completion established.

Lean/lake unavailable locally; no new Lean theorem or kernel check. Serotine authenticated status did not confirm a vacant slot; no registration or agent interruption. No unconditional existence or impossibility result.
