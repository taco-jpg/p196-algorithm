# Delayed-return stock seam, 2026-12-31

**Existence unresolved; no Lean-checked theorem claimed.** Original operation and definitions unchanged. Checked current repository state and checkpoint 2988f90fd609a1841e5451016ae96a8bb506e15d.

## Exact all-time construction criterion

Stack T instances of the original folded carry transducer (lean/P196/FoldedCarryTransducer/Definitions.lean) at common exterior-indexed pair columns. At each phase the actual overflow bit g, low and high carry bits l,h and pending digit d are retained. For pair q choose high carry b with floor((q+b)/10)=h. Next state is (floor((q+l)/10),b,(q+b)%10 on G or zero on F); emit (q+l)%10 plus d on G or (q+b)%10 on F. Feed each emission to the next time's transition. The initial state is (0,g,g) and first coefficients must be positive.

For G>0 even overflows in T clocks put D=G/2. Seek a nonempty prefix A and a length-D synchronous loop B with q_T=q_0 and the entire stacked state unchanged across B. Then follow any finite suffix C with a D-cell FIFO initially B: require q_T=FIFO head, pop and append q_0. At the final cut, require that the actual time-T terminal tail equal the FIFO and the optional center return. This gives A B C -> A B B C without prescribing a collar width. The center test tries all eleven choices (absent or raw center 0,2,...,18), starting with empty time-0 tail. At each phase compute actual low carries across the known tail, then reverse carries beginning at the true center: equal to final low for even width, floor((c+low)/10) for odd. Require the reverse carry at the cut to match the saved state; emit the genuine folded tail and terminal extra/center. Growing odd center adds (c+low)%10+d and becomes even, growing even becomes 2*d, flat odd becomes 2*((c+low)%10), flat even stays even. This enforces the actual center.

Safety flags per time are some coefficient >9 and some coefficient outside {0,11}; actual center contributes iff c>9 and c!=0 respectively. For positive canonical rows these exclude exactly the two original bad patterns. Repeating the simultaneous loop inserts its corresponding emitted block at each phase, preserves all cut states, terminal geometry and both flags. Consequently A B^k C -> A B^(k+1) C for all k>=1, every intermediate next integer nonpalindromic. Realize the finite folded seed with leading digits min(9,q), trailing digits q-min(9,q) and actual center c/2 if present. Start at its first actual successor for time-zero safety. Induction yields original DecimalLychrelExistence if a physical accepting endpoint is supplied. No endpoint found. Finite graph decision is complete only for this particular architecture when fully explored.

## P53 T24 result (all suffix widths for specified cut stacks)

For each phase offset 0..11, extract the true P53 exterior from a full physical reference row (MultiwallRecharge source blobs 46e7fa07eba49cd88a456e5e7a2d902f28186f17 and 75932ab0c391ae32e8d3db6969a8e54d49e7dc61) at pair70. First70 pairs return at T24, B=999 is a complete stacked loop; the one-column neutral 9 self-loop is checked. Actual exterior alone supplies all safety flags. Six growths, shift3. Search arbitrary finite C and every actual center.

Offset : states=edges / max depth
0:260571/5; 1:155603/7; 2:151324/7; 3:134034/7; 4:122907/7; 5:188442/7; 6:210404/7; 7:214186/7; 8:208059/6; 9:264610/6; 10:250121/6; 11:266617/6.
Total 2426878 reachable states across twelve completely exhausted queues; zero accepting endpoints. Because every nonroot has an incoming edge and the root has the explicit self-loop, edge count=state count forces exactly one incoming edge per vertex. The graph is a rooted tree plus the root loop. After arbitrary initial stock repetitions, all possible return collars have at most seven further columns, and no actual center fits. This is an all-width computational exclusion for the twelve specified P53 T24 cut-state stacks only, not T48 or general nonexistence.

## Verification and reproduction

- 2000 independent direct decimal trajectories, 814 positive-even-growth stacks, 11046 synchronous column checks, 157 true return-center tests.
- Offset0 BFS, heuristic-priority and exact backward viability pruning produced identical 260571 nodes/edges and mismatch histogram. All twelve searches repeated with depth instrumentation. Independent full Python replay offset4 timed out; not a completed second check.
- General graph T2..11: 2036 calendars, two capped at T8, 268761 prefix states, 11 loop roots and 10801 suffix states, no endpoint. T12 interrupted. T48 interrupted; pruned run intermediate milestone 79886 states, best mismatch21, no verdict.
- Exact published source SHA readbacks match executed bytes: anchor_compact.cpp 61d36331db1146322976166f21324275cd6ded5b; slip.py 78dd6232e2c9109299e69a1c6a97361b13669e1a; anchor.py 4431c45598ddb5dbad11037cb98a1cd2d52fdb79.

Run:
    python slip.py test 2000
    python roots24.py
    g++ -O3 -std=c++17 anchor_compact.cpp -o anchor_compact
    for i in $(seq 0 11); do ./anchor_compact 1500000 0 < root24_$i.txt; done

C++ int FIFO encoding is certified only for the executed T24,D3 scope. Local archive preserves full report, depth/wide/pruned variants, roots and logs. Lean unavailable; no kernel check. Serotine returned AGENT_LIMIT; no other agents stopped or impersonated. Next: exploit the shallow arborescence for exact two-lap relational composition or seek a genuine mixed-calendar exterior. Jan4 preferred / Jan5 absolute deadline, existence still unresolved.
