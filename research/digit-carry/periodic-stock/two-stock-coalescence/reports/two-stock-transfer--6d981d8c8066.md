# Independent two-stock splice and exact transfer at coalescence (2026-12-31 Pacific)

OPEN: no actual decimal Lychrel witness. Paper proof of a sufficient all-time construction, exact C++ computation and Python integer controls. Not Lean checked. Original Lychrel196 reverse10, step, orbit, IsLychrel unchanged.

## Exact construction and resource transfer

Let a normalized state be (H,A,J,B,Z,c), with H nonempty, H[0]>0; all coefficients in 0..18; c absent or even in 0..18. Put p=|A|>0, r=|B|>0, K=6. The actual full symmetric coefficient row Q(x,y) has low half H A^(K+x) J B^(K+y) Z, actual center c if present, and reverse of the low half. For x,y>=0 this is realizable as reflected digit sums of a positive decimal integer (choose each outer digit pair with the specified sum, positive most significant digit, and center c/2). Let D=normalize(Q), canonical digits of its positional sum, Y=D+reverse(D) pointwise. The first positive integer image is the value represented by D.

The checker works at x=y=0. Each stock has an interior low cut i and high cut j=|Q|+g-i, where g=|D|-|Q| is actual overflow. Let w be the low tile at i and u the high tile at j. For g=0 require u=rev(w); for g=1 require rev(w)*a=a*u with a=Q[|Q|-i]. Induction gives rev(w)^k*a=a*u^k for every k. Therefore the actual symmetric coefficient insertion equals the shifted high insertion. Require carry loops through both inserted words using the actual reference normalization carry, c[i]=c[i+|w|], c[j]=c[j+|u|]. Inserting any nonnegative number of copies leaves all other digits and carry states unchanged; the inserted low/high digit tiles are the actual normalized substrings, and the four cuts for the two stocks are disjoint. In the normalized digit row the shifted cuts are exactly mirrored, even when g=1. Thus the next coefficient row has corresponding inserted tiles given by the pointwise sum of low digits with reversed high digits. Require each emitted tile to equal the actual substring at i. Find its maximal periodic run in the new half, truncate overlap between the two runs at a cut that retains both insertion tiles, and select whole blocks. Periodic conjugacy allows moving an insertion from its original cut to any compatible cut in this run. Retain all other coefficients and the actual center. With delta=(na-K,nb-K), the exact edge satisfies Q_next(x,y)=Q_target(x+delta_a,y+delta_b) for every nonnegative source and target extra count. Actual finite reference Y is also reconstructed exactly as a check, allowing negative reference extra counts if the physical block count remains nonnegative.

Safety of the integer represented by D is parameter-uniform: on F, nonpalindromicity of reference D implies at least one coefficient >=10; on G, it implies that either the first coefficient is not 11 or some coefficient is outside {0,11}. These are the original complete carry criteria. Adding paired copies cannot remove the witness or change the outer coefficient or overflow; hence every permitted reserve has nonpalindromic D. Safety is checked at the source of every edge, so a closed path covers every phase including the initial positive integer.

If a finite nonempty closed path has net delta_a,delta_b both nonnegative, choose extra reserves to cover the maximum finite prefix debts, then iterate the path. This gives a genuine all-time finite seed. For any closed path the width identity is 2*p*delta_a+2*r*delta_b=sum(g_t). Its sum is positive: zero growth would make the integer repeat despite strict increase on positive inputs.

**New transfer criterion:** separate nonnegative gains are unnecessary when a closed path visits an exactly mergeable state. Put d=gcd(p,r). If A J B is d-periodic, then A^(K+x) J B^(K+y) is the same phase-aligned periodic word whenever p*x+r*y is fixed. Consequently changing (x,y) by (r/d,-p/d) preserves the entire actual coefficient row exactly, including its head, center and mirrored half. Rotate the cycle to this merge state. Repeat it M=p/d times, then transfer k=delta_b multiples of (r/d,-p/d). The net extra-count change becomes ((p*delta_a+r*delta_b)/d,0), a strictly positive integer in the first coordinate. Choose initial extra counts sufficiently large to cover all finite prefix debts and the final transfer. Repeat this supercycle by induction. This permits an otherwise depleting two-stock cycle to be genuinely nondepleting, without any change to the reverse-and-add operation. It does not establish such a cycle. More generally, a finite collection of certified edges with alternate cuts can be searched for a self-covering walk using componentwise count domination; the sufficient condition is a return to the same normalized state with componentwise nondecreasing actual reserves.

## Computed results

Adaptive primitive p,r search (budget 4, horizon 200, total cap width at most 240; no completeness claim):

| p,r | trials | accepted splice edges | expanded-row controls | max history |
|---|---:|---:|---:|---:|
|1,5|180000|1808080|307026|51|
|5,5|180000|5161781|876528|59|
|5,6|180000|3945479|669987|53|
|6,5|179986|5716441|970713|60|
|3,3 complementary|180000|3028566|514278|39|
|4,4 complementary|180000|3736806|634545|54|
|5,5 complementary|180000|5217620|886005|51|
|6,6 complementary|180000|4592710|779886|78|

Primitive totals: 1,439,986 trials, 33,207,483 accepted splice edges, 5,638,968 expanded-row checks. No normalized return. Complementary stocks were selected by rotating 18-B; this is a sampling heuristic, not an additional premise in the splice test.

Relaxed primitive restriction, budget 12, transfer-aware return detection:

| p,r | trials | accepted edges | controls | max history | completion |
|---|---:|---:|---:|---:|---:|---|
|1,1|270000|5549393|942345|52|complete scout|
|1,5|270000|6070911|1030905|56|complete scout|
|5,6|90000|7263569|1233432|127|interrupted after third size group|
|5,5 complementary|90000|8191807|1391058|139|interrupted after third size group|

Totals at recorded completed groups: 720,000 trials, 27,075,680 accepted edges, 4,597,740 expanded-row controls. No return (including mergeable returns).

## Complete bounded canonical quotient graph

Unlike the scout, exhaustive.cpp enumerates every coefficient choice, positive first coefficient, every actual even center or absent center, and every ordered partition of the allowed collar width between H,J,Z. It follows the deterministic canonical splice map until failure, exit from the cap bound, or repeated state; no horizon or debt cap. This exhausts all cycles entirely within the specified canonical quotient domain (not all possible cuts or all physical orbits).

| (p,r), cap bound | starts | accepted edges | exits | failed | returns | max history | checks |
|---|---:|---:|---:|---:|---:|---:|---:|
|(1,1),2|4145724|4122847|3967718|178006|0|5|129852|
|(1,2),1|1358082|1307984|1303388|54694|0|4|41196|
|(1,3),1|25803558|25732291|25246122|557436|0|5|810464|

Total 31,307,364 starts, 31,163,122 accepted edges, 981,512 expanded-row controls. No cycle in those bounded canonical graphs. All edges retain the actual center and carry-loop/shift identities; the checks are numerical controls, not kernel certificates. Independent Python arbitrary-precision decimal arithmetic on 180 recorded best starts checked 82,260 expanded cases and 20,565 ordinary orbit transitions, with no mismatches.

## Replay

Use body.py and fastbody.py from ../nonrobust-centered-stock-20261231 (original generator, networkx/numpy/scipy). For p=1,3,4 run python body.py p > livep.txt; for p=5,6 run python fastbody.py p > livep.txt. Compile g++ -O3 -std=c++17 transfer.cpp -o transfer and g++ -O3 -std=c++17 exhaustive.cpp -o exhaustive. Primitive scout arguments: p r 20000 4 1 (append 1 for complementary coupling); standard input liver.txt. Relaxed scout arguments: p r 30000 12 0 (append 1 for complementary coupling). The combined source differs from the earlier primitive source only in optional coupling, merge-cycle test, an explanatory comment and explicit final main return. Exhaustive commands: ./exhaustive 1 1 2 ; ./exhaustive 1 2 1 ; ./exhaustive 1 3 1. Exact locally run versions, original generators, Python integer replay and full logs are also preserved in the user-delivered ZIP.

Next: synthesize a nondeterministic renewal graph with certified stock birth/coalescence edges, targeting genuine transfer rather than long finite survival. In particular use existing P53 arbitrary-list neutral split families as macro birth edges only after matching exact source/target carries and actual center, then search for self-covering walks. No cycle discovered here, and this does not imply the existence conjecture false.

Serotine registration denied at owner agent capacity. Lean executable not present in local runtime; no new Lean proof or verified existence claim. Repository README at entry and public literature still report the open problem.
