# All-period GFFF stationary-prefix lift (2027-01-01 UTC)

**OPEN. Exact paper reduction and computed census, not a Lean proof. No decimal Lychrel witness.** Main checked at 25a5338efc8ee222490b740df90503c13c840922; root README explicitly says no accepted all-time decimal certificate. Read free-calendar-periodic-quotient-20261231 and r16-mixed-exterior-block-20270101. The latter's independent-block overapproximation loses inter-block correlations. This replaces temporal-block enumeration with an exact finite graph for every stationary exterior width, simultaneously covering all temporal multiples of four (including every multiple of sixteen).

## Exact reduction

Use the original symmetric coefficient row (units first). Let a stationary exterior have width w, pair sums q[0..w-1] in 0..18, q[0]>0. State is (t mod 4,q), with g=1 exactly at phase 0. Enumerate only the two possible genuine inward-to-outward binary carries h at the cut. Starting v=h, normalize the high exterior backwards, for i=w-1 down to 0: (v,B[i])=divmod(q[i]+v,10). Require final v=g. Starting l=0, normalize low exterior forwards: (l,A[i])=divmod(q[i]+l,10). The next q[i] is A[i]+B[i] for F, and A[i]+(1 if i=0 else B[i-1]) for G. Require next q[0]>0. These are precisely the two end carries and the original leading overflow digit; no independent phase-port choices remain. Every finite valid actual stationary exterior transition is one of these at most two edges.

The homogeneous Opp9 stock interface holds exactly when h=1-l, and at G also B[w-1]=9*l. Indeed a low coefficient 9 with incoming l emits 9*(1-l), keeps l; on the high side with incoming h it emits 9*(1-h)=9*l and keeps h. Their sum is 9 on F and at G the pending emission is 9*l, so every stock cell returns 9, regardless of stock length. Thus the stock-compatible outgoing edge, if any, is unique. This is a stationary exterior result, not an interior or center theorem.

For width w, construct the graph and retain only vertices lying in directed cyclic SCCs (size greater than one, since the phase advances). Every periodic exterior of width w+1 projects to a periodic walk at width w: its high carry at the earlier cut is the actual high carry after normalizing the extra coefficient, and its low outputs and shifted high emissions at the earlier columns are unaffected by truncation. Hence its projected vertices survive. Generate the next width by adjoining any q in 0..18 to each surviving prefix. Induction proves this loses no periodic exterior of any period. Conversely every directed cycle in the stock-compatible functional subgraph gives a coherent stationary exterior and Opp9 interface, for any finite stock length at least one. The proof does not require uniform temporal blocks; it keeps exact temporal correlations through the full q vector.

A stock cycle of arbitrary period can be repeated to a common multiple with the R16 body, but requires the distinct moving collar matching its entire phase port profile. The existing P53 cycle gives a real 48-clock common-period target; a compatible collar is still missing. If the collar and verified true-center R16 body match and stock gain is positive, the previous exact return criterion establishes a finite positive seed by induction. No such full physical return found. Nonstationary heads, other clocks and stocks are not excluded.

## Executed census

Compiled prefix_scc.cpp with g++ -O3 -std=c++17. Ran ./prefix_scc 25 10000000. Complete widths 1 through 12; interrupted by execution limit during width 13 (no conclusion for width 13).

| width | candidate vertices | edges | cyclic vertices | stock-compatible cycles |
|---:|---:|---:|---:|---:|
|1|72|70|4|0|
|2|76|95|11|0|
|3|209|323|62|0|
|4|1178|1995|161|0|
|5|3059|5301|332|0|
|6|6308|10754|795|0|
|7|15105|25042|2011|0|
|8|38209|64904|7879|0|
|9|149701|256880|23243|0|
|10|441617|758803|69086|0|
|11|1312634|2267384|207226|0|
|12|3937294|6824705|436143|0|

Total 5,905,462 candidate vertices, 10,216,256 edges across completed widths. Independent tuple-based Python graph census reproduced widths 1–6. Independent ordinary integer controls: 100,000 random positive actual decimal numerals with odd center 0 or 9, exactly realizing the specified high carry; exact output prefix and genuine growth flag always matched. Also recovered the known width-53 T12 stock exterior and exact low profile [1,0,0,1,0,1,0,1,1,0,1,0] by independent arithmetic; all twelve edges checked. This is an exterior positive control, not an actual full return.

Reproduction:
    g++ -O3 -std=c++17 prefix_scc.cpp -o prefix_scc
    ./prefix_scc 12 4000000
    python3 check.py

Local executed SHA256: prefix_scc.cpp 3858ed4daef53719f6485c2c2dfddda96de94a7a1e0d6f36284f2e1919c9d17b; check.py 0e8c4ca60ef009ec6ebca629dac98727bbe80e60dfca974851ed480fd6650cd6. No Lean toolchain available locally; no Lean source or acceptance claimed. Serotine status authenticated but did not disclose available slots; no registration or displacement attempted. Next target: symbolic quotient of cyclic prefix SCCs to reach wider candidate exteriors, or mixed T48 collar from verified P53 profile to R16 body. Do not extrapolate bounded width to arbitrary width.
