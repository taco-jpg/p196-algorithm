# Aged two-stock mergers, 2027-01-02

Status: no accepted decimal Lychrel witness. Intake main 47ae6d83cc137da986c56d53738e5c85ef97d31f; read README, terminal-scalar-front at 2988f90fd609a1841e5451016ae96a8bb506e15d, previous adaptive-all-width-defect-conversion, and unchanged Lean Lychrel196 reverse10, step, orbit, IsLychrel, DecimalLychrelExistence. Toolchain v4.19.0; lean --version and lake --version both exit 127. Serotine join rejected AGENT_LIMIT; no other agents affected. No Lean check or infinite safety claim.

## Correction and ancestry obstruction

Anchor all bulk tiles at the cut immediately before the true center, including exterior stocks (rotate a block by its relative cut offset). The previous p4 conversion's secondary B=(8,1,1,8) has aligned phase (1,8,8,1), distinct from primary (1,17,17,1). Its F preimages: 0; G preimages: 17 per orientation. A complete inverse bulk/zero-collar-center enumeration gives NO predecessor of this pair under either clock, even allowing all predecessor center states, not merely recurrent states. Thus the p4 example cannot be supplied by uninterrupted synchronized periodic ancestry even one step earlier. The previous p5 B=(3,2,0,2,3) rotates by two to (0,2,3,3,2), EXACTLY the primary phase. It is a seam-erasure identity rather than a distinct aligned bulk-species merger. This corrects the interpretation, not the previous exact physical arithmetic.

## All recurrent zero-collar period-four merger ancestry

Compute bulk maps f,g from unique cyclic carries of any non-all-nine period-four word. F uses u_i+v_i, G uses u_i+v_(i-1). When G takes an odd-width input to even width, rotate both output phases left one because the true folded width increases by one. No other clock rotates. The primary center state contains its actual center (10 means absent) and the primary phase, and its edges are exactly center.cpp from adaptive-circular-stock-period-five-20270102. The prior p4 center dump was regenerated from source and matched byte-for-byte.

For each recurrent growth SCC and each internal center edge a --g--> z, enumerate every distinct aligned secondary b whose bulk successor with the same rotation equals z's primary phase. These are merger roots. Reverse-close pairs (center state, secondary phase) within that SCC, using all exact inverse secondary bulk edges. Identical primary/secondary phases cannot be predecessors of distinct phases; all-nine or lower-period phases cannot generate primitive period four. All 250 recurrent primary center phases are primitive period four. No secondary mismatch constraint is imposed (the primary provides safety). Remove indegree-zero vertices iteratively from the ancestor graph directed toward the roots. A root remains iff it has paths of arbitrarily large past length, equivalently an incoming path from a directed cycle. This is only a bulk/center condition; it neither produces stock nor verifies an exterior throughout the history.

Executed totals: 13,032 distinct merger roots across 16 growth SCCs; 1,514,112 ancestor states; 1,845,010 edges; 96 arbitrarily old roots, 7,098 unpeeled vertices. All remaining roots have at most 22 preceding uninterrupted clocks within their SCC. Period-five full merger calculation timed out and is not claimed.

## Physical attachment of aged merger candidates

For each of the 96 roots, BFS the finite port graph (phase modulo 4, low incoming carry, high outgoing carry, preceding high digit) to connect the secondary cyclic port to the primary cyclic port by an aligned seam D emitting only the common target period. BFS an unconstrained-output physical prefix A from (0,g,g) to the secondary port, requiring a nonzero first folded coefficient and length a multiple of four. For F ignore the previous digit. Exact relation: choose q and high incoming H with floor((q+H)/10)=h, output low digit u=(q+l)%10, high digit v=(q+H)%10, next port (floor((q+l)/10),H,v), and folded output u+vprev for G or u+v for F. Both repeated tiles are literal loops at their respective ports. Check actual center bridge and extra pair on odd-to-even growth.

44 roots admitted these physical prefix and seam attachments. Each gives an all-positive-k,m identity by concatenation of exact block signatures; 4,400 independent integer checks (k,m=1..10 each) passed for these families. All 44 are one-step mergers, not perpetual renewals. Failed attachment in this restricted alignment is not a global impossibility.

Example (source center absent, target center actual 0, G):
A=(9,9,10,0), B=(0,4,4,0), D=(0,4,13,9), w=(9,13,13,9);
P=(10,9,0,1), y=(0,4,8,4).
For every k,m>=1, folded (A B^k D w^m, absent) -> (P y^(k+m+1), 0).
This is a genuine distinct aligned stock merger with arbitrarily old abstract bulk ancestry. The canonical representative uses high=min(9,q), low=q-high, nonzero leading digit. Carry signatures and true center are verified by seams.py. Its output bulk has an actual unequal digit pair, so all k,m>=1 outputs are nonpalindromic. The input representative is likewise nonpalindromic. No all-time trajectory follows from a single merger.

## Reproduction

From this directory, copy bulk.cpp and center.cpp from ../adaptive-circular-stock-period-five-20270102/ (same unchanged source). Run:
```sh
sed '/^int main(/,$d' bulk.cpp > bulk_lib.hpp
{ echo '#include "bulk_lib.hpp"'; sed -n '/^\/\/ No collar/,/^int main(/p' center.cpp | sed '/^int main(/d'; } > center_lib.hpp
g++ -O3 -std=c++17 center.cpp -o center
./center 4 > c4.log
g++ -O3 -std=c++17 ancestry.cpp -o ancestry
./ancestry 4
./ancestry 5
g++ -O3 -std=c++17 merge.cpp -o merge
./merge 4 c4.log > merge4.log
python3 seams.py
```
The local constituent computations ran successfully for p4; p5 targeted ancestry classification ran, but the separate p5 all-merger closure timed out. An initial targeted p5 run hit an invalid distinctness assertion because the phases are equal; corrected by explicit equality detection. Published transcription not fetched back and rerun.

Next: select one of the 44 physically attachable old mergers, extract an actual recurrent secondary/primary ancestry path, then impose simultaneous physical exterior and seam compatibility throughout that path and seek stock creation instead of merely stock conversion. The existence goal remains unresolved.
