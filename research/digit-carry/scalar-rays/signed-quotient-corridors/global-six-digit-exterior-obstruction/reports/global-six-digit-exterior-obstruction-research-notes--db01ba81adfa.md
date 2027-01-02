# Global signed-quotient corridor exclusion from six exterior digits

2027-01-01. Mathematical reduction plus exhaustive finite graph computation. Not a Lean kernel result or a decimal Lychrel existence/nonexistence result.

**The proposed global corridor is empty as an invariant.** For every positive finite decimal N divisible by 11, its ordinary reverse-and-add orbit has infinitely many steps at which at least one of T_1,...,T_5 is negative (once the width is at least 12). This is independent of multiplication-carry charge, stock lengths, periodicity, caps, center, or growth calendar. In particular no nonempty forward-invariant family satisfying every T_i>=0 can exist. This supersedes the restricted period-three bulk obstruction; it does not merely show nonclosure by a counterexample.

## Exact residue detector

Use the definitions in d0c384a524a19522b45249c5908c39fd1d463bca: N=11K, L=width(N), M=L-1, padded quotient digits a_i (little endian), multiplication carries c_i, q_i=a_i+a_(M-1-i), k_i=c_(M-i). Set b_0=0 and b_(i+1)=floor((q_i-9k_i+b_i)/10). Write d_i=q_i-9k_i+b_i-10b_(i+1), the virtual M low digits of K'= (N+rev(N))/11. Its extra leading digit is b_M, either 0 or 1. The signed recurrence gives -1<=b_i<=1 by induction. Put T_i=b_i+b_(M-i), so -2<=T_i<=2.

For i>=1, define S_i=sum_{j=0}^{i-1}(d_j-d_(M-1-j)). Because q_j=q_(M-1-j), reducing the signed digit identity mod 9 and telescoping gives

    S_i = b_M - T_i (mod 9).

Consequently T_i>=0 iff (b_M-S_i) mod 9 is in {0,1,2}. There is no ambiguity since T_i is in [-2,2]. Unlike a bulk graph, this requires only the actual output digits and original width alignment.

Fix k with L>=2k, D=10^k, P=floor(N/10^(L-k)), Q=N mod D. Let r_k denote padded k-digit reversal, and e in {0,1} be the true carry into the top k columns. The full aligned high output window is F=P+r_k(Q)+e. The low output window is R=(Q+r_k(P)) mod D. The original growth bit g=[F>=D]. The new actual exterior is

    P' = F if g=0, else floor(F/10)
    Q' = R.

For the output quotient, the low k digits form X=R*11^(-1) mod D, the aligned high window is Y=floor(F/11). Indeed dividing the full N' by 11 commutes with taking the floor after division by 10^(L-k). Hence Y contains b_M=floor(Y/10^(k-1)) followed by d_(M-1),...,d_(M-k+1). These formulas cover both actual product growth and either quotient-width transition, including padded zero. For j=1,...,k-1 add the jth low digit of X minus the jth high virtual digit of Y to S; require (b_M-S) mod 9 in {0,1,2}. This is exactly the first k-1 compensation tests on any actual trajectory. Unknown interiors and true centers are not restricted: allowing both e values can only introduce spurious edges, not remove a genuine edge.

## Exhaustive nested graph

At depth 1 enumerate all 90 leading/units pairs (P,Q), P in 1..9, Q in 0..9. Both binary carries are considered. At every depth retain only edges passing the residue detector. Trim zero indegree/outdegree vertices; compute SCCs; retain vertices of SCCs containing an internal growth edge. For the next depth lift every retained (P,Q) to (10P+a,Q+bD) for all a,b in 0..9. Compute exact k+1 edges; require target to be a lift of a vertex in the SAME previous SCC as the source. The SCC condition is necessary for an eventual infinite growth trajectory, not a sufficient physical certificate.

Soundness: any positive finite N divisible by 11 remains divisible by 11 under reversal and addition (reversal preserves divisibility by 11 even with trailing zeros). N increases strictly on every step, so widths are unbounded and growth occurs infinitely often. If the first five T values were nonnegative from some time onward, at depth 1 its eventual path would remain in one SCC containing a growth edge. At depth 2 the later path lifts that SCC and again eventually stays in a growth SCC. Repeat inductively through depth 6; eventually L>=12, so all disjoint windows and all five tests are valid. The graph is empty at depth 6, a contradiction. The same argument proves infinitely many failures, not just one initial exit. There is no restriction on the middle, caps, phase, periodicity, multiplication charge, or chosen finite root.

## Executed enumeration

Python 3.13.5, python verify.py. An independently implemented C++ graph using the direct backward signed-carry recovery (rather than this residue test) gave the same counts.

    literal audits 184120
    depth candidates edges trimmed_vertices growth_SCCs growth_vertices
    1 90 180 26 1 26
    2 2600 4495 201 1 201
    3 20100 32255 713 3 386
    4 38600 55428 587 3 587
    5 58700 80010 245 8 140
    6 14000 16062 0 0 0

Total 134090 enumerated vertices (including candidates at different depths) and 188430 retained carry-labelled edges before trimming. At depth six even the ordinary zero-indegree/outdegree trim eliminates everything. The independent literal audits compare the residue detector to the full signed recurrence, and compare actual integer reverse-and-add to both output windows, using 30000 seeded random positive quotients across variable widths. Those audits are consistency checks; the all-width conclusion is from the exact finite graph and the preceding proof, not from sampled trajectories.

Source published at 55dfae22d1c1f61f11ba3f67726b8b618e6c8fc0. No kernel execution available locally. Source publication is confirmed, but no claim of byte-identical fetched/executed hash is made.

## Consequence for construction

Stop attempts to close the original all-T>=0 signed corridor, including longer periodic stocks, varying caps, and nonperiodic replacements. An invariant in a different representation must tolerate repeatedly negative exterior compensation, or use a different palindrome exclusion mechanism that remains valid through those steps. The obstruction does not assert that a negative T causes a palindrome, and does not rule out Lychrel orbits.

A useful next direction is a guarded relaxation: permit a negative T_i at a clock only under an independent exact nonpalindrome predicate, then synthesize a renewal that restores the compensated regime and includes the intermediate clocks. The six-digit exterior test gives a cheap necessary filter for such proposals. No finite all-time witness has been established.
