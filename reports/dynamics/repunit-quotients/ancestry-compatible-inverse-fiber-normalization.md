# Ancestry-compatible normalization of residue-zero inverse fibers

Status: paper derivation, not Lean checked. No decimal Lychrel seed or all-time certificate is claimed. Original map F(x)=x+reverse10(x), with actual decimal width.

## 1. Exact notation and fiber

Let x=9m>0 have true width L>=2. Pad m to L digits d_0,...,d_{L-1} (least significant first). Put d_{-1}=b_{-1}=0, e=d_{L-1}. In multiplication by 9 via subtraction 10m-m, set b_i=1 iff d_{i-1}<d_i+b_{i-1}. The actual digits z_i of x are
    t_i = -b_{i-1}+10 b_i,
    z_i = d_{i-1}-d_i+t_i.
Since 0<x<10^L, b_{L-1}=e, so e is 0 or 1, and true width requires z_{L-1}>=1.

Write delta_i=d_i-d_{L-2-i} for -1<=i<=L-1, including delta_{-1}=-e and delta_{L-1}=e. The residue-zero quotient identity of ResidueZeroBorrow (blob 89749f8e833e7433d126bd0d85cdcec9b0431122) is
    F(x)/9 = m - R + 11 B + e,
where R reverses the L-1 padded low quotient digits and B reverses the L-1 internal borrow bits. Thus fixing F(x), L, e and the borrow word fixes m-R, hence fixes delta. For independent uniqueness: if two delta vectors gave the same value, the difference vector a is antisymmetric, |a_i|<=18, and its decimal polynomial vanishes at 10. Remove matching outer zeros. If a nonzero outer coefficient remains, the least significant coefficient must be a nonzero multiple of 10, so the opposite leading coefficient has magnitude >=10. Its contribution exceeds the sum of all lower contributions (<=18(10^D-1)/9<2*10^D), contradiction.

For fixed delta and borrow bits, the digit bounds and borrow inequalities are integer difference constraints:
    b_i=0: d_i-d_{i-1} <= -b_{i-1};
    b_i=1: d_{i-1}-d_i <= b_{i-1}-1.
True width adds d_{L-2}+9e-b_{L-2}>=1. Equalities d_i-d_{L-2-i}=delta_i and fixed e are also difference constraints. Therefore the finite nonempty feasible digit family is closed under componentwise min and max, and has a unique least and greatest vector. This is exact for the fiber, but its extrema need not preserve ancestry. Removing a palindromic x removes at most one point, namely x=F(x)/2.

## 2. Exact two-sided endpoint obstruction

Fix L=4, e=0, (b_0,b_1,b_2,b_3)=(1,1,0,0), delta_0=2. All feasible assignments are
    d_0=u, d_1=v, d_2=u-2, d_3=0,
    3<=u<=v<=9.
The borrow rules, digit bounds and true head give exactly these inequalities. The original x digits are
    (10-u, u-v+9, v-u+1, u-2).
Their mirrored sums are 8 and 10; hence every assignment gives
    x=909u+90v-1800, F(x)=1001*8+110*10=9108.
None is palindromic (the only possible palindromic x=4554 is impossible: the outer digits agree only for u=6 and the middle digits agree only for v=u+4=10). Both extrema are safe: min x=1197, max x=7191.

Neither has a positive antecedent. A 4-digit antecedent always has F(p) divisible by 11, but 1197 and 7191 are not. A 3-digit antecedent has F(p)=101s+20b, with 1<=s<=18, 0<=b<=9. For 1197, s=17 modulo 20, so s=17 and 101s>1197. For 7191, any 3-digit F(p)<=1998. Shorter antecedents are too small. Larger ones are impossible since F(p)>p.

Yet the interior point u=3,v=9 gives x=1737, with exact safe ancestry 819 -> 1737 -> 9108 (also 918 -> 1737). Both endpoints fail while an interior point works. The entire fiber has 28 assignments. This refutes both least and greatest representatives as universal ancestry-preserving selectors.

## 3. Two-valued outer digit restriction (uniform in width)

Suppose a positive actual antecedent p of x has width K. Since p<F(p)<2*10^K and x has width L, K is L or L-1. Let c_0,...,c_K be the actual addition carry bits, c_0=0. For i<K, define
    s_i=z_i+10c_{i+1}-c_i.
These are the mirrored digit sums of p, so s_i=s_{K-1-i}, 0<=s_i<=18. Let j=K-1-i and
    E_i=10(c_{j+1}-c_{i+1})+c_i-c_j.
Then z_i-z_j=E_i.

Case K=L: c_L=0. At i=0, z_0-z_{L-1}=-10c_1-c_{L-1}. Since true digits differ by at most 9, c_1=0; put eta=c_{L-1} in {0,1}. Hence
    z_{L-1}-z_0=eta,
    2d_0=delta_0-9e+b_{L-2}+10b_0+eta.
Writing C=delta_0-9e+b_{L-2}+10b_0, parity determines eta uniquely and
    d_0=ceil(C/2).
No choice of internal carries can change this outer quotient digit within a same-width branch.

Case K=L-1: c_K=1 and the true leading digit z_{L-1}=1. Thus
    d_0=1+delta_0-9e+b_{L-2}.
These are the only two possible values (they can coincide or be infeasible). This eliminates unbounded-width ambiguity at the first symmetric coordinate, but not at all internal coordinates without further constraints.

## 4. Full carry-conditioned uniqueness (no inverse-fiber enumeration)

For K=L, use d_{L-2-i}=d_i-delta_i and d_{L-1-i}=d_{i-1}-delta_{i-1}:
    z_i-z_j = 2(d_{i-1}-d_i)+delta_i-delta_{i-1}+t_i-t_j.
Thus, for the prescribed physical predecessor carry word,
    d_i = d_{i-1}+(delta_i-delta_{i-1}+t_i-t_j-E_i)/2.
Starting at d_{-1}=0 determines every d_i. Reject any noninteger, out-of-range digit, failure of specified borrow recurrence, reflection, or true width.

For K=L-1:
    z_i-z_j = d_{i-1}-d_{i+1}+delta_{i+1}-delta_i+t_i-t_j,
so
    d_{i+1}=d_{i-1}+delta_{i+1}-delta_i+t_i-t_j-E_i.
The true growth head fixes d_0 by section 3; d_{-1}=0 fixes the other parity chain. Both chains are determined, including the actual top e.

Consequently for fixed (target,L,e,B) and prescribed physical antecedent width and carry word there is at most one middle x with that antecedent carry word. The bound is on x, not on the original antecedent p: different p may split the same s_i differently.

Exact sufficiency check: after reconstructing x, test all original digit, borrow, reflection, head and target constraints. Require c_0=0, c_K=0 (K=L) or 1 (K=L-1), s_i in [0,18], symmetry, outer s_0>=1, and even center sum when K is odd. These conditions give genuine width-K antecedents by splitting each pair sum into two digits (choosing the leading digit positive), and splitting the central sum by two. The equation s_i+c_i=z_i+10c_{i+1} then certifies the actual carries, not just formal integer equality. For a nonpalindromic antecedent require K>=2 and at least one noncentral mirrored sum in [1,17]; an asymmetric split is possible exactly then. Exclude the palindrome x by x!=F(x)/2. The antecedent is automatically residue zero, since F(p) congruent 2p modulo 9 and x divisible by 9.

For the obstruction fiber in section 2, the same-width formula gives u=6. Then m=406+10v, 6<=v<=9, never divisible by 11, so no 4-digit antecedent. Growth gives u=3. Then x=927+90v, 3<=v<=9. The 3-digit formula 101s+20b forces s=7 for even v (too small even at b=9) or s=17 for odd v (too large unless v=9). Thus the only ancestry-compatible x in this fiber is exactly 1737, with p=819 or 918. Both p are roots: 819 modulo 20 forces s=19, impossible, and 918 modulo 20 forces s=18, too large; shorter antecedents cannot reach either.

## 5. Finite-root cover: exact remaining obligation

A useful sufficient and necessary existence formulation is an unbounded set S of safe positive integers with a constant R such that every x in S above R has a safe genuine antecedent p in S. Since F(p)>p, integer rank strictly decreases until the finite root set S intersect [1,R]. Unbounded target widths force unbounded ancestry lengths (one decimal digit growth per clock at most), so some root has arbitrarily long safe forward segments. Determinism then gives all-time nonpalindromicity. Necessity follows by taking S to be a genuine Lychrel orbit, which is strictly increasing and unbounded.

Sections 3-4 supply a sharper local selection condition for such a cover and the example proves endpoint normalization cannot establish it. They do not establish closure of an unbounded family under these restricted antecedents. In particular, the number of possible internal carry words grows with width, and a one-step compatible representative may still have finite ancestry. The missing result is an explicit unbounded family with the recursive selection property above, or a separate proof of an actual positive all-time safe seed. No arbitrary long finite simulation, conditional implication or canonical representative is claimed as existence.
