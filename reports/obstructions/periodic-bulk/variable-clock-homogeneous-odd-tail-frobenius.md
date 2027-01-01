# Variable-clock homogeneous odd-tail obstruction

Status: mathematical impossibility theorem for the explicitly homogeneous polynomial lane. This extends [odd-tail GF rigidity and head obstruction](odd-tail-gf-rigidity-and-head-obstruction.md), and is not an all-time decimal Lychrel existence proof. No Lean kernel check claimed.

## 1. Exact local arithmetic

Use the original decimal column carries and the folded q=9+2x notation in the companion note. When a retained ordinary folded region is odd at both the source and target clocks, its F and G updates are respectively

F: x'_i=f(x_i), f(0)=0, f(x)=2x-5 sign(x) for x!=0;
G: x'_i=t(x_{i-1})+t(x_i), t(0)=0, t(x)=x-5 sign(x) for x!=0.

Both f and t are odd functions, and all x_i are integers in [-4,4]. Modulo 5, F multiplies by 2 and G multiplies the coefficient polynomial by 1+z. F produces the unique representative of each residue in {0,-3,-1,1,3}; in particular it sends any anti-periodic residue interval to an anti-periodic actual integer interval. If x_{i+5}=-x_i, the exact F update preserves that equality, and the exact G update preserves it wherever both positions and their left neighbors belong to the interval. F does not shrink this interval; G can shrink it by one position at its left end.

For an ordinary odd-preserving G step, successive nonzero source x's must have opposite signs. For an ordinary odd-preserving F step, if three successive nonzero source x's have signs s_j,s_{j+1},s_{j+2}, then s_{j+2}=-s_j. These follow from complementary incoming carries, since each nonzero determines the outgoing carry and zeros (q=9) propagate a carry unchanged. Thus in both cases the signs at a distance of four successive nonzero terms agree.

**Local forbidden row.** A sufficiently long ordinary region with x_{i+5}=-x_i and exactly four nonzeros per five positions cannot admit either odd-preserving next clock on that region. Indeed choose nonzero x_i with x_{i+5} in the ordinary region. They are separated by exactly four advances in the ordered nonzero sequence. The G or F sign requirement makes their signs agree, whereas anti-periodicity makes their signs opposite. This is a purely local carry obstruction, independent of a true-center model.

## 2. Genuine decimal clock constraint

There can be at most three consecutive growth clocks in original decimal reverse-and-add. Let p=q_0 be the ordinary head-pair sum, at width >=2. Growth needs p>=9. If p>=10, the growth gives head p-9. If p=9, the growth (possible only with an incoming high carry) gives head 10. Therefore the longest possible run of head sums along growth is 18 -> 9 -> 10 -> 1; a head <=8 cannot grow. These statements are necessary consequences of the actual low output digit and newly created top digit 1. No hypothetical center can relax them.

For an infinite positive decimal orbit the growth count is unbounded: each step increases the positive integer by at least 1, and a bounded decimal width would bound the entire strictly increasing integer orbit.

## 3. Variable-clock finite-support polynomial theorem

**Theorem.** Let P0 in F5[z] be nonzero. Consider an infinite word of F and G clocks with infinitely many G and no four consecutive G. Suppose the finite-support odd-tail coefficient polynomials evolve homogeneously by P -> 2P under F and P -> (1+z)P under G, with the exact signed representatives and physical interior carry conditions of section 1 at every step. There is no such trajectory. Here homogeneous means that no head/center forcing, truncation, or exceptional digit injection changes the polynomial recurrence. The ordinary region must include the interior intervals of coefficients used below; the theorem does not assume an artificial center is valid.

Proof. Factor P0=(1+z)^r Q, where Q(-1)!=0 and d=deg Q. Write g and f for the respective counts of G and F since the initial row. At every time

P=2^f (1+z)^{g+r} Q.

Choose N=5^k arbitrarily large, in particular N>r+d+100. Consider the four successive growth counts

g=N-5-r, N-4-r, N-3-r, N-2-r.

At these counts write s=N-g-r, so s=5,4,3,2. Over F5,

(1+z)^{N-s}=(1+z)^{5-s} sum_{j=0}^{N/5-1} (-1)^j z^{5j}.

After multiplication by Q, and by the nonzero scalar 2^f, every such residue row satisfies a_{i+5}=-a_i throughout a long interior interval, e.g. d+5<=i and i+5<=N-6. To see this directly, write H=(1+z)^{5-s}Q; each coefficient in the interval receives all terms of H whose exponents are congruent to i mod 5, and shifting i by 5 reverses the sign of each corresponding summand. These bounds are deliberately conservative and independent of the actual clock calendar.

There is at least one F clock at one of these four growth counts, before or at the last count. Otherwise the G clock arriving at the first count and the next three G clocks occur consecutively, forbidden by section 2. Immediately after such F, the actual coefficients in the interval have the unique odd lift and hence satisfy x_{i+5}=-x_i. Thereafter this actual signed anti-periodicity propagates by the exact F and G formulas, losing at most three positions at the left edge before the last growth count.

At the last growth count, g+r=N-2. In degrees below N-1, the coefficients of (1+z)^{N-2} equal those of (1+z)^(-2), namely (-1)^i(i+1) modulo 5. Write Q=sum_j Q_j z^j. For d<=i<=N-2, the residue coefficient of P is

a_i=2^f (-1)^i ((i+1)Q(-1)+Q'(-1)).

The expression in parentheses is a nonconstant affine function of i modulo 5 because Q(-1)!=0. Exactly one residue class mod 5 vanishes. Since the signed coefficients are in [-4,4], zero residue is equivalent to the actual coefficient being zero. The long remaining interval therefore has exactly four nonzeros in each block of five and actual anti-periodicity. The local forbidden-row lemma excludes either next clock. Contradiction. QED.

This proof works for any scalar sequence generated by F, arbitrary nonuniform calendars satisfying the three-G bound, all finite-support nonzero initial polynomials, and all exact lifts consistent with physical oddness. No enumeration of seeds or finite simulation is used.

## 4. Consequences and remaining gap

The result eliminates the unforced binomial-polynomial lane even if strict GF is abandoned. A surviving actual construction must use exceptional collar injection/truncation, leave the all-odd dynamics at some clocks, or avoid representing its bulk by a single homogeneous polynomial. The local forbidden-row lemma can be used independently as a pruning condition for a cap-forced polynomial recurrence.

It does NOT rule out cap-forced P' = 2P+E_F or P'=(1+z)P+E_G, where exceptional head and actual moving center can destroy the Frobenius structure. It does not assert any positive decimal Lychrel seed or prove the original Lean existence theorem. A useful next mathematical target is an exact cap-forced inhomogeneous polynomial solution which avoids this forbidden-row condition at every width, rather than a longer homogeneous finite-support search.
