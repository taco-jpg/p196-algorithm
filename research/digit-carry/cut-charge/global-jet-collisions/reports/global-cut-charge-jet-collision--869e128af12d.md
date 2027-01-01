# Global multi-cut charge: endpoint collapse and arbitrary-order physical collisions

Researcher 1033, 2027-01-01. **PAPER PROOF / SOURCE-ONLY LEAN DRAFT; no existence claim or kernel acceptance.** This is an arbitrary-width obstruction to the additive global charge approach, not a fixed cap/finite timer scan. It does not exclude cut configurations with additional global structural invariants.

## Exact physical law

Use true canonical width L, full reflected pair sums q_i=d_i+d_(L-1-i), 0<=i<L, and carry b_0=0, b_(i+1)=floor((q_i+b_i)/10), y_i=q_i+b_i-10b_(i+1). Growth flag g=b_L; only when g=1 append y_L=1. Folded half excludes the odd center. Let u_i=q_i-9; v_i=b_i+b_(L-i)-1. At F (g=0) the exact integer identity is

u'_i = 2u_i + v_i+v_(i+1) + 11(1-b_(i+1)-b_(L-i)).

For D_[a,b)=sum_{i=a}^{b-1}(-1)^i u_i, this gives

D'_[a,b) = 2D_[a,b) + (-1)^a v_a - (-1)^b v_b + 11 sum_{i=a}^{b-1}(-1)^i(1-b_(i+1)-b_(L-i)).

At any actual Opp cut v_i=0. Every internal endpoint cancels under arbitrary partition/merge, not merely for stationary cuts.

At G (g=1) put e_i=q_i+b_(i+1)+b_(L-i)-10. Then q'_0=y_0+1 and q'_j=y_j+y_(L-j) for j>=1, giving exactly

u'_0 = e_0+1-11b_1,
u'_j = e_(j-1)+e_j+11(1-b_(j+1)-b_(L-j+1)).

Thus any interior interval [a,b), a>=1, has mod11 charge (-1)^a e_(a-1)-(-1)^b e_(b-1). For the entire new half of length m'=floor((L+1)/2), D' = 1+(-1)^(m'-1)e_(m'-1) mod11. The index is literal: for L=2m, m'=m; for L=2m+1, m'=m+1 and q_m=2d_m is the true old center. No virtual center is substituted. Any refinement that sums these same interval charges in global orientation and cancels all internal endpoints has lost the entire interior mod11 signal at G. This statement does not require local anti-symmetry; a restriction to special anti-axis words still needs an independently closed physical invariant.

## Arbitrary-order lift obstruction, actual two-step histories

For each integer k>=0 define m=2^(k+1)+4 (even), L=2m, and integer polynomial

P(X)=X^2 product_{r=0}^{k-1}(1-X^(2^(r+1))).

Write p_i=[X^i]P, 0<=i<m. Unique binary subset sums show p_i in {-1,0,1}; p_0=p_(m-1)=0, support in [2,m-2], and P is nonzero (p_2=1). P has factor (X+1)^k.

Construct two actual positive L-digit roots Z,Z* using folded pair sums a_i=(5,15,15,5)_{i mod 4} and a_i+p_i, respectively. For each folded pair with sum a use low digit floor(a/2), high digit ceil(a/2). All digits are legal: sums are in 4..6 or 14..16. The outer pair is (2,3) for both, so roots are canonical, nonpalindromic and have no trailing zero. All full pair sums are symmetric about the true center.

First actual step F: low-category a_i<=6 emits carry 0 independently of inlet; high-category a_i>=14 emits 1. Hence the full physical carry arrays for both roots coincide, b_L=0, and both steps keep width L. At each folded pair the incoming carry sum is 1: for i=0 the exterior inlet is 0 and the next category is high; for interior i the categories at i-1 and i+1 are opposite; for i=m-1 the category at m-2 is opposite that at m-1 (m even, reflected center). Both outgoing carries are the category of a_i. Consequently X=T(Z), X*=T(Z*) have folded sums q_i=11 and q_i*=11+2p_i. These are genuinely reached states, and both multiples of 11 since their predecessors have even width. Both are nonpalindromic since outer pair sum is 11.

Second actual step G: q_0=q*_0=11 forces b_1=1, and all subsequent full q_i,q*_i>=9 transmit or force carry 1. Hence both full physical carry arrays are (0,1,...,1), width increases by one, and both genuine leading and trailing output digits equal 1. For the base, Y=T(X)=1 followed by L-1 digits 2 followed by 1, a palindrome. For Y*=T(X*), for 1<=j<L its reflected digit difference is q*_j-q*_(j-1), since both inlets are 1. It cannot vanish at every j: q*_0=11 but q*_2=13. Hence Y* is not a palindrome. No choice of center, carry or clock has been made independently.

Let U(X) denote the folded centered charge polynomial sum_i(q_i-9)X^i (use formal variable x instead of numeric state X if desired). The exact polynomial differences on the first and second reached states are

U_(X*)-U_X = 2P(x),
U_(Y*)-U_Y = 2(1+x)P(x).

Indeed at the second step j>=1 the new folded pair sum equals q_j+q_(j-1)-18 and at j=0 it is 2. The support leaves the true odd center unchanged. Both histories have identical head/center neighborhoods of any prescribed fixed size by increasing the offset 2 and padding m to a sufficiently large even value; use p_i with shifted P instead. The differences vanish to orders >=k and >=k+1 at x=-1 respectively, so all ordinary derivative jets of orders below those bounds coincide. In particular the folded packed differences at x=10 are divisible by 11^k and 11^(k+1), respectively. This is an exact all-k construction, not numerical extrapolation. The terminal global mod11 charge is 1-3=-2=9 mod11 for both (m even, e_(m-1)=11+1+1-10=3), including the actual palindrome.

Scope: no bounded-order additive charge refinement at -1, even with fixed-size head/center data and complete carries for these two steps, can distinguish all physical palindromic hits. The family is not assumed to belong to a particular anti-axis-restricted inductive class; thus this is not an impossibility theorem for all structural invariants or an actual Lychrel construction. The published known palindromePredecessor_iff criterion is not claimed as new. The next mathematical pivot is to retain full ordered interior data (e.g. full polynomial skew modulo 11, whose coefficients are digit differences in [-9,9], so zero iff palindrome), rather than fixed-order scalar jets; closure of a finite-root family is still missing.

Independent sanity check: ordinary Python decimal reverse-and-add, full carry arrays, widths, folded polynomial coefficient differences and mod11^k were asserted for k=0..6; all passed. These examples are only implementation sanity checks of the explicit paper proof. Lean toolchain pin read at lean/lean-toolchain = leanprover/lean4:v4.19.0. This runtime has no lean/lake executable. Telescoping.lean.txt is an uncompiled standalone integer arithmetic draft, not an accepted original-orbit theorem.
