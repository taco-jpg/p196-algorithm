# No literal decimal-prefix semiconjugacy between distinct perpetual ordinary orbits

2027-01-01. Independent whole-number offset lane. **Paper proof and exact arithmetic replay; not Lean-kernel verified. No decimal Lychrel seed is established.** No change to original definitions, registry, or existing files.

Use the original Lychrel196.reverse10, step, orbit, Palindrome in lean/P196/Foundations/LychrelDigitSums.lean. Write R for ordinary reversal, S(x)=x+R(x), W(x) for true decimal width, and R_k for exactly k padded digits reversed. R_k is used only in block identities, never in place of actual R.

## Main result (unbounded variable suffix length)

Let Y_t=S^t(Y_0), N_t=S^t(N_0), both positive. Suppose at every t the actual decimal word of Y_t is a prefix of N_t, i.e.
  w=W(Y_t), k=W(N_t)-w >= 0, P=10^k,
  N_t=P Y_t+b_t, 0<=b_t<P.
Then N_0=Y_0. In particular no proper-prefix lift of ANY ordinary orbit gives a distinct infinite orbit, even with unbounded, endogenous, nonuniform k and independent suffix evolution. This is not a statement about signed quotient errors, arbitrary changing multipliers, or an internal subsequence of a word.

If k>=1, reversal gives R(N)=R_k(b)10^w+R(Y). Thus S(N)-S(Y)=(P-1)Y+b+R_k(b)10^w>0, so proper prefix cannot coalesce while the hypothesis holds. It suffices to rule out k>=1 throughout.

### 1. Exact variable-gap equation

Let g_Y,g_N in {0,1} be actual one-step width increments. Then k'=k+g_N-g_Y, P'=10^k'. The prefix hypothesis at the next time is exactly
  r 10^w = (P'-P)Y+(P'-1)R(Y)+(b'-b), r=R_k(b).
The following proof does not choose g_Y or g_N externally.

### 2. Fixed-gap exclusion (all k)

Suppose k is a fixed positive integer from some time onward. Width w eventually exceeds k, since every positive S-orbit strictly increases. The exact equation becomes
  b'-b = r 10^w-(P-1)R(Y).
Neither b=0 nor b=P-1 has even one such successor: the former gives b'<0, the latter b'>=2(P-1). Hence all b lie in [1,P-2].

Put M=P-1, and divide r 10^w = M Z+rho with 1<=rho<=P-2; rho is nonzero since gcd(10,M)=1 and 0<r<M. The suffix equation forces
  R(Y)=Z+eps, eps in {0,1}, b'=b+rho-eps M.
Indeed eps=(b+rho-b')/M is an integer strictly between -1 and 2.

Let a=R_k(rho). The k-digit r repeated periodically is the fractional expansion of r/M. Therefore the w-digit padded word for Z is its length-w prefix. Reversal gives
  R_w(Z) = a 10^w/M - b/M,
and 10^w a == b (mod M). To check explicitly, write w=qk+s, T=10^s, v=b mod T. The reversed prefix is v P^q + b(1+P+...+P^(q-1)), with a=v P/T+floor(b/T), the right rotation by s of b. The formula also works for s=0. As w>=k, the last k digits of Z have value rho (reduce M Z=r10^w-rho mod P); they are not all nines. Let ell<k be the trailing run of nines in Z. Incrementing Z changes its padded reversal by
  R_w(Z+1)-R_w(Z) = 10^w(-1+11/10^(ell+1)).
There is no overflow of Z+1 when w>=k+1, because rho is not all nines and Z has at least one non-nine among its final k positions.

Define eta=eps(-1+11/10^(ell+1)), alpha=a/M+eta. The **whole-number** coordinates are
  Y = alpha 10^w-b/M,
  S(Y) = (alpha+r/M)10^w-b'/M.
At the next state w'=w+g_Y, write analogous a',eta'. Exact equality and the rotations give
  10^g_Y (a'/M+eta') = (a+r)/M+eta,
  10^g_Y a' == a+r (mod M).
For the congruence, use 10^w a==b, 10^(w+g_Y) a'==b', 10^w r==rho, b'==b+rho modulo M and cancel the invertible 10^w. Consequently j=(10^g_Y a'-a-r)/M is an integer and
  **10^g_Y eta'=eta-j.**

Every nonzero allowed eta has reduced denominator exactly 10^(ell+1), because its numerator 11-10^(ell+1) is coprime to ten. Subtracting an integer preserves the reduced denominator and nonzero status; division by 10 at a growth event increases its decimal denominator exponent by exactly one. Thus once eta is nonzero, infinitely many genuine width increases are incompatible with ell<k. An infinite fixed-gap lift must have eta=0 on its entire sufficiently late tail. Then eps=0, b'=b+rho>b at every clock, impossible in [1,P-2]. This proves fixed-gap exclusion without a bounded search.

**Useful local consequence.** Even for a single synchronous-width edge with w>=k+1, b and r cannot be endpoints, eps is 0 or 1 by the same division (allow b' endpoints), and the first digit of the w-padded R(Y)=Z+eps equals the first digit of the w-padded Z, which equals the first padded digit of r. Indeed Z's last k digits are rho != P-1, so adding at most one cannot propagate to its first position when w>=k+1. Hence Y mod 10=b mod 10=N mod 10.

### 3. Growth mismatch cannot be consecutive; matched units lock the gap

For any positive x define normalized mantissa m(x)=x/10^W(x) in [1/10,1), and reverse mantissa u(x)=R(x)/10^W(x) in [0,1). Under the prefix hypothesis the mantissas of N and Y differ by <delta=10^(-w), and at their successors by <delta as well. Width never decreases.

Take w>=3. Suppose one orbit U does not grow while the other V grows. Denote x=m(U), y=m(V), u=u(U), v=u(V). Their next mantissas are x+u and (y+v)/10. Therefore
  x+u < (x+delta+1)/10+delta,
  9x+10u < 1+11delta.
Since x>=1/10 and delta<=1/1000, this forces x<0.113, u<0.012. U has leading digit 1, units digit 0, and S(U) has units digit 1. Its next mantissa is <0.2+delta, since it is within delta of the growing orbit's next mantissa. The next reverse mantissa of U is <0.2. Thus U cannot grow on the next clock, and cannot be the non-growing member of another mismatch either (that would require its units digit 0). No consecutive mismatches.

If current units digits match, the next units digits match because the leading digits match under the literal prefix hypothesis, and units(S(x))=(units(x)+lead(x)) mod 10. Moreover matching units imply reverse mantissas differ by <0.1 (their first padded digits match). The unnormalized successor mantissas therefore differ by <0.1+delta. A mismatch would instead force their difference >=0.9-delta: if the growing successor has normalized mantissa z>=0.1 and the other z' with |z-z'|<delta, their unnormalized mantissas differ by 10z-z'>0.9-delta. Contradiction. Thus matching units lock all subsequent growth events together and k remains constant, which Section 2 excludes.

By the local consequence in Section 2, a synchronous edge with w>=k+1 is therefore impossible in an infinite prefix lift. If k<=w-2 at any sufficiently late time, either that edge is synchronous (impossible) or the next is synchronous (no consecutive mismatches), with k'<=k+1<=w-1<=w'-1 (also impossible). Consequently at all sufficiently late times,
  **k>=w-1**, hence W(N)-2W(Y)>=-1.

### 4. Incompatible actual outer-head growth extrema

For a positive decimal word of width >=2 let q=lead+units in {1,...,18}; c in {0,1} is the actual incoming carry at the most significant column. Then the real growth bit, next outer sum, and next lead are
  g=[q+c>=10],
  q' = (1+q mod 10) if g=1, else 2q+c,
  a' = 1 if g=1, else q+c.
Allowing both c values only overapproximates true physical rows.

On q=1,...,18 use the following explicit integer potentials:
  Hmin = [0,-1,-1,-2,-2,-2,-2,-3,-3,-3,-3,-3,-3,-3,-3,-4,-4,-4]
  Hmax = [-3,-2,-2,-1,-1,-1,-1,-1,-1,-2,0,0,0,0,0,0,0,0]
For every q,c the 72 elementary inequalities are
  4g-1 >= Hmin(q')-Hmin(q),
  1-2g >= Hmax(q')-Hmax(q).

The tight min edges are:
  1->2,3; 2->4,5; 3->6,7; 4->8,9; 5->10,11;
  6->12,13; 7->14,15; 8->16,17; 9->18; 10->1.
Their sole simple directed cycle is (1,2,5,10), with successor-leading digits (1,3,5,1). The tight max edges are:
  1->2,3; 2->4,5; 3->6,7; 5->11; 6->12,13;
  7->14,15; 8->16,17; 9->18,10; 10->1; 13->4;
  14->5; 15->6; 16->7; 17->8; 18->9.
Their only simple directed cycles are (8,17) and (9,18), each with successor-leading digits (9,1). These lists and inequalities follow by substitution of q=1..18 and c=0,1; see check.py.

Let D=W(N)-2W(Y), H=Hmax(q_N)+Hmin(q_Y). Sum the nonnegative integer slacks of the max inequality for N and min inequality for Y:
  slack_t=4g_Y-2g_N-(H'-H) = -2(D'-D)-(H'-H)>=0.
Section 3 gives D>=-1 eventually, and H is bounded. Thus telescoping bounds the sum of all future nonnegative integer slacks; eventually every slack is zero. The two head paths then eventually stay on cycles of their respective tight finite graphs. Y must traverse the unique min cycle; N must alternate on one max cycle. N's leading digit equals 9 every other clock, whereas Y's eventual leading digits are in {1,3,5}. This contradicts literal prefix equality at every clock. QED.

This final argument handles unbounded k, not just a bounded offset. No equality of center carries or artificial alignment is assumed: all arithmetic is on actual integers, and the head graph is used only for necessary constraints.

## Independent small-additive-offset obstruction

For positive x<y of maximum decimal width L, fix D>=y-x>0 and j with D<10^j. Write Q=10^(L-j-1). If Q>2D+2 and |R(y)-R(x)|<=2D, then
  R(y)>R(x), and y-x == 2 (mod 9).

Proof, same width: split at the lowest k=j+1 digits, P=10^k. The high quotient is equal or increases by exactly one. Equal quotient gives reverse difference a multiple of Q, impossible (fixed-width reversal injective and difference <Q). In the increasing case the low residues are P-C and B, B+C=y-x, B>=0,C>=1. Both B,C-1<10^j. Hence the reversed low-block difference is
  R_k(B)+R_k(C-1)-P+1 == 1 (mod 10).
Since the reversed high-block contribution has absolute value <Q and total difference has absolute value <Q, this integer must be -1,0,or 1; therefore it is 1. The full reverse difference is Q plus a difference of two integers in [0,Q-1], hence positive. Reversal preserves mod 9; the original difference is P+B-(P-C)=B+C, congruent to 1+1=2 modulo 9.

Crossing a width boundary: the gap is small enough that x=10^(L-1)-C has width L-1 and y=10^(L-1)+B has width L, B+C<=D. With P0=10^j,
  R(y)-R(x) = Q(10 R_j(B)+R_j(C-1)-P0)+2.
The bound Q>2D+2 forces the coefficient of Q to be zero; the difference is 2, and modulo 9 gives the claim.

Consequently if two ordinary orbits have nonzero absolute gap at t and gaps <=D at t,t+1,t+2, choose j=digits(D) and suppose 10^L>200D(D+1). Then Q>2D+2. At the first edge the order is preserved and the gap is 2 mod 9; the next gap is 4 mod 9 by ordinary doubling. At the next edge maximum width has not decreased, so the same theorem requires gap 2 mod 9, contradiction. In particular distinct noncoalescing ordinary orbits cannot stay at bounded additive distance. This proof excludes offsets that stay below the indicated square-root scale on three consecutive clocks. It does not exclude offsets that grow substantially.

## Scope / next signed-offset lane

For a genuinely signed offset N=P Y+c, -P<c<P, at fixed actual aligned width w+k, let d=[c<0], A=Y-d, b=c+dP. Provided A has width w, the exact next same-gap relation is
  c'-c = R_k(b)10^w-(P-1)R(Y)+[R_w(Y-d)-R(Y)].
For d=1, let ell be the actual trailing-zero count of Y. When A has width w,
  R_w(Y-1)-R(Y)=10^w(1-11/10^(ell+1)).
This signed borrow term is of head scale, not a small residual. It is exactly the missing ingredient not covered by the prefix theorem; it may change the periodic coefficient and its denominator. A signed-offset construction would have to use such borrow phases or a non-prefix quotient relation and close them under genuine growth. No claimed signed-offset invariant, proof of a perpetual nonpalindromic orbit, or global existence conclusion.

## Verification status

Standalone Python exact-integer/Fraction replay checks 72 finite head inequalities, the three tight simple cycles and labels; 8470 fixed-gap source states, 4214 successor-admissible edges, and 7562 last-digit matches (k=1,2,3, w=k..3k+2). These tests are diagnostics; the preceding unbounded mathematical proof uses explicit arithmetic and finite head tables only. A Lean 4.19.0 executable was not available in the current runtime. No new Lean module, unchecked theorem, or accepted kernel claim is registered.