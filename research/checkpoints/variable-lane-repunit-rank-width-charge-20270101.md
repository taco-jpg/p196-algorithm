# Variable-lane repunit rank births: strict width barrier, carry walls, and sharp genuine births

2027-01-01. Paper proof / exact arithmetic checkpoint, not a Lean acceptance or a Lychrel existence proof. Original operation is Lychrel196.step from lean/P196/Foundations/LychrelDigitSums.lean, with canonical decimal width and reversal dropping leading zeros. No new definitions of the problem. This is a variable-rank argument, not a fixed triple-lane glider or bounded-cap census.

Write M_r=10^r-1, R(n)=reverse10(n), and L=digits(n). A paired rank r means M_r divides both n and R(n). A safe edge means neither n nor n'=n+R(n) is palindromic.

## 1. Strict all-width rank-jump barrier

**Theorem (paper).** If r<s are positive, M_r divides n and R(n), and M_s divides n', then a safe edge satisfies

    L >= r+s-gcd(r,s)+1.

No bound on the number of lanes, no equal-width block assumption, and no paired-factor hypothesis on R(n') are required. In particular no safe upward rank jump can start at L<=2r. At first possible contact L=2r+1, the jump s=r+d must have d|r (including d=r).

Proof. Put g=gcd(r,s), D=r+s-g, X=10^g. The common multiple C=lcm(M_r,M_s)=M_s*(M_r/M_g). If g=r, C=M_s and D=s. For L<s, n'<M_s. For L=s, the only possible multiples are M_s (a palindrome) and 2M_s (the absolute largest sum, forcing n=M_s). Thus no safe edge at L<=D.

Suppose g<r. Put a=r/g>=2, b=s/g>a, B=1+X+...+X^(a-1). Then C=(X^b-1)B is strictly greater than 10^D=X^(a+b-1): after removing the leading term, X^b*(B-X^(a-1))-B>0 since B-X^(a-1)>=X^(a-2), and B<X^a<=X^(a+b-2). If L<D, n'<C. If L=D, n'<2*10^D<2C, so n'=C and its width is L+1.

Let d_i be source digits from least significant, c_i in {0,1} the actual incoming addition carries, c_0=0,c_L=1, and y_i the target digits. Raw sums d_i+d_(L-1-i) are symmetric, so for j=L-1-i,

    y_i-y_j=10*(c_(L-i)-c_(i+1))+c_i-c_(L-1-i).

Hence |y_i-y_j| is in {0,1,9}. The target C has exact blocks (B-1) | (M_s-(B-1)), the latter padded to s digits; B-1 has digits 1 at g,2g,...,(a-1)g and 0 elsewhere. If a>=3, at i=g the low digit is 8 and its reflected partner j=L-1-g is in the high block with digit 0 or 1, giving prohibited difference 7 or 8. Thus only a=2 remains.

For a=2, r=2g and b is odd (coprime to 2). L=(b+1)g is even and divisible by r. The target lower digits are all 9 except y_g=8; the high block has its sole 1 at position L. The g outer pairs have difference 9. Each forces (c_i,c_(L-i))=(0,1) and (c_(i+1),c_(L-i-1))=(0,1). At i=g the difference -1 forces the next pair of carries (1,1); each remaining inner pair of difference 0 propagates (1,1) to the true even center. Thus the source raw sums are exactly 9 on the g outer pairs and 18 throughout the interior. Every interior source digit is 9. Put deficits z_i=9-d_i. Each residue class modulo 2g contains exactly one outer digit, since the last g indices start at s=bg and b is odd. Hence the aggregate deficit digits Z_j are in 0..9, and Z_j+Z_(2g-1-j)=9. Their positional integer Z lies strictly between 0 and M_r. But n is congruent to -Z modulo M_r, since the all-9 word has length divisible by r. Contradiction to M_r|n. This proves the strict barrier with actual carries and true center.

For a jump d=s-r>0, g=gcd(r,d)<=d. Consequently D>=2r. At L=2r+1 the theorem forces d<=g, i.e. d|r. If the rank stays s after a jump, another increase cannot occur until width >=2s+1. Since one original clock increases width by at most one, this gives an endogenous minimum dwell time, not an externally selected clock.

## 2. Arbitrary-excess carry-wall multiplier test

Suppose g<r, a=r/g>=3, L=D+e, e>=1, and g>=e+3. Any actual target divisible by both factors equals J*C, 1<=J<2*10^e. Write w=digits(J), H=r-g. The exact high block is JB-1 (separated copies of J at spacing g, with only the lowest copy reduced by 1); the low block is its s-digit 9-complement. Its width is D+w. Thus w=e on a flat step and w=e+1 on a growing step.

For a reflected pair define a_i=c_i, b_i=c_(L-i), and difference Delta_i=y_i-y_(L-1-i). Then

    Delta_i=10*(b_i-a_(i+1))+a_i-b_(i+1).

Whenever Delta_i=9, both adjacent cut states are exactly (0,1). Across any length-k block bounded by such cuts, multiply 9-Delta_i by the powers of 10 in local increasing order and sum. The a_i terms telescope, and the b_i terms give the exact identity

    sum_{j=0}^{k-1} (9-Delta_(i+j))*10^j
       = 99 * sum_{j=1}^{k-1} (1-b_(i+j))*10^(j-1).

In the separated interior copy around i=g, the complement and reflected high copy align with w-1-i modulo g in the flat case, and w-2-i in the growing case. Because a>=3 and g>=e+3, the block and both bounding gaps are fully inside the opposed high/low region (not at a true center or end seam). More explicitly: flat uses indices g..g+w-1 bounded by g-1,g+w; growth uses g-1..g+w-1 bounded by g-2,g+w. At the bounding digits the low block is 9 and the high block 0. The local defect polynomial therefore satisfies

    flat:   J + rev_w(J)     = 99*W, W has at most w-1 binary decimal digits;
    growth: 10*J + rev_w(J)  = 99*W, W has at most w binary decimal digits.

Here rev_w is padded width-w reversal; its integer value drops leading zeros. The test is necessary, not sufficient.

At the first three-lane contact e=1, g>=4, a>=3, no multiplier passes: flat J=1..9 gives 2J in 2..18; growth J=10+u with 0<=u<=9 gives 101+20u, never divisible by 99. Hence at L=2r+1, a safe new factor rank s=r+d can only use d|r with d in {1,2,3,r/2 (if integral),r}. The cases not excluded are not asserted feasible. This rules out large proper-divisor jumps with three or more old rank blocks per modulus ratio at the first contact. It does not assume stationary lane count.

## 3. Sharp genuine maximal-rank birth and endogenous safe cap episode

For every odd s>=3, Q=10^s, let

    n=12Q-21, R(n)=98Q-89,
    n'=110(Q-1), R(n')=99(Q-1).

These are exact original decimal reversals: the input is 11 followed by s-2 nines followed by 79; its reversal is 97 followed by s-2 nines followed by 11. The target has the canonical leading 1 and trailing 0, and its reverse drops that zero. Both input and output are nonpalindromic. Since Q=10 mod 99, n and R(n) are divisible by 99. Also 98*n-12*R(n)=-990, so no M_j with j>=3 can divide both. The old maximum paired rank is exactly 2. The new maximum paired rank is exactly s: gcd(n',R(n'))=11*M_s, which is less than M_(s+2), and M_(s+1) cannot divide 11*M_s (it is greater than half that quantity and not equal to it for s>=3). This is an actual birth, not a reassignment of a factor already available. Width L=s+2=D+1 attains the strict bound. The number of old lanes is unbounded over the family; the new state has at most two lanes.

For any Q=10^s and 2<=A<=Q, U=A-1, h=digits(U), the exact digit split is

    (Q-1)A = U*Q + (Q-1-U),
    R((Q-1)A) = (Q-1)*(10^h - rev_h(U)).

This handles all trailing zeros by the true source width s+h. Hence the actual coefficient update is A -> A+10^h-rev_h(A-1). It is independent of s while A<=Q. Its output is always 2 modulo 9, because reversal preserves residue modulo 9. Starting with A=110, every in-range state is nonpalindromic: A=2 mod 9 whereas its reversal coefficient is 0 mod 9. A strictly increases, so every fixed s eventually exits the two-lane cap; no claim is made about the exit state. Since A_next<=11A, choosing an odd s with 110*11^T<=10^s proves at least T subsequent actual safe clocks, with no simulation premise. This is an arbitrary-horizon family of finite seeds, not a single infinite-safe seed.

Direct same-species renewal at the first cap exit is blocked for s>=6 if the old factor is still paired: to reach 110*M_t, t>s, requires M_s/M_gcd(s,t)|110. A proper gcd is <=s/2, making that quotient >110. Thus s|t and t>=2s; the proposed target has width at least 2s+3, but from width 2s+1 a single original step has width at most 2s+2. This only excludes the direct return to multiplier 110, not a longer epoch or a transition that drops the old paired factor.

## 4. Variable-rank charge accounting and precise remaining obligation

For any modulus rank, aggregate physical digits by residue and write t_j=10*c_j-c_(j-1) with cyclic indices. The sum of these aggregate carries, q=sum c_j, is exactly digitSum(n)/9, regardless of the number of lanes or uneven final block. For an actual reverse-and-add transition with old/new ranks, q'=2q-C_phys where C_phys is the total number of outgoing physical addition carries, including the final overflow carry. This does not confuse cyclic carries with physical ones. For n divisible by 9, n+R(n)=2*digitSum(n) modulo 81, since 10^i=1+9i modulo 81. A palindrome divisible by 9 is congruent to its digit sum modulo 81. Consequently C_phys not congruent to 0 modulo 9 is a sufficient nonpalindromicity witness for the actual next state. This is a charge bookkeeping identity / safety filter, not a closure claim. The cap episode above has a stronger safety witness that also covers ranks divisible by 9.

Remaining global task: find a genuine return after the cap exits, possibly with lower rank and changed multiplier; maintain an unbounded sequence of actual charge-safe episodes. Rank increases need strict width slack, and first-contact jumps with large proper divisors face the exact carry-wall test. Arbitrary safe horizons, a one-step maximal-rank birth, and the ability to reembed a state do not establish a fixed finite seed. No such closure or existence proof was obtained.

## Verification scope

Independent exact-integer check in Python (diagnostic only, not a proof): enumerate positive n<10^7 divisible by M_r, r=1..6; discard palindromic n and n'; for each R=r+1..digits(n)+1 with M_R|n', additionally imposing M_r|R(n) for the theorem. A broader test without that extra condition had 1,121,871 nonpal source/rank edges and 226,428 transfers and no violation; the proof above uses the paired hypothesis. Explicit sharp transfers include 11979 -> 109890 (rank 2 to 3), 1199979 -> 10999890 (rank 2 to 5), and 1054944 -> 5549445 (rank 3 to 4; reaches a palindrome later, so not an existence witness). The symbolic proofs, not the finite diagnostic, establish the stated all-width restrictions. Lean/lake unavailable in the current execution environment; no Lean 4.19 compilation or axiom audit of this checkpoint is claimed. Current repository README explicitly still records existence as unresolved. No branch, PR, forced ref, or accepted Lean theorem was created.
