# Variable-clock duplication and bounded additive debt

Status: **paper proofs**, not Lean-verified and not a decimal Lychrel existence proof. The map throughout is the original integer T(n)=n+R(n), where R is canonical decimal reversal. R_m is the reversal of exactly m padded digits, used solely in identities for actual finite integers. This checkpoint concerns variable-clock relations between actual roots, not a stationary body/exterior graph. No finite width cap is used in the theorems. Main inspected at 432664840ba2c31eb7afd2944d85758bf82b17eb.

## 1. Exact duplication cannot catch up across one shorter growth

**Theorem.** Let x be any positive integer of true width L, let B=10^L, and suppose z=T(x) has width L+1. Define y_0=(B+1)x (two copies of the L-digit word x), and y_t=T^t(y_0). Then for EVERY t>=0,
    
    y_t != (10B+1)z.

In particular, one cannot reenter exact two-copy dilation at the next ordinary shorter-root clock by letting the longer root run for arbitrarily many actual clocks. This permits all real carries, center parities, and variable longer-root waiting times. It does not assert impossibility of reentry at a later shorter-root clock, a larger separator stock, or a nonzero defect.

**Preliminaries.** All positive orbits increase strictly; width increases by at most one, and a growth produces leading digit 1. If a,b are the leading/units digits of a width >=2 input and q=a+b, the next units digit is q mod 10; the next leading digit is q+c in a nongrowth (c in {0,1} is the true incoming high carry), so the next outer sum is 2q+c. Growth is forced at q>=10, impossible at q<=8. In particular, starting at outer sum 4, the next nongrowth gives 8 or 9. Growth may occur from 9 (units 9); otherwise the next nongrowth gives 16,17,18, and the following growth gives units 6,7,8. Thus the first subsequent growth from outer sum 4 has units in {6,7,8,9}.

Exact duplication gives R(y_0)=(B+1)R(x), hence y_1=(B+1)z. Since B<=z<=2B-2, y_1 has width 2L+1, whereas the target Y=(10B+1)z has width 2L+2 and leading digit 1. Let g>=2 be the first clock at width 2L+2, if Y is ever attained. The target clock is g or g+1: the only nongrowth preserving leading digit 1 has input leading 1, units 0, high incoming carry 0, and output units 1. A further step then has leading digit >=2; strict increase prevents any later return to leading 1 at that width.

### 1a. Exact overlap reversal law

Suppose an odd-width intermediate y=(B+1)u still has width 2L+1, and write u=aB+w, 1<=a<=9, 0<=w<B. (The bounds on y force B<=u<10B.) Then

    y=(u+a)B+w,
    R(y)=10B R_L(w)+R_(L+1)(u+a),
    R(u)=10 R_L(w)+a.

Here u+a<10B because y still has width 2L+1. If a+(w mod 10)<=9, there is no carry in u+a and

    R(y)=(B+1)R(u),    T(y)=(B+1)T(u).

Otherwise addition of a crosses the units column and propagates through h>=0 consecutive nines at positions 1,...,h, stopping at position h+1<=L. Put j=L-h-1, so 0<=j<=L-1. Direct reversal of the actual changed digits gives

    R(u+a)-R(u)
      =(a-10)B - 9 sum_(i=1)^h 10^(L-i) + 10^(L-h-1)
      =aB-11(B-10^j).

Consequently

    T(y)=(B+1)T(u)-11(B-10^j).

In the second case y's leading digit is >=a (possibly bumped by the overlap carry), and its units digit is w mod 10. Thus its outer sum is >=10 and its next step is genuine growth. Before g-1 all the longer-root states must therefore be exact multiples of B+1, with u the corresponding ordinary iterate of z. At g there is either an exact multiple of B+1 or precisely the displayed one-step overlap defect; no earlier defect is discarded.

### 1b. Target cannot occur at g

In the exact multiple case, equality to Y forces (B+1)|z because gcd(B+1,10B+1)=gcd(B+1,9)=1. Thus z=B+1. Its first states z,2z,4z,8z are palindromic, with outer sums 2,4,8,16. Their longer multiples (B+1)^2 times 1,2,4,8 have width 2L+1 (8(B+1)^2<10B^2 for B>=10). The next step is necessarily the overlap-defect growth, not an exact-multiple growth, a contradiction.

In the defect case, write z=B+w0. Reducing equality to Y modulo B+1 gives

    9w0+2+11*10^j = k(B+1).

The LHS is positive and <11(B+1) because 0<=w0<=B-2 and 10^j<=B/10. Hence 1<=k<=10. Modulo 9 it is 4 and B+1 is 2, so k=2. Therefore

    9w0+11*10^j=2B,
    w0=10^j C_(L-j),   C_r=(2*10^r-11)/9.

For r>=1, C_r is the r-digit block of r-1 twos followed by 1.

* j=0: z is the palindrome 1 followed by L-1 twos followed by 1, with units 1. The exact overlap law gives y_2=(B+1)2z, still width 2L+1, leading/units 2 (explicitly 2z has leading/units 2 and the overlap adds 2 without a carry). Thus y_2 has outer sum 4. By the preliminary outer law the second longer growth cannot have units 1. No hit at g.
* j>=1: z has units 0. Because z is an actual growth image of width-L x, the original outer raw sum of x was exactly 10 (the only growth-eligible sum <=18 with units 0). The second most significant digit of z is therefore 0 or 1, the actual high incoming carry. If L-j>=2 then the second digit is 2, impossible. Hence j=L-1, z=11*10^(L-1), L>=2. Its next ordinary state z1=z+11 is palindromic (121 at L=2, 1111 at L=3, and 11 followed by zeros then 11 at L>=4). The overlap law gives y_2=(B+1)z1 and y_3=(B+1)2z1, both still width 2L+1. The latter has leading/units 2 and outer sum 4. The next growth cannot have units 0. No hit at g.

### 1c. Target cannot occur at g+1

A nongrowth preserving leading 1 necessarily has input units 0 and output units 1. Thus y_g has units 0, z has units 1. Since z is a genuine growth image, the outer raw sum of x was 11 and z's second leading digit is 1 or 2. L=1 cannot give such a growth output (a one-digit input doubles), so L>=2.

The actual nongrowth y_g -> Y has outer raw sum 1, and both low outgoing carry and high incoming carry at the outer pair are zero. Its second high output digit is <=2, so the second raw pair sum of y_g is <=2. Its second low output digit equals that raw sum. Therefore the sum of second leading and second trailing digits of Y, equivalently of z, is <=4. The overlap y_1=(B+1)z has exactly these first two and last two digits: z's leading/units are 1, and the overlap increments only the central digit. Its true high incoming carry at the outermost column is zero because the next raw pair sum is <=4. Hence y_2 has leading/units 2, outer sum 4. The subsequent actual growth cannot have units 0, contradicting y_g. This exhausts all target clocks. QED.

**Separator stock.** For a nonnegative integer k, the exact two-copy word with k intervening zeros is (10^(L+k)+1)x. A synchronous nongrowth preserves k; a synchronous shorter growth consumes one separator zero when k>=1. At stock zero, the theorem excludes one-growth/zero-stock catch-up even with arbitrary longer-root time change. A variable positive-stock reset, several shorter clocks per macro, or a persistent nonzero defect remains a different problem. No claim is made that this excludes all such variants.

## 2. Bounded additive mismatch at every elementary event cannot keep distinct tails

**Theorem.** Let x_i and y_j be any two original positive orbits. Suppose an infinite alignment of their clocks advances one or both indices by one at every event, and their actual integer values stay within a fixed K at every event. Then equal actual values occur arbitrarily late in the alignment; in particular the two roots share an actual future tail. There is no indefinitely distinct, bounded-additive-distance coupling under arbitrary elementary stuttering. This statement does not require any palindrome hypothesis. It does not cover bounds only at the endpoints of longer macros with unbounded intermediate excursions.

### 2a. Close ordinary neighbors and close reversals have the same orientation

Fix K>=1. For all sufficiently large x<y with 0<delta=y-x<=K and |epsilon|=|R(y)-R(x)|<=2K, one has epsilon>0. This is a uniform arithmetic assertion, including asynchronous true-width boundaries.

Same width L: split into lower m=floor(L/2) and upper L-m digits; set U=10^m, V=10^(L-m), with U>K and V>4K+20. Write x=AU+B0, y=CU+D, 0<=B0,D<U. Then C-A is 0 or 1. If C=A, the reversed difference is a nonzero integer multiple of V (padded reversal is injective), impossible. Thus C=A+1, B0!=D. Write H=R_m(D)-R_m(B0), a nonzero integer. For increment by one inside the fixed upper width, exact carry through trailing nines gives

    R_(L-m)(A+1)-R_(L-m)(A)=-V+11*10^j,  0<=j<L-m.

Thus epsilon=(H-1)V+11*10^j. If H<=-1 this is <=-0.9V; if H>=2 it exceeds V. Both contradict the bound. Therefore H=1 and epsilon=11*10^j>0. Reversing the lower-block equality R_m(D)=R_m(B0)+1 also shows delta=11*10^k for some 0<=k<m.

Unequal widths: for sufficiently large x and fixed K, the gap can only be one. Write x=10^L-a, y=10^L+b, with a>=1,b>=0,a+b<=K. Fix k with 10^k>K, and let Q=10^(L-k)>2K+2. The exact padded low-block identities are

    R(x)=Q*(R_k(10^k-a)+1)-1,
    R(y)=10Q*R_k(b)+1.

Hence epsilon=Q*(10R_k(b)-R_k(10^k-a)-1)+2. The bound forces the integer coefficient to be zero, so epsilon=2>0.

It follows that any simultaneous step whose two endpoints both satisfy the distance bound strictly increases the nonzero distance: epsilon is bounded by 2K from the endpoint bounds, has the same sign as delta, and the next signed difference is delta+epsilon.

### 2b. One-sided clock events do not permit a reset

A one-sided step of n in the bounded alignment has R(n)<=2K. Let k0 be the decimal width of 2K. If n has sufficiently large width L, this implies n is divisible by 10^(L-k0), since the padded reversal has at least L-k0 initial zeros. Choose the large-width threshold so 10^(L-k0)>2K and 10^floor(L/2)>2K, with L-k0>=floor(L/2).

If the advancing n is the larger member, the distance strictly increases. If n is the smaller member and the other is n+delta with 1<=delta<=K, then after the solitary advance the two values are n+r and n+delta, 1<=r=R(n)<=2K. Either they are equal, or both lie strictly above the same multiple n of 10^(L-k0), within 2K. They have the same true width L and the same upper half (the next decimal-width boundary and upper-half boundary are further away). Neither can have reversal <=2K: that would require it also be a multiple of 10^(L-k0). So the next event must be simultaneous. Their equal upper halves and unequal lower halves give a reversal difference of magnitude at least 10^(L-floor(L/2)), incompatible with keeping distance <=K at that simultaneous step. Thus a smaller-member solitary advance cannot occur on an infinite distinct bounded tail.

If no equal values occur after some event, both values eventually exceed the threshold (indices must both be unbounded, since one or both advance at each event and the values are within K). Every later event must then strictly increase the positive integer distance, contradicting K. This proves the theorem, including arbitrary true growth and arbitrary one-clock stuttering. QED.

## 3. Pivot: bounded proportional debt gives a co-Buchi route, but is not yet instantiated

The preceding result excludes scale C=1 for an all-clock bounded noncoalescent coupling. A genuine multiplicative scale C>1 is different, since the absolute differences of the values themselves need not be bounded. Here is a rigorous safety reduction, stronger than requiring residue nondivisibility.

For an L-digit n, m=floor(L/2)>=1, the smallest nonzero absolute skew |n-R(n)| is at least 9*10^(m-1). To see this, write the leading and trailing m-digit blocks as A,B0, with the central digit cancelled if L is odd. The skew is

    (A-R_m(B0))*10^(m+(L mod 2)) + (B0-R_m(A)).

If the first coefficient is zero, the number is palindromic. If its magnitude is >=2, the stated bound is immediate since the last difference has magnitude <10^m. For coefficient +1, the exact increment-reversal formula above gives

    skew = 10^(m+(L mod 2)) + 10^m - 11*10^j,  0<=j<m.

The negative case is symmetric. This proves the bound even with true trailing zeros.

Now take two actual synchronous positive orbits and any fixed integer C>=1. Put e_t=y_t-C*x_t. Exactly,

    (y_t-R(y_t))-C*(x_t-R(x_t))=2e_t-e_(t+1).

If |e_t|<=A for every sufficiently late actual clock, the RHS has magnitude <=3A. At all sufficiently late clocks a palindrome on either side forces the other side to be a palindrome too, by the skew lower bound and unbounded actual widths; in particular it forces e_(t+1)=2e_t. Thus if there were a bounded proportional-debt pair with only finitely many exact doubling events e_(t+1)=2e_t, BOTH genuine orbits would have finitely many palindrome visits. An actual eventual constant nonzero offset would suffice, without any divisibility restriction on C or the offset. This is a precise target for a nonlinear signed-borrow/multiplication-carry coupling; no such actual root pair is established here.

Necessary conditions for an eventual constant offset a: mod9 gives a=0 mod9, since R(y)=C R(x) and reversal preserves mod9. Every actual positive orbit eventually visits an even-width source (width grows unboundedly in single increments), after which all its states are divisible by 11, since R(n) is congruent to either n or -n mod11. Thus a=0 mod99 on a tail. For same true width, a strictly positive constant offset is impossible: use forward multiplication carries c_i>=0 with c_0=a,c_L=0, and reflected multiplication carries d_i>=0 with d_L=d_0=0. Equality of the actual output digits implies c_i-d_(i+1)=10(c_(i+1)-d_i). Descending from the top where c_L=d_L=0 gives c_i=d_i=0 at each column by nonnegativity, contradicting a>0. Negative offset, differing widths, and genuinely variable bounded debt are not covered by that last observation.

Exploratory controls (not used in any proof): direct integer replay of all shorter roots of widths 1 through 5 found no exact zero-stock catch-up and no catch-up with one or two separator zeros at that growth. A small proportional candidate scout (1<=x<=20000, 2<=C<=30, 0<|a|<=990, 99 divides a, C does not divide a) found only transient equal-offset traces; this is not a bounded-root existence argument or an all-width exclusion.

## 4. Continued affine construction attempt: constant single-digit scale is impossible

**Theorem.** For any integer C in {2,...,9} and any fixed signed integer a, two actual positive orbits cannot satisfy y_t=C*x_t+a at every sufficiently late ordinary synchronous clock. In particular the constant nonzero offset sufficient condition in Section 3 has no realization with a one-digit multiplier. This also covers a=0 and does not assume any residue class or fixed width difference.

Indeed, the constant-offset hypothesis implies R(y_t)=C R(x_t) at every clock of its tail. Write the true width of x as L, W=10^(L-1), and choose a tail with |a|<W. Then y has width L or L+1. If h and b are the actual leading digits of x and y, the units digit of the exact reversal identity gives b=(C*h) mod 10, irrespective of trailing zeros.

If the gap is zero, C*h<=9: C*h>=11 would imply y>10W; C*h=10 would give b=0. Also, multiplying the padded reversed x by C from its least significant end with zero initial carry and zero final overflow gives y's units digit = C*(x's units digit)+d_1, where d_1>=0 is the actual last incoming multiplication carry. Thus both outer digits of x are <=floor(9/C), and their sum is <=8. Such a clock cannot grow x.

If the gap is one, write C*h=10k+r, 0<=r<=9. We must have r=b>=1. Since x is in [hW,(h+1)W) and |a|<W, division of y by 10W gives b in {k,k+1}. Equality r=k would force C*h=11k, impossible for positive C,h<=9. Thus r=k+1 and C*h=11k+1. Moreover r+C>=10 is necessary: if r+C<=9 then y<(10k+r+C+1)W<=10(k+1)W, contradicting b=k+1.

The complete small scalar arithmetic is:

| C | h solving C*h=11k+1 | r | r+C |
|---|---|---|---|
| 2 | 6 | 2 | 4 |
| 3 | 4 | 2 | 5 |
| 4 | 3 | 2 | 6 |
| 5 | 9 | 5 | 10 |
| 6 | 2 | 2 | 8 |
| 7 | 8 | 6 | 13 |
| 8 | 7 | 6 | 14 |
| 9 | 5 | 5 | 14 |

These are simply the solutions of the displayed equality with h in 1,...,9 and k=floor(C*h/10), not a digit-width scan. Thus no gap-one state is possible for C=2,3,4,6. For C=5,7,8,9 a gap-one state's x must have leading digit at least 5. At a gap-zero state for those C the next x does not grow and its leading digit is at most 2*floor(9/C)+1=3, so it cannot enter gap one.

After any sufficiently late actual growth of x, x has leading digit 1; the preceding restrictions imply that y then has the same width. That state cannot grow x or enter gap one at the next clock, and the same reasoning repeats forever. This contradicts the unbounded true widths of positive actual orbits. QED.

### Exact signed multiplication-carry equations for the variable-debt escape

Here is a further algebraic reduction retaining all carries, including bounded negative endpoint borrows. At an actual aligned clock write

    y=C*x+e,    R(y)=C*R(x)+f,    f=e_next-e.

Let x have true width L, y width N=L+d (d>=0), and let x_i,y_i denote actual units-first digits, with x_i=0 outside [0,L). Forward signed multiplication has carries c_0=e,c_N=0, and reflected signed multiplication has carries p_N=f,p_0=0. The digit equations for 0<=i<N are

    y_i=C*x_i+c_i-10*c_(i+1)
       =C*x_(i-d)+p_(i+1)-10*p_i.

These are true Euclidean carries, not independent ports. They exist because both integer equalities hold, including the padded reversed width; arbitrary signed initial carries are allowed.

Subtract the two equations after multiplying by 10^i and summing. Evaluate the reflected expression at 10 and the forward expression at 1/10. Equivalently use the two finite digit polynomials and cancel endpoint terms. The exact identities are

    99 sum_(i=1)^(N-1) p_i*10^(i-1)
       =C*(10^d-1)*x + f*10^(N-1) - e,

    99 sum_(i=1)^(N-1) c_i*10^(N-1-i)
       =C*(10^d-1)*R(x) + e*10^(N-1) - f.

This supplies a simultaneous two-boundary resource law even across changes of d. In particular for d=0 and e,f both multiples of 99, the two weighted carry words equal a bounded signed low-end constant plus a high-end multiple of 10^(N-1). For 2<=C<=8 and bounded |e|,|f|, each ordinary multiplication carry is in [-1,C] after a bounded number of columns from its starting boundary: the Euclidean recurrence is floor((C*digit+carry)/10), with digit in 0,...,9. Once this interval is reached it is invariant; the initial carry contracts into it in a number of steps depending only on the bound and C. The upper endpoint C can persist through a run of nines when the initial signed carry is large, so replacing C by C-1 is not justified. C=9 is not included in the following signed-digit uniqueness consequence, although both exact weighted identities still hold.

Consequently at d=0 these carry words have zero coefficients throughout a common interior, outside a uniformly bounded number of columns at both ends. Proof: reduce each weighted equation divided by 99 modulo the power of ten covering the portion away from the starting boundary. Its signed digits lie in [-1,8]; they are unique modulo that power because this alphabet contains exactly one representative of each residue mod10, recursively. The fixed bounded integer on the low end has a finite signed expansion in [-1,8] (repeated quotient by 10 with the unique digit remainder; the quotient decreases in magnitude until zero), of uniformly bounded length. All later digits in the reduced portion must therefore be zero. This applies in opposite orientations to the two carry words. The digit equations now imply y_i=C*x_i in the common interior, so x_i<=floor(9/C) there.

This is an exact necessary interior constraint for the bounded variable debt route, not an all-time invariant: the caps, the d>0 phases, and the finite positive root still need to be constructed. The use of signed carries here is essential; replacing them by nonnegative ones when e or f is negative would be invalid.

## Verification and remaining gap

These are all-width integer paper proofs. No Lean 4.19 executable was available in the research runtime; network installation was unavailable. No kernel compilation, official replay, endpoint axiom audit, or accepted Lean module is claimed. The exact original reverse-add arithmetic is retained throughout; there is no alternate map or conditional statement labeled as a witness. The next substantive target is genuinely variable proportional debt (or a constant scale C>=10 not excluded here), with finitely many exact doublings, or a macro relation permitting nontrivial intermediate excursions, instantiated by finite actual roots. For 2<=C<=8, the signed equations above impose uniform zero-carry interiors at gap-zero clocks when both debts are multiples of 99, but do not close the variable-width caps. P196 and decimal Lychrel existence remain unresolved.
