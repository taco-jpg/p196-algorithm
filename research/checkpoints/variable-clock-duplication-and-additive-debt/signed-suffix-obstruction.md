# No all-clock bounded signed suffix debt at a power-of-ten scale

**Status:** exact analytic arithmetic obstruction, not a Lean-certified theorem or a Lychrel existence proof. Extends the bounded proportional-debt route of [variable-clock duplication and additive debt](../variable-clock-duplication-and-additive-debt/README.md) only in the range below. Uses true original decimal reversal and addition.

## Statement

Let `C=10^k`, k>=1, M=C−1. If positive integers x_t,y_t are two synchronous original reverse-and-add orbits, they cannot satisfy

    y_t=C x_t+e_t,        -M<e_t<M

for all sufficiently late t. In particular there is no bounded signed suffix debt in this range with which to instantiate the co-Buchi proportional-pair criterion. This does NOT exclude |e_t|>=M, more general scales, or bounded debt only at variable macro endpoints.

Write R_l for exactly l padded decimal digits reversed as an integer. This padding is auxiliary only. Widths of all positive actual orbits tend to infinity: each step increases the integer by at least one, and grows width by at most one (leading 1 on growth). Discard an initial segment so all widths are arbitrarily large compared with k and all fixed error margins below. A power 10^l with l>=2 has no predecessor: a flat source cannot have raw outer sum 10, whereas a growing source for this target must have q_0=10, then all subsequent q_i=9 to emit a zero with carry1. This contradicts the last mirrored q=q_0=10. Thus x is not a power of ten on this tail. Also e=0 is impossible on a tail satisfying the bound: R(Cx)=R(x), so e'=−M R(x)<=−M. All residues below are therefore strictly between 0 and M.

## Exact physical signed block form

At one clock put L=width(x), H=L−k, g=width(f(x))−L in {0,1}, and use primes for next clock. Define

    s=[e<0],    a=e+Ms (1<=a<M),    b=a+s=e+Cs,
    w=R_k(b),   v=R_k(a),            r=H mod k.

Then y=C(x−s)+b, 1<=b<C, with true width L+k because x is not a power of ten in the negative case and |e|<M. Exact unpadded reversal is R(y)=w*10^L+R(x−s); x−s has width L, and padded R_L(x−s) equals its true integer reversal. Consequently

    M R(x)=w*10^L + R(x−s)−R(x)+e−e'.

We claim x mod C=b. For s=0, R(x)/10^H=w+w/M+O(10^(-H)), so its leading padded k-block is w for all sufficiently large L. All error estimates are uniform in finite e,e' and k. For s=1 let z be the actual trailing-zero count of x. Exact reversal of decrement gives R(x−1)−R(x)=10^L−11*10^(L−z−1). Thus

    M R(x)/10^L=w+1−rho+epsilon,    rho=11/10^(z+1), epsilon=(e−e')/10^L.

As R(x)/10^L is in [10^(-z−1),10^(-z)), z>=k is impossible for large L: the left side is <1 while w+1−rho>=2−1.1/C. For 1<=z<k, the leading block is w because

    R(x)/10^H=w+1−rho+R(x)/10^L+epsilon,

whose difference from w is strictly between 0 and 1 with a fixed positive margin for large L. For z=0 it is w−0.1+R(x)/10^L+epsilon. Here w>=C/10 (by the preceding equation and R(x)/10^L>=0.1); if w>C/10 the positive lower margin is at least a fixed fraction of 1/M, and when w=C/10 a leading block w−1 would contradict z=0 itself. The upper difference is <1 in both cases. Hence the leading k-block of padded R(x) is w, so x mod C=R_k(w)=b.

It follows that x−s is obtained by decrementing only the low k-block b when s=1. Therefore, on BOTH signs,

    M R(x)=(M w+v)*10^H+e−e'.

Write Q=floor(v*10^H/M), tau=v*10^H mod M, and delta=[a+tau>=M]. Modulo M gives a'=a+tau−M delta. With s'=[e'<0] define d=delta−s+s' in {-1,0,1,2}. Then the exact physical numerals are

    R(x)=w*10^H+Q+d,     x=C R_H(Q+d)+b.

For L large, Q+d fits in H padded digits and is nonnegative because 1<=v<M. The H-digit word Q is the truncation of the periodic decimal fraction v/M (period block v with leading zeros permitted). Let u be the padded k-block a rotated right cyclically by r decimal places. Direct grouping of complete k-blocks and the residual r digits gives M R_H(Q)=u*10^H−a. Put

    D=(R_H(Q+d)−R_H(Q))/10^H.

Then

    M x=(u+M D)*10^L−e.

If s=1, w−v=−C+11*10^(k−j−1), where j is the trailing-nine count of the padded k-digit a. This is the exact reversal of increment by one. Since a<M, j<k. For s=0, w=v. Combining with the true reverse identity yields

    M f(x)=(u+v+M*(D+s*(-1+11/10^(j+1))))*10^L−e'.

At next actual clock the same formula for x' gives

    u+v+M*(D+s*(-1+11/10^(j+1))) = 10^g*(u'+M D').

And 10^g u'≡u+v (mod M): tau is rotation left of v by r, a'≡a+tau (mod M), and next r'=r+g (mod k). No arbitrary declared width or carry choices occur here.

## A finite signed debt-count contradiction

Modulo integers, D is 11 times a finite sum A_d of signed monomials 10^(-p), p>=1. Precisely, A_0=0; A_1 is one positive monomial, from reversing increment by one; A_(-1) is one negative monomial from decrement by one; A_2 is two positive monomials from the two successive true increments. Their exponent is respectively one plus the trailing-nine (or, for decrement, trailing-zero) count of the integer being changed. This follows from the exact reversal difference already used above. All involved padded H-digit integers are legal. The signed coefficient sum of A_d is exactly d, even if exponents coincide.

The affine constraint implies

    A_d+s*10^(-(j+1)) ≡ 10^g A_(d')   (mod 1)

after cancelling 11, which is coprime to powers of ten. This is an EXACT equality of all negative-power coefficients: multiply by a large enough power of ten, and remove the lowest column successively. Each coefficient of the difference has magnitude <=5<10, so divisibility by ten forces it to vanish. Terms shifted to exponent zero do not matter.

The signed coefficient sum on the left is d+s=delta+s'. If s'=1, the right arises from d'=delta'−1+s''<=1, so its coefficient sum after discarding exponent-zero terms is at most 1 (a negative monomial can contribute only −1 or 0; a positive monomial at most 1). Thus delta=0, d'=1, delta'=s''=1. But at the NEXT clock s''=1 while delta'=1, so the left coefficient sum is 2 and the right is again at most 1: contradiction. Therefore every sufficiently late s is zero.

On that positive tail, d=delta. If delta=1, its single monomial cannot become zero at the next clock; hence delta'=1, and equality of exponents gives p'=p+g. The trailing-nine count of Q is at most k−1 because Q is periodic truncation of a block not all nine. Hence p<=k. Infinitely many genuine growths make p unbounded, impossible. So delta never becomes 1 on that tail. This leaves e'=e+tau>e at each clock, because 1<=v<M gives 1<=tau<M. The fixed bound e<M is impossible. QED.

## Scope and sanity

This is an all-k theorem rather than a suffix grid, and permits arbitrary physical F/G epochs and sign changes. It rules out only the stated all-clock nonoverlap scale range. The exact per-clock block identities were sanity-checked using true BigInt reversal on fixed selected k=3 examples with d=-1,0,1,2, not used for the theorem. For example a=800,s=0,s'=1, L=12 gives x=900800800800, y=900800800800800. The actual errors y_t−1000 x_t begin 800,−191,−382,−14201: transient signed debt is possible, but the infinite bounded hypothesis fails. No actual positive pair with finitely many palindrome visits or original existence result has been established here.
