# Palindromic-gap signed coefficient reversal and alternating bulk rank obstruction

**Scope:** exact generalized reversal identity, finite six-clock affine bridge for palindromic binary run lengths, and an analytic necessary two-growth scalar obstruction. No original decimal Lychrel number or infinite renewal is proved. This note specializes sparse signed trains to an alternating bulk, not a replacement for the general signed-train work.

## Exact original reversal for arbitrary signed coefficients and palindromic gaps

Let \(e_0>e_1>\cdots>e_n=0\), with gaps \(r_j=e_{j-1}-e_j=r_{n+1-j}\), so \(e_{n-j}=e_0-e_j\). Consider a true positive integer
\[
N=\sum_{i=0}^{n} c_i 10^{e_i}
\]
with signed integer coefficients. The decimal borrow indicators are computed from right to left: \(f_{n+1}=0\), \(f_j=1\) iff \(c_j-f_{j+1}<0\). Put \(H=c_0-f_1>0\), let w be the true decimal digit length of H, and put \(P=10^w\). Assume every gap is at least w and \(-P\le c_j-f_{j+1}<P\) for j>=1. Define \(D_j=c_j-f_{j+1}+Pf_j\) in [0,P-1]. The original n has head H, followed by the r_j-digit block consisting of r_j-w copies of 9f_j and the w-digit padded D_j. Its literal length is exactly e_0+w.

For fixed-width reversal R_w on w digits, the reversed r_j-digit block has value
\[
(R_w(D_j)+f_j)10^{r_j-w}-f_j.
\]
Upon reversing the complete original integer, the high term of this block lies at reflected exponent e_(n-j), and the low term lies at e_(n-j+1) with coefficient -P f_j. Consequently the exact original R(N) is represented by the same exponents with coefficients
\[
d_0=R_w(D_n)+f_n,\qquad
d_i=R_w(D_{n-i})+f_{n-i}-P f_{n-i+1}\ (1\le i<n),\qquad
d_n=R_w(H)-P f_1.
\]
Original reverse-and-add is precisely c_i'=c_i+d_i, as long as each next step satisfies the physical width/gap hypotheses. This is an exact signed polynomial identity, not a carry-free approximation. It remains valid as w changes if the gaps and coefficient bounds remain valid.

If every c_i is divisible by 11 then every d_i is divisible by 11. Indeed R_w(x)≡−P x (mod11), P²≡1; substituting D_j=c_j-f_(j+1)+P f_j cancels both borrow terms. The end formulas obey the same relation.

## Arbitrary anti-binary run payload

Let X be the binary decimal word with 2k reflected maximal run lengths, starting with 1, ending0, whose gaps are palindromic and each at least3. Assume k>=2. Write Q=10^(e_0), U=(Q-1)/9, with P_1=10^(e_1) and r=r_1. Then 9X=Q+sum_i(-1)^i 10^(e_i) for 1<=i<2k. Begin at n0=99X, coefficients c0=11, inner coefficients alternating -11,+11, and c_(2k)=0.

The exact four initial flat clocks and two more original clocks yield the rows below. The symbol C is the even-index bulk coefficient (odd indices have its negative), and L,R denote the first and last interior coefficients.
```
age   A     L      C       R      B
0     11   -11     11     -11      0
1     11    88    -88      88    -99
2     22    66    -66      66    -88
3     44    22    -22      22    -66
4     88   -66     66     -66    -22
5    176  -132     22     -22    -44
6    836  -352   -858     847   -473
```
These formulas apply equally when k=2, with the single even interior coefficient C. At age6 the left anomaly no longer has the sign of the odd bulk; the fixed sign-aligned five-coefficient architecture cannot simply be continued with its usual homogeneous-bulk premise. The arbitrary signed-vector formula above still applies if its width/gap bounds hold; no claim is made that the actual arithmetic stops.

In particular age4 is exactly
\[
n_4=22Q+594X-22=99(2U+6X),
\]
so its quotient by 99 is the literal two-symbol 2/8 anti-complement palette, with the same arbitrary palindromic run tape. This also follows directly from the earlier independently derived quotient run normalization: the final marked-run adjustments −10^r+(10^r−1)−1 cancel to −2 in n4/11. The age5 and age6 formulas are
\[
n_5=11(14Q+18X-4-10P_1),\qquad
n_6=11(154Q-702X-43-110P_1-10^r),
\]
consistent with the independent run-word derivation.

For all these parameters, ages0..3 are nonpalindromic by the leading/last two decimal digits (at age0 the last digit is0; at ages1,2,3 the head blocks11,22,44 differ from reversed last blocks01,12,34). At age4 the interior even coefficient +66 differs from the corresponding reverse coefficient -44. With gaps>=3 the signed difference polynomial cannot be zero: the highest differing coefficient has absolute value at least1, while all lower differences have absolute value at most200 and are separated by at least three decimal places, so they cannot cancel that leading term. This uses k>=2; the single-run family may hit a palindrome at age4. Ages5 and6 have leading/units digits1/6 and8/7 respectively. Thus this is a genuine original finite safe bridge, with true widths, no virtual padding. The checker verifies 168 literal rows against the exact reversal-coefficient identity.

## Alternating bulk map and exact two-G reset obstruction at all w

For a nonzero sign-aligned alternating interior far enough from the two ends, the reflected coefficient of the negative member -C (C>0) is P-R_w(C-1), and of the positive member C is R_w(C-1)-P. Therefore the signed even-bulk amplitude transforms by
\[
T_w(C)=C+R_w(C-1)-P \quad (C>0),\qquad T_w(-C)=-T_w(C).
\]
This is valid only where the adjacent reflected coefficient signs remain the opposite alternating signs and all separated blocks remain within precision.

A natural fixed-profile rank reset with exactly two consecutive genuine growth clocks, while retaining these same exponent locations during the clocks and increasing the two outer gaps by one at reembedding, would require the same signed bulk orientation and C_out=10C. Its precision sequence is w,w+1 for the two operations (and w+2 prior to reembedding). We show the necessary scalar equation has no nonzero solution with 0<C<P.

Let Z=C+R_w(C-1). If Z=P the bulk vanishes. If Z>P then D=Z-P is positive and D<C, since R_w(C-1)<P. The next map at 10P, if positive, is D+R_(w+1)(D-1)-10P<D; if nonpositive it has the wrong sign. Neither yields 10C.

If Z<P then the first signed output is -D with D=P-Z>0. Since D<P, R_(w+1)(D-1)=10R_w(D-1), and D-1=P-1-Z gives R_w(D-1)=P-1-R_w(Z). Returning the original sign with amplitude10C would imply
\[
Z+10R_w(Z)=10C+P-10.
\]
Modulo10 forces Z divisible by10. Write z=Z/10. Dividing the equality gives
\[
z+R_{w-1}(z)=C+P/10-1.
\]
Hence 0<C<P/10. The leading padded digit of C-1 is0, so R_w(C-1) has units0, and the condition on Z forces C divisible by10. Put C=10c and W=P/100; then c<W and
\[
R_w(C-1)=9P/10+10R_{w-2}(c-1),\qquad
z=9W+s,\quad s=c+R_{w-2}(c-1)<W.
\]
Substitution, using R_(w-1)(9W+s)=10R_(w-2)(s)+9, reduces the required equality to
\[
s+10R_{w-2}(s)=10c+W-10,
\]
the same necessary equation at precision w-2 with positive c and s<W. Induction reaches w=1 or2, when positive C<P/10 and 10|C are incompatible. Thus no such consecutive-two-growth fixed-sign bulk scaling exists, regardless of w or cap coefficients. This does not exclude interleaved flats, larger total growth, sign/axis swaps, or interacting/overlapping sparse blocks.

As a separately finite necessary check for the natural initial precision w=2, the executable considers all positive multiples 11d with 1<=d<=9 and clock F^a G F^b G F^c, 0<=a,b,c<=4, updating precision by each G. There are 1125 exact scalar calendars, no same-sign 10C return. Negative starting sign is symmetric. No higher-precision sweep is asserted.

## Existence gap

The finite bridge does not return to its initial palette at a larger rank. In particular the age6 first boundary anomaly changes sign relative to the alternating interior, so a claim of indefinite fixed-spaced five-coefficient evolution without testing sign/precision would be false. A productive continuation needs actual widening gaps, a true same-next alias reembedding, an alternative signed bulk/axis renewal, or a genuinely different physical construction.
