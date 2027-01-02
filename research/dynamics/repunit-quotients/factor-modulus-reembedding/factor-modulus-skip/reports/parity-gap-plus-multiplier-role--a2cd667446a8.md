# Parity-gap plus-multiplier product role (finite safe edge)

Let \(t\ge3\) be odd, \(b\ge t\), \(a\ge b\), and \(K(a,b)=(10^a-1)(10^b-1)\).
Set \(c_t=(10^t+1)/11\). For **either** (i) a-b odd with 1<=a-b<=t, or (ii) a>=b+t-1, the original reverse-add has an exact one-clock safe role:
\[
\begin{array}{ll}
f(c_tK(a,b))=11\,10^{a-2}(10^{b+t}-1)=f(K(b+t,a-1)), &\text{in (i)},\\
f(c_tK(a,b))=11\,10^{b+t-2}(10^a-1)=f(K(a,b+t-1)), &\text{in (ii)}.
\end{array}
\]
The overlapping cases agree when a=b+t.

## Binary mask and actual full width

Work in decimal polynomial coordinate x. Let \(U_n(x)=1+x+\cdots+x^{n-1}\), and put
\[
C(x)=\frac{(x^t+1)(x^b-1)}{x^2-1}.
\]
This is a polynomial with binary coefficients: low prefix positions 0..t-2 have ones at even indices and zero at odd; positions t-1..b-1 are all one; positions b..b+t-2 are the reflected suffix (ones at b+1,b+3,...,b+t-2).
Equivalently, if \(J=\sum_{j=0}^{(t-3)/2}x^{2j}\), then
\[
C=J+x^{t-1}U_{b-t+1}(x)+x^{b+1}J.
\]
It is reciprocal of degree b+t-2. Set \(Q(x)=(x^a-1)C(x)\). It is anti-reciprocal of degree d=a+b+t-2, with coefficients in -1,0,1.

For case (i), the shifted prefix and the unshifted suffix on overlap i=a..b+t-2 have the same parity because a-b is odd, so all overlap coefficients cancel. The first positive coefficient is at b+t: at i=b+t-1 shifted prefix index t-1-(a-b) is odd and zero in the overlapping case, then the next is one. If a=b+t, there is no overlap and first positive is at a. The constant coefficient is -1, and all negative coefficients occur before the first positive. Hence low-end borrow is one on 0..b+t-1 and zero afterward. Its reversed mask is \(10^{a-2} U_{b+t}(10)\).

For case (ii), supports are disjoint (a>b+t-2), first positive at a, and the reversed borrow mask is \(10^{b+t-2}U_a(10)\).

In either case the previous high borrow is zero (the positive block has already begun), so Q(10) has true width d+1 with high digit 1, unit digit 9. Scaling by9 retains the identical signed normalization borrow tape: for signed coefficient ±1/0, replacing it by ±9/0 does not alter the sign decision on each column. The digit difference is 8 times the anti-reciprocal coefficient, so true folded raw sums agree. Thus f(9Q(10))=f(Q(10)), with actual true width d+1 for both. Also 9Q(10)=c_t K(a,b).

Padded reversal of the normalized Q columns (or the signed-block carry oracle in the non-drop p=1 case) gives \(f(Q(10))=99B^*\), where B* is the reversed borrow mask above. Explicitly, each digit is q_i-b_(i-1)+10b_i; reversing and summing cancels anti q and telescopes the borrow term to \(11(10-1)B^*\). Substituting each mask gives the stated literal equalities.

The source 9Q(10) starts 9 and ends1, hence is nonpalindromic. The target has trailing zeroes since the indicated exponents are positive and is nonpalindromic. Source width a+b+t-1; target width a+b+t, one actual growth. The pure products on the right are common-next representatives using \(f(K(u,v))=11\,10^{v-1}(10^u-1)\) for u>=v.

**Scope:** this extends the adjacent a=b+1 multiplier edge to odd overlapping gaps and disjoint gaps. It is a finite safe component role change, not an edge between K and its scaled copy in general, nor an infinite safe component.
