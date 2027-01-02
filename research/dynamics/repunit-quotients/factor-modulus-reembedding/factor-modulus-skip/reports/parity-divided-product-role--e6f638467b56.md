# Parity-divided adjacent-product role (finite safe edges)

Write \(K(a,b)=(10^a-1)(10^b-1)\), \(a\ge b\ge1\), and \(f\) for the original integer reversal-add. If \(a\ge b\), then
\[
f(K(a,b))=11\,10^{b-1}(10^a-1).
\]
This follows by literal block reversal (disjoint if \(a>b\), or the identical geometric expression at equality).

## Smaller exponent even

For even \(b\ge2\) and \(a\ge b\), \(C=(10^b-1)/11\) is the genuine palindrome \((90)^{(b-2)/2}9\), width \(b-1\). Since \(C<10^a\), the disjoint reversal formula gives
\[
f(K(a,b)/11)=(10^a-1)\big[C+10^{b-1}-R(C-1)\big].
\]
As \(R(C-1)=C-10^{b-2}\), this equals \(11\,10^{b-2}(10^a-1)=f(K(a,b-1))\).
The divided source starts 9 (or 8 when b=2), ends 1, and is nonpalindromic. The common successor ends zero when b>=4; when b=2 it starts 1 and ends 9. The other source K(a,b-1) starts 9 and ends 1.

## Larger exponent even, smaller odd (overlap)

Let a even, b odd, a>b>=3. Put \(k=(b-1)/2\), \(j=(a-b-1)/2\), \(Z=10^{b-1}\), \(P=10^{a-b}\), and \(d=a+b-1\). Then the genuine positive source \(N=K(a,b)/11\) has literal digits
\[
(90)^k(81)^j8(09)^k1
\]
of width d. One proof expands the reciprocal signed decimal polynomial
\((x-1)(x^b-1)\sum_{i=0}^{a/2-1}x^{2i}\) at x=10. Its signs alternate, magnitudes 1 outside the overlap and 2 within; borrow bits alternate 0,1, and its final high block drops. The normalized middle digits are exactly the displayed 8/1 overlap. Alternatively the RLE can be evaluated by geometric sums.
Its literal reversal is \(1(90)^k8(18)^j(09)^k\); using \(8(18)^j=(81)^j8\) gives the exact numerical identity \(10R(N)=N+10^d-1\) (the units of N are 1, so N-1 ends zero). Therefore
\[
X=f(N)=11\,10^{a+b-2}-10^{a-1}-10^{b-1}
=Z\,[P(11Z-1)-1].
\]
The cap \(H=P(11Z-1)-1\) has literal digits \(10\,9^{b-2}8\,9^{a-b}\). Its ordinary reverse is
\[
R(H)=(P-1)10^{b+1}+9\,10^b-99=100PZ-10Z-99.
\]
Since X has trailing rank b-1, another actual step gives
\[
Y=f(X)=(11Z+99)(PZ-1)=(11Z+99)(10^{a-1}-1).
\]
Let \(S=11Z(10^{a-1}-1)=f(K(a-1,b))\).
The cap factor \(11(10^{a-1}-1)\) reverses to \(99(10^{a-1}-1)\); this follows from its literal \(10\,9^{a-3}89\) digits, whose reversal is 9 times itself. Thus \(f(S)=Y\).
The actual common-future chain is
\[
K(a,b)/11\to X\to Y\leftarrow S\leftarrow K(a-1,b).
\]
When a=b+1, X=S; otherwise this is genuinely unequal age, not a samefold claim for the first source. Widths N,X,Y,S are d,d+1,d+1,d+1 respectively. N starts 9 ends 1; X and S have trailing zeros; Y starts 11 and ends 01. K(a-1,b) starts 9 ends 1. Therefore every indicated vertex is nonpalindromic.

**Scope:** finite common-future edges, not an edge between K and K/11 at fixed exponents, nor a rank-increasing closed component or Lychrel proof.