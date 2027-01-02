# Cyclotomic signed-block rank bridge (finite common-future identities)

Let \(P=10^p\), \(p\ge2\). Let \(c\ge2\) be a decimal palindrome of true width \(a\le p\), with every digit in \(0,1,2,3,4\). Its exterior digits are nonzero. Write \(T=10^{a-1}\), \(A=11T\).
All reversals below are **ordinary decimal reversal** (trailing zeroes discarded); a subscript denotes padded reversal solely in an intermediate block calculation.

## Exact overlapping bridge

Set \(N=c(P^2-1)(P-1)^2\). Since \(2c<P\), its genuine base-P blocks from the high side are
\[
[c-1,\;P-2c,\;0,\;2c-1,\;P-c].
\]
The high block has true width a; every other block is padded to p. Both c and 2c are palindromes of width a (doubling is carry-free), and their units are nonzero. Consequently
\[
\Phi(c):=10^a-R_a(c-1)=A-c,\quad
\Phi(2c)=A-2c.
\]
For an integer u of width a, \(R_p(P-u)=\Phi(u)P/10^a-1\). Padded reversal of \(2c-1\) is \(R_a(2c-1)P/10^a\). Reversing the displayed physical blocks therefore gives
\[
R(N)=\Phi(c)P^4-\Phi(2c)P^3+\Phi(2c)P-\Phi(c).
\]
Adding the literal source polynomial proves
\[
f(N)=A(P^4-P^3+P-1)=A(P^2-1)(P^2-P+1)
=11T(P-1)(P^3+1).
\]
Source width \(4p+a\), target width \(4p+a+1\); this is one genuine growth, old minus rank 2p and new plus rank 3p. The source starts in 1..4 and ends in 6..9. The target is nonpalindromic: for a>1 it ends in zero, and for a=1 it has first/last digits 1/9. These are actual positive integers, not virtual folded states.

For p>=2, \(H=11(P-1)(P^3+1)\) is a pair of identical disjoint blocks of length \(p+2\) at spacing 3p; \(R(11(P-1))=99(P-1)\). Hence \(R(H)=9H\), with ordinary reversal. One additional exact clock gives
\[
f(TH)=11(T+9)(P-1)(P^3+1).
\]
This endpoint is nonpalindromic too: a=1 ends zero; a=2 starts 2 and ends 1; a>=3 starts 11 and ends 01. For the latter, \(C=11T+99\) and the units of \(C(P-1)\) are 01; its initial two digits are 11 since \(T\le P/10\) and \(p\ge3\).

## Disjoint extension

Let \(R_0=10^r\) with \(r\ge2p+a\). Then \(D=c(P-1)^2<R_0\), so the original reversal of \((R_0-1)D\) is \((R_0-1)\Phi(D)\). Reversing the blocks of \(D-1\), namely \([c-1,P-2c,c-1]\), yields
\[
\Phi(D)=\Phi(c)P^2-\Phi(2c)P+\Phi(c).
\]
Therefore
\[
f(c(R_0-1)(P-1)^2)=A(R_0-1)(P^2-P+1).
\]
Both endpoints are nonpalindromic by the same start/end test. If r is an even multiple of p, the target additionally has plus factor \(P^3+1\), since \(R_0-1=(P-1)(P+1)\sum_{j=0}^{r/(2p)-1}P^{2j}\). This is a literal factor change, not an iteration claim.

## Signed-block oracle (separate identity)

Let \(Q(X)=\sum_{i=0}^d q_iX^i\) have integer coefficients, \(q_d>0\), and nonzero constant term. Assume each nonzero \(|q_i|c\) is a palindrome of width a, has nonzero units, fits strictly below P, and remains of width a after subtracting one. Set \(b_{-1}=b_d=0\); for i<d set \(b_i=1\) if \(q_i<0\), zero if \(q_i>0\), and inherit \(b_{i-1}\) on zero. These are the actual signed normalizing borrow bits. The padded blocks of \(cQ(P)\) are \(q_ic-b_{i-1}+Pb_i\) (the high block has no padding). An intermediate padded reversal is
\[
R_p(q_ic-b_{i-1}+Pb_i)=
q_ic P/10^a+b_i P+(b_i-b_{i-1})P/10-b_i.
\]
This follows separately for positive coefficients (subtracting one changes the reversed leading digit), negative coefficients (decimal complement), and zero blocks. Reversing the high block is \(q_dc-b_{d-1}10^{a-1}\).
Put \(B^*(P)=\sum_{i<d}b_iP^{d-1-i}\), \(Q^*(P)=\sum_i q_iP^{d-i}\). Summation telescopes exactly:
\[
R(cQ(P))=cQ^*(P)+11T(P-1)B^*(P).
\]
For anti-reciprocal Q, \(Q^*=-Q\), so \(f(cQ(P))=11T(P-1)B^*(P)\). Thus same signed coefficient positions/signs with different admissible amplitudes, but same true high width, give exact common-next identities. This is arithmetic, not a claim of all-time closure or safety for every Q.

## Scope

All identities evaluate the original integer reverse-add. The overlapping bridge and the disjoint extension are finite safe edges, with arbitrary p/a/c as stated. We have **not** shown a reciprocal rank-increasing safe-component loop, and no Lychrel existence conclusion follows.
