# Central palindrome factor with a binary-mask quotient

This is a finite arithmetic identity, not a regenerative Lychrel construction.

Write (Q=10^v), (v\ge6), (j\ge1), (m=2jv+4), (U=10^{2v+m+2}=10^6Q^{2j+2}), and (W=10^v(10^m-1)=Q(10^4Q^{2j}-1)).
Set
$
P=99(U+1)+9901W,
\quad D=99+10^4Q(Q-1)\sum_{r=0}^{j-1}Q^{2r}+99\cdot10^6 Q^{2j+1}.
$
Direct expansion gives (P=(Q+1)D). The normalized decimal words are
$
P=99\,0^{v-2}\,99\,00\,9^{2jv}\,00\,99\,0^{v-2}\,99,
$
$
D=99\,0^{v+2}(9^v0^v)^{j-1}9^v\,0^{v+2}\,99.
$
The second identity also follows by writing each (Q-1) term as a disjoint block of (v) nines at exponent (v+4+2rv). Both are literal palindromes. Both begin/end with a run of two nines, every nine-run has length at least two, and every zero-gap has length at least two.

## Actual finite common futures
More generally, let (M=9B) where (B) is a binary-digit palindrome starting and ending in 1. For (2\le k\le10), each one-run of length (\ell) becomes the disjoint block (k(10^\ell-1)) of width (\ell+1), with padded reversal ((11-k)(10^\ell-1)). The palindromic run layout and actual leading width give
$
\operatorname{rev}(kM)=(11-k)M,\qquad f(kM)=11M.
$
Gaps of at least one suffice for these blocks. The source is nonpalindromic since its leading/units digits are (k-1,10-k) for (k<10), and its units digit is zero for (k=10).
For (M=P,D) above, (11M) is also nonpalindromic (leading 1, units 9). Because every gap is at least two and every run length at least two, the disjoint (11(10^\ell-1)) blocks of width (\ell+2) have padded reversals (99(10^\ell-1)), so
$
f(11M)=110M.
$
This endpoint has trailing zero.

Thus each mask separately yields a finite safe common-future subgraph containing (2M,4M,10M,11M,110M). The two masks satisfy a rank-changing factor relation, but this does **not** prove their safe components meet.

## Shifted signed train
For (k=5,6) the actual source (QkD) has leading nonzero digit and trailing zeros, and
(f(QkD)=(kQ+11-k)D).
Expanding the central term gives
$
10^4\sum_{r<j}\big(kQ^{2r+3}+(11-2k)Q^{2r+2}-(11-k)Q^{2r+1}\big).
$
The coinciding odd exponents away from the ends have coefficient (10^4(2k-11)), opposite the even coefficient. This is an exact signed alternating pulse train, not a proven regenerative evolution. In particular the shifted endpoint need not be safe: for (j=1,k=6) it is the literal palindrome `594` + `0` repeated (v-3) + `49505` + `9` repeated (v-1) + `8` + `9` repeated (v-1) + `50594` + `0` repeated (v-3) + `495`. No safe-edge claim is made for that endpoint.

All assertions above concern literal decimal reversal, including padding only within a block before reversing the whole number at its actual width. No future palindrome avoidance is asserted.
