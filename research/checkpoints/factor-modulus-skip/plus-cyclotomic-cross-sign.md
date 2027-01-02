# Actual plus-to-minus cyclotomic cross-sign join

Let k≥2 be even, X=10^k, Q=X^3. Take any k-digit padded payload A with A+R_k(A)=X−1 (for example A=10^(k/2)−1). Define

    V = (X−1)X² + AX + (X−1)
    n = (Q+1)V
    W = 2X³−X²+X−2
    n1 = (Q+1)W
    y = 11(X−1)(X²+1)(X³+1)
    N = 11(X⁴−1)(X−1)².

The original literal links are

    f(n)=n1
    f(n1)=y
    R(y)=9y, hence f(y)=10y
    f(N)=10y.

All four sources are nonpalindromes, and their respective actual widths are 6k, 6k+1, 6k+2, 6k+2. Thus n and the minus-rank-4k source N are in the same actual safe component, through a plus-rank-3k source with a nonconstant anti-palindromic payload. The initial source's paired quotient sums are 18^k 9^k 18^k. A secondary literal representative is 10P, where

    P = (X−1)(X²+1)(X³+1)
      = 9^k 0^k 9^(2k) 0^k 9^k

is a true decimal palindrome. Its actual next is y and 10P is nonpalindromic.

The proof uses original padded reversal and actual numeric block normalization, including width guards for each actual source. For example the exact base-X words (MSD-first, leading block of true width) are:

    n1: 1 | X−1 | 0 | X−1 | X−1 | 0 | X−2
    y:  10 | X−11 | 10 | X−1 | X−11 | 10 | X−11.

The canonical minus quotient minus one is

    11(X−1)²−1 = 10 | X−22 | 10.

The reversed padded block formulas prove the stated identities, not just agreement of outer heads. Independent exact decimal checks passed 210 anti-payload samples over k=2,4,6,8,10,14,30, including the full physical folded center.

Lean: [PlusCyclotomicCrossSign.lean](PlusCyclotomicCrossSign.lean), exact blob `a6497194a6840f774b0d5b82e9a57cb79ac894eb`. Independent strict Lean 4.19 and official kernel replay passed all thirteen printed endpoints with standard axioms. The explicit_component_family endpoint realizes one actual finite source at every even k.

**Limitation:** these are safe-component joins for each parameter separately. They do not connect different k in one unbounded component. In particular the returned plus-rank-3k quotient 11(X−1)(X²+1) overlaps by two digits, rather than regenerating the original disjoint plus family. No Lychrel seed or infinite recurrence is claimed.
