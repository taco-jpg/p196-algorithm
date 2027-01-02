# Palindrome-quotient cross-role finite relays

Let (f(n)=n+\operatorname{rev}(n)), and let (H(n)) be its first palindrome-hit time if finite. Equal full reflected column sums at the same true width imply equal next integers. Thus two nonpalindromic representatives with equal column sums have equal first-hit times (or both infinite). Here Pal(a) denotes a **nonpalindromic** integer of the form (10P), with (P) a positive palindrome starting in digit (a); the underlying (P) is not the orbit.

## Exact Pal8 to Pal4

For odd (r\ge9), put (m=(r-1)/2), with concatenations
```
P8 = 877 (27)^m 21412 (72)^m 778
P4 = 475986527 0^(r-6) 87169396178 0^(r-6) 725689574
```
Both are literal palindromes. The ordinary folded pairs of (10P8) are
`[8,15,14] 9^r [3,5]` with even width (2r+10). True steps FG produce `[8,10,1] 9^r [17,8]`, central raw sum2. The next 15 steps FGFGFGFGFFGFGFG give ordinary pairs
```
[4,11,12,14,17,14,11,7,9,7] 0^(r-7) [8,15,8,7,15,12]
```
with even width (2r+18), exactly the full folded raw word of (10P4).

The checker does this symbolically for every integer (r\ge11): represent full symmetric column sums as runs ((x,ar+b)). Normalize by the actual left-to-right base10 carry; after the first cell of a homogeneous run the carry is fixed, since (c=\lfloor(x+c)/10\rfloor). Add a genuine extra digit1 iff the final carry is1. The next raw row is the sum of normalized digits and their full reverse, implemented by merging affine run boundaries, increasing the common threshold whenever a residual must be positive. Every run-length comparison is valid beyond the reported threshold11. Actual palindrome avoidance at every step follows from the original digit-sum rule: on F there is a high raw column, on G the exceptional all-{0,11} with head11 pattern is absent. The terminal has head4 and a high raw column, hence next F is safe. The remaining odd parameter (r=9) is checked literally. The initial raw identity follows directly from the alternating adjacent sums of the displayed (P8), and the terminal identity from adjacent sums of (P4).

Consequently (f^{18}(10P8)=f(10P4)), with all previous rows safe. Hence (H(10P8)=17+H(10P4)) whenever finite.

## Exact Pal4 to Pal1

For (u\ge5), define
```
P4 = 475986527 0^u 87169396178 0^u 725689574
P1 = 1576237031131 0^(u-5) 1869074664709681 0^(u-5) 1311307326751
```
Five genuine clocks FFGGG from (10P4) yield
```
10577236041031 0^(u-5) 1968084663719581 0^(u-5) 1410317316760
```
whose full reflected raw word equals that of (10P1), including true central sum12. For (u\ge7), ordinary raw pairs are
```
[1,6,12,13,8,5,10,7,3,4,2,4,4,1] 0^(u-6) [1,9,14,15,9,7,11,10]
```
and the exceptional (u=5,6) checked literally. All rows nonpalindromic: the fixed caps visibly disagree with their reversal (at the third digit rather than the first on one row); the displayed target is a nonzero multiple of10, hence nonpalindromic. The all-parameter arithmetic is polynomial: a string (A0^{u+a}B0^{u+b}C) with fixed digit strings represents
[
 [A]10^{a+b+|B|+|C|}X^2+[B]10^{b+|C|}X+[C],\quad X=10^u.
]
Reverse by reversing and exchanging fixed strings and offsets. The checker compares polynomial coefficients of each actual sum with the next literal row; all zero exponents are nonnegative for (u\ge5), and all leading and trailing cap checks are literal. Equality of next integers and full folded words is also checked symbolically, with true width gain3. Thus (f^6(10P4)=f(10P1)), and (H(10P4)=5+H(10P1)) if finite.

## Consequence and limit

For odd (r\ge11), use (u=r-6) to compose: (H(10P8)=22+H(10P1)), and the latter representative has 11 more digits. These are genuine one-way coalescent relays, not an orbit returning to the original class. Zero stocks deplete. The natural next Pal1 FFFG has, for well-buffered zero stocks, ordinary prefix
`[1,5,7,6,5,9,12,6,9,12,13,13,8,3,10]`.
The unique recurrence (p_i=q_i-p_{i-1},p_{-1}=0) for a trailing-zero palindrome alias fails at index13 with (-1). Earlier FF Pal5 fails at index2 with (10). This is a direct alias obstruction, not an exclusion of other returns. Independent latent stock extensions behind the fixed prefix do not repair this immediate failure.

Run `node check.js`. Immutable checker blob 804ed9e988e2cfe4b96e51cf960f89470cf70c2d (original independently replayed version 069d006c11edaed3a83dc4e851549e5edd3ebee5, added explicit smallest odd case and initial raw equality).
