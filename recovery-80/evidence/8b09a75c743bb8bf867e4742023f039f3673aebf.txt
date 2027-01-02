# Exact cross-family overlap: Pal5/Pal1 high-tail to odd a7

This packet records a finite safe connected-component edge between the verified high-tail Pal rank aliases and the verified a87-even / a7-odd family. It is a same-parameter catalog join, **not** a recursive parameter shift or an unbounded component.

Let s≥5, r=2s, g=s−4, a=r−3, A=a+1=r−2, X=10^A, R=10^r, C_s=11(10^s−1). Define the actual literal pal trailing-rank sources

X5 = 10^s · [5C_s 0^(g−1) 5C_s],
X1 = 10^s · [C_s 0^g rev(C_s)].

Here [···] denotes decimal concatenation, not multiplication. The bracketed numbers are palindromes: 5C_s=55(10^s−1)=54 9^(s−2)45 is pal, and the other word is explicitly reflected. Both sources are nonpalindromes by their trailing zeros. Write N=55·10^a(R−1). Since (10^s+1)(5C_s)=55(R−1), and a=s+g+1≥s+2, exact multiplication gives f(X5)=f(N). The verified FG doubling family gives f²(N)=2N. The general rank-s alias theorem in the preceding note (Δ=2) gives X1 samefold 2N. Explicitly, in the raw polynomial of 2N divide by 1+x^s; using r=2s yields the two reflected C_s blocks separated by g=s−4 zeros, with legal digits. Thus these are actual common-next edges.

## Exact first-overlap arithmetic

The known first image of X1 (also f(2N)) is
Y=(11X+99)(R−1).
The next coefficients of the same factor R−1 are exactly
(22X+88), (44X+66), (88X+22), (176X−66).

For the first four coefficient pairs (h,b)=(11,99),(22,88),(44,66),(88,22), C=hX+b has width r and C<R. Therefore C(R−1)=(C−1)R+(R−C) has two literal r-digit blocks. With both h and b two-digit (and b−1 two-digit), reversing these padded blocks gives

rev(C(R−1)) =
(R−1)[(100−rev2(b−1))X−rev2(h)],

where rev2 is two-digit padded reversal. For the four pairs this is exactly (R−1)(hX−h). Addition gives the displayed next coefficient and shows each input is nonpalindromic: its value exceeds its reverse by 110(R−1)>0. The first three of these additions preserve width 2r, and the fourth increases width by one. Together with X1→Y, the true calendar is F,F,F,F,G. X5→the same endpoint has calendar F,G,F,F,F,F,G; X5 width is 2r−1 and X1 width 2r.

At the final coefficient C'=176X−66, R<C'<2R. The actual first overlap is

n=(C'−2)R+(2R−C').

Its literal digits split exactly as
175 9^(r−4) 32 | 24 0^(r−4) 66,
where the first block has width r+1 and the second r. Its raw folded word is

[7,13,5] 9^(r−5) [13,5], center raw4.

It is odd width 2r+1, and nonpalindromic (leading1, units6).

## Exact catalog join and rank swaps

Take any positive nonpalindromic representative of the even folded state
[8,7] 9^(r−4) [11,10], no center.
The true first F gives [16,15] 9^(r−4) [3,2], no center; then actual G gives precisely the odd raw word and center4 above. The outgoing carry threshold at the old terminal and the newly created true center are included. The F source and its result can be chosen/verified nonpalindromic (the F has nonzero carry); the G result has leading1, units6. Therefore the two branches reach samefold nonpalindromic endpoints and share their next literal integer.

This connects X5/X1 to the existing a87-even / a7-odd family and hence its already verified d7/a17 ancestries. The raw X5 and X1 are the existing a5HTO-v0 / HTGE-v0 states; the arithmetic above identifies them without a new trajectory hypothesis.

If s is divisible by4 and s≥8, let j=(r−4)/4=(s−2)/2 be odd, j=2t+1. The independent exact a87 rank-swap gives
P_j=(8712)^j 873378 (2178)^j
and Q_t=(87120000)^t 8712002178 (00002178)^t, where powers denote block concatenation. These are literal palindromes, P_j=10001 Q_t, and 101 Q_t is literal pal (explicit repeated blocks87991200 and 00219978, central879912219978). Then 100P_j and 10000·101Q_t are both nonpalindromic trailing-zero sources of precisely the a87 folded row and have equal exact next 101·10001 Q_t. Thus the component contains pal representatives of trailing ranks s,2,4 (and the independent higher-rank divisor generalization).

The standalone checker verifies 28 representative s values and seven rank2/4 swaps, all actual literal clocks, widths, nonpalindromicity, exact first-overlap digits and common-next equality. The arbitrary-s proof is the formulas above. There is no second link returning to X5/X1 with shifted s or g, and no infinite-safe-orbit claim.