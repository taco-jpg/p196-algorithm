# Palindromic quotient overflow retains a genuine rank gain

**Status:** positive rank gain retained across the next actual F clock, for every odd positive payload length. The subsequent natural width event is an exact scoped non-return and pure-factor alias exclusion. No all-time decimal Lychrel proof is asserted.

This builds on the independently verified arbitrary palindromic-payload factor release (source checker blob bf9b8e9211d5edd7762a8f13e6efda2eebf8e29e), using a different, analytically forced overflow payload.

## Pal overflow of the new quotient payload

Let p>=1 be odd, P be the p-digit palindrome 747...747, and C=252...252 its digitwise nine-complement. Put W=10^p, m=p+5, X=10^m=10^5 W, Y=10X. Define the original literal source
\[
b=3X/10+23,\quad V=400W+100P+17,\quad B=b+V+1,\quad N=(X-1)(bX+B).
\]
Its true decimal width is 3m, leading/units digits 3/9. The exact known first reverse-add is a genuine G and produces
\[
N_1=(Y-1)Q,\qquad Q=\texttt{125}\mid C\mid\texttt{61}\mid\texttt{984}\mid P\mid\texttt{38}.
\]
The two blocks of Q each have length m. In the new rank Y regroup Q=b'Y+B'. Exact arithmetic gives b' as the decimal word `125|C|6`, B'=X+(984|P|38), and
\[
V'=B'-b'-1=1971\,10^{p+2}+10P''+1,\quad P''=11P+4(W+1).
\]
The ordinary symmetric coefficient word of P'' is **all 11**: adjacent digits of P sum11 and both endpoints 7+4 equal11. This is a true decimal overflow, normalizing exactly to the palindrome `1|2^p|1` of length p+2 (not the low-palette p+1 case). Consequently the literal normalized N1 is
```
125 | C | 61972 | 2^p | 118015 | C | 62,
```
from b', V', and Y-B' with their true widths. N1 has width3m+1, leading/units 1/2, so is nonpalindromic.

The reversed literal aligns the C payloads offset by one and center payload exactly. Because C alternates2/5, all interior overlapping pairs of C sum7. The exact symmetric raw full-column sum word is
```
[3,8] · 7^(p+2) · [1,17,8,3] · 4^p · [3,8,17,1] · 7^(p+2) · [8,3].
```
Normalizing from the actual units digit produces the exact next F (no added digit) and literal
```
N2 = 38 | 7^(p+2) | 2783 | 4^p | 3971 | 7^(p+2) | 83.
```
The distinct guards following the corresponding leading/trailing seven runs show nonpalindromicity even though the two outermost digit pairs match. This holds also for p=1.

**Actual rank+1 factor is retained:** set b2=`38|7^(p+2)`, B2=`28|2^(p+2)|17`. Direct arithmetic gives
\[
B_2-b_2-1=\texttt{2783}\mid4^p\mid\texttt{39},\quad
Y-B_2=\texttt{71}\mid7^{p+2}\mid\texttt{83}.
\]
Thus N2=(Y-1)(b2 Y+B2) exactly for every odd p>=1. It is not merely an alternate same-next representation. The factor Y-1 survives the actual reverse-add following its initial release/gain.

## Exact next natural width event

N2 has true width3(p+6)-2, two digits short of a full three-block source at rank Y. We follow only the next **two actual growth clocks**, not a chosen time horizon. For all odd p>=5, the exact symbolic literal run map is below. Exponents on digits are lengths, not values:
```
N2 : 38 7^(p+2) 2783 4^p 3971 7^(p+2) 83
F  : 77 5^(p+1) 44576 8^p 7844 5^(p+2) 66
G  : 144 1^p 099064 7^p 45990 1^(p+1) 43
F  : 485 2^p 198612 5^(p-1) 206980 2^p 584
F  : 970 4^p 288215 1^(p-2) 0423871 4^(p-1) 5168
G  : 18319 8^(p-1) 4665391 2^(p-3) 1936753 8^(p-1) 9247.
```
The algorithm aligns decimal runs from the two ends, with each length represented as an affine integer a p+b. Splitting uses the sign of an affine difference, verified at p=5 and its slope, so each branch is valid for every p>=5. For a constant raw digit sum segment the first outgoing carry stabilizes the state (sum<9 ->0, sum>9 ->1, sum=9 preserves carry), making the rest an exact constant run. This is original decimal arithmetic, not extrapolated sample trajectories. The p=1 and p=3 boundary cases are verified literally; both give the same FGFFG calendar and no palindrome; p=3 also gives the final generic formula with a zero-length 2 run.

All generic rows are nonpalindromic: except N2 and the third row after N2, endpoint digits already differ; N2 was established above, and the row beginning485 has after its matched 2^p outer run distinct mirrored guards (1 vs0). The event ends with leading/units 1/7, head raw8. Thus it cannot be same-folded with the original one-unit-carry generalized release source whose leading raw is 10+t (t>=1), independent of payload.

For generic p the exact event polynomial is
\[
9N_e=1648790000000000000W^3-380114790000000W^2-2569215000W+3223.
\]
For the candidate moduli 10^s W−1 with s=5,6,7, evaluation after multiplication by 10^(3s) gives a nonzero constant numerator. Removing all factors2 and5 yields respectively 58831839, 275319, 296227900089, smaller than the corresponding moduli for every p>=5. Hence none of X−1,Y−1,10Y−1 divides the actual event. The p=1,3 literal checks also exclude them.

## Stronger same-folded alias obstruction at the event

At the event group the 3(p+6) digits into exactly three rank-Y blocks A,B,C. For all odd p>=3 these are
```
A = 18319 | 8^(p-1) | 46
B = 65391 | 2^(p-3) | 1936
C = 753 | 8^(p-1) | 9247.
```
At p=1 the blocks are 1831946,6538836,7539247, with the same outer two residue-pair sums. Under any same-folded alias of this true width, mirrored residue-pair sums of the three blocks remain fixed.

For a factor Y−1 the ordinary per-residue digit coefficients (A+B+C) are in [0,27]. If a same-folded alias were divisible by Y−1, cyclic decimal carries c0=cm' in [0,3] normalize the residue sum to zero. Equivalently A+B+C=k(Y−1) gives c0=k and final carry k. For the first mirrored residue pair the fixed combined raw sum is33, so the exact carries must satisfy 33+c0+h1=10(c1+c0). Its left side lies33..39, not divisible by10. Thus no such alias exists.

For Y+1 use signed block weight A−B+C, whose per-residue coefficients lie[-9,18]. Divisibility would give negacyclic decimal carries c_m'=−c0, all in [-2,2] by the digit bounds (or by normalizing the signed multiple of Y+1). The first two mirrored sums are S0=9 and S1=13. The first pair forces
\[
\ell_1=1+c_0,\qquad h_1=1-c_0,\qquad -1\le c_0\le1.
\]
At the next mirrored pair, 13+\ell_1+h_2 lies in11..17, never divisible by10. Thus there is no same-folded literal alias into either Y−1 or Y+1 at this exact width event. No statement about later times, nonunit factors, other payloads or all decimal reverse-add orbits is implied.

The checker verifies the positive retention, symbolic arithmetic, true width event, literal small cases, coefficient polynomial and mirrored residue sums. The exact affine-run induction and residue arguments above are the all-parameter justification.
