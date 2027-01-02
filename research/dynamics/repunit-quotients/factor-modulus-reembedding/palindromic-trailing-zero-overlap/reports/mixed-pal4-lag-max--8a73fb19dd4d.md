# Exact Pal4 larger predecessor and lag/max center roles for mixed Pal5 components

Two finite exact coalescent extensions of the independently verified mixed source
N_(j,t)=10·(54)^(2j+1) 99 (4499)^t (45)^(2j+1)
(MD aecac6037bceffbbe5b4c0a223b1d642f4861770, JS ec523ba2d08fe5fa9b136241eeda0fd0d89f3c30). No unbounded component or all-time claim.

## Literal Pal4 width+1 source
For j=2h+1,t=2k with h,k≥0, let
B=(43995600)^h 4399 5665 (98895665)^k 9934 (00659934)^h,
M=10^4 B.
B is an ordinary palindrome (outer blocks reflected, interior 5665 alternating with 9889 markers), length16h+8k+12. M width16h+8k+16=8j+4t+8, one greater than N. Its full raw sum is
[4,3] 9^(4j) [15] 14^(4t+2) [15] 9^(4j) [3,4].
Indeed the stride-four adjacent sum of literal B gives these columns, or integrate p_i=q_i−p_(i−4), producing B. In original normalized addition, low carry0 through prefix4,3 and all9 until15, then carry1 through14/15 and reflected9 until reflected3, which consumes carry; leading4 gives no overflow. Hence its literal first F image is
44 0^(4j) 6 5^(4t+3) 9^(4j) 34,
exactly literal N_(j,t) at age4, not just samefold. M nonpal by leading4 and units0. All intervening N states safe by mixed theorem, so safe unequal-age component relation f(M)=f⁴(N). No second return to Pal5 yet.

## Rank2 Pal5 lag/max sources linked to even/odd rank1 centers
For j≥1 set r=4(j+1), C=(5445)^(j+1). The two rank2 Pal5 sources supplied by adjacent homothety-rank roles:
L0=100 C (10^(r−3)+1) = (5445)^j 59895 (5445)^j 00,
H0=100 C (10^(r−2)+1) = (5445)^j 549945 (5445)^j 00.
Literal expressions follow immediately from overlapping copies by three/two columns; yes both quotient strings palindrome. The original reverse-add rows:
```
L1=55 0^(4j−1) 54944 9^(4j−1) 45
L2=10 9^(4j+2) 89 0^(4j+2)
L3=11 0^(4j) 9888 9^(4j) 01
L4=22 0^(4j) 8777 9^(4j) 12
H1=55 0^(4j) 5444 9^(4j) 45
H2=10 9^(4j+2) 89 0^(4j+3)
H3=11 0^(4j+1) 978 9^(4j+1) 01
H4=22 0^(4j+1) 857 9^(4j+1) 12
```
L widths 8j+7,8j+7,8j+8,8j+8,8j+8; H widths one greater at every listed age. Both actual calendar FGFF. L4 is exactly N_(j,0) at age3, literal equality.

Construct odd companion O0=10·(54)^(2j+1) 585 (45)^(2j+1) (replace even-source center99 by585, increases total width1). Its actual rows:
```
O1=600 0^(4j) 43 9^(4j) 995
O2=1199 9^(4j) 78 0^(4j) 001
O3=220 0^(4j) 857 9^(4j) 912
```
True widths 8j+8,8j+8,8j+9,8j+9, calendar FGF. O3=H4 exactly. This links each lag/max rank2 Pal5 component to the respective even center99 / odd center585 rank1 Pal5 source of same starting width, but does NOT connect the lag and max components to each other. Their missing p-shift is now an exact central replacement question. The j=0 lag exception has different chronology; not claimed (j≥1 only for these paired roles).

## Exact proof method and receipt
The dependency-free checker uses 8-digit block symbolic polynomials in X=10^(8h),Y=10^(8k) for the Pal4 link, and 4-digit blocks in J=10^(4j) (lag uses J=10^(4j−4) to avoid negative run lengths) for the center links. Represent scaled word values (10^blockLen−1)N. Appending fixed strings and repeated blocks gives exact polynomial updates as in the mixed relay. Reverse segment list and each repeated block to evaluate actual ordinary reversal. Coefficient identity for each listed row and each common successor proves literal arithmetic for ALL parameters, not interpolation. All rows have true widths from literal leading nonzero and displayed run lengths. All safe: trailingzero sources obvious; L1/H1 leading5 ends5 but second5 vs4, L2/H2 leading1 ends0, L3/H3 second1 vs0, L4/H4 second2 vs1; O1 leading6 ends5, O2 second1 vs0, O3 second2 vs1. Earlier N rows safe by verified mixed theorem.
Checker also literally verifies 256 Pal4 width+1 links (h,k0..15) and 35 lag/max role pairs (j1..35), true original reverse-add and nonpal states. No all-time claim.
