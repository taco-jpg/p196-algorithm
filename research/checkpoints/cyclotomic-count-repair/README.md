# Cyclotomic count-increment repair with true carries

**Scope.** This is an actual finite safe common-future edge, not a proof of an unbounded component. The count parameter on one side is larger by one, but it changes the coefficient and introduces endpoint defects; the two sources have equal physical width. One side has a minus factor of rank 4k and the other has a rank-2k factor when m is even. It does not increase maximum supported rank. No multiplication or division of a known component edge is assumed to preserve a component.

For integers k≥2, m≥2 put Z=10^k, Y=Z³ and R_j(Y)=1+Y+⋯+Y^(j−1). Define
```
N=2(Z−1)(Z²+1)(Y+1)R_m(Y)
T=4(Z−1)(Z²+1)R_(m+1)(Y)
W=T+11Z²−8Y−3Y^m
F=11(Z−1)[(Z²+1)R_(m+1)(Y)−Z²].
```
Then f(N)=f(W)=F for the original decimal reversal f(n)=n+rev(n). N and W both have true width L=(3m+3)k+1; F has true width L+1. All three are positive and nonpalindromic. N=2(Z⁴−1)(Z²−Z+1)R_m, while W≡0 (mod Z²−1) if m even. 

The count-increment scalar gauge for D=2(Z−1)(Y+1), B=4(Z−1) is an actual same-next identity (CountIncrementGauge), but multiplication by Z²+1 does not preserve it. Rather f(T)-f(N)=11Z²(Z−1), due to a physical carry at the one-column overlap. The repair W changes the output by exactly this amount. In particular its formula is a genuine different source, not T itself.

## Original word proof

Let n=m−2. All lists below are low-to-high normalized base-Z blocks of width k, apart from the last cap (width 1 for N,W and width 2 for F). The lists contain (9+3n) full blocks and one cap.
```
N: [Z−2,1,Z−2,Z−3,3,Z−4] ++ [Z−1,3,Z−4]^n ++ [1,2,Z−2] ++ [1]
W: [Z−4,3,7,Z−8,3,Z−4] ++ [Z−1,3,Z−4]^n ++ [Z−4,3,Z−4] ++ [3]
F: [Z−11,10,0,Z−11,10,Z−11] ++ [Z−1,10,Z−11]^n ++ [Z−1,10,Z−11] ++ [10].
```
All blocks lie in [0,Z); both leading caps are genuine. For a low block A and reflected high block B, the exact decimal addition (because of the one-digit cap) is A+10 rev_k(B)+incoming = output+Z·outgoing. The first incoming is the source cap. For m=2 the exact carries, listed from the initial carry through the nine processed blocks, are
```
N: 1,9,2,2,7,3,8,8,1,9
W: 3,7,3,7,7,3,3,7,3,7.
```
The final low block carry joins the reflected initial block's remaining top decimal digit, giving cap10. For m≥3 consume the first mid block into the high suffix, allowing repetitions of the remaining mid blocks at carry10. For N, prefix carries 1,9,2,2,7,3,10; for W 3,7,3,7,7,3,10; the middle loop 10→7→3→10; N suffix 10→7→3→8→8→1→9 with final cap10; W suffix 10→7→3→3→7→3→7 with final cap10. The padded reversal identities of Z−a apply without width assumptions beyond k≥2 (formal specialization k≥3). Thus every loop is original addition with exact physical reversal, including true center. The Lean theorem uses the actual word operator and full leading-cap and block bounds; it avoids treating the relaxed block recurrence as sufficient.

Safety: the N/W units residues mod100 are 98/96, so their doubles have residues96/92, whereas their actual common next F has residue89. F has leading cap10, hence reversed residue1 mod100, not89. The width formula is explicit.

Rank of W: for n=2u, work modulo Z²−1. The fixed low prefix evaluates to (Z+6)+Z(2Z−9); each double mid period [Z−1,3,Z−4] twice has both even/odd sums 2(Z−1), hence residue0. The high suffix including cap has even sum2Z−8 and odd sum6. The total reduced polynomial is (3Z−2)+Z(2Z−3)=2(Z²−1), plus 2u(Z²−1), so W has the claimed factor.

The exact repair removes the low Z² pulse from the otherwise symmetric F0=11(Z−1)(Z²+1)R_(m+1). A recurrence would require a further actual component bridge from the repaired count role (or F) to an independently wider role compatible with N; merely restoring the omitted pulse arithmetically is not such a bridge. Consequently there is no all-time claim.

## Verification

The independent exact BigInt checker validates 357 cases (k=2..18,m=2..22), 419118 literal decimal columns, including 187 even-m rank instances and 21 k=2 instances. It checks the normalized block formulas, widths, all nonpalindromic endpoints, literal reverse-and-add and both rank factors. Original Lean is parameterized by k=r+3, so k=2 is covered by the analytic calculation and literal checker only, not by the current formal theorem. All theorem statements concern original arithmetic and original safe-component semantics.
