# Reachable controlled decorated-hole birth

This is an actual finite two-clock original-decimal family with a genuine ancestor, not an all-time proof.

Put Q=10^s (s>=2), K=Q²-1, T=10^L-1, L even, m=L/2. Choose folded hole positions p_i>=2, spaced by >=2s+3, with p_last+2s<=m-2. For odd i set q_i=p_i (low hole), even i q_i=L-2s-p_i (high hole). Set q_i*=L-2s-q_i and S=sum 10^q_i. Parameters t0,t1 are independently in 0..8.

Define
```
D=sum_i [10^(q_i*−1)+10^(q_i*+2s)
  +t0(10^(q_i−1)+10^(q_i*+2s))
  +t1(10^(q_i+2s)+10^(q_i*−1))].
N=2T−K S−D.
```

## Genuine G ancestor

N has true width L+1, outer digits 1,8 and interior nine digits except the length-2s zero holes and two decorated boundary pairs per hole. In the inverse physical fold for a G step, q0=18 exits to matched11. Clear target pair9,9 is realized by q18 at matched11 and q9 at matched00, retaining each cut. A low hole switches matched11->Opp10 on q=10+x (output low=x+1,high=x), traverses via q9 (output 0,9), then exits to matched00 via q=x (same boundary output). A high hole uses the reflected transitions matched00->Opp01 via q=x, traverses q9 (output9,0), exits matched11 via q=10+x; its boundary output is (x,x+1). At the two ends choose x=8-t0 and 8-t1 in physical order, reversed for high holes. Thus every stated alternating list gives an exact actual predecessor with true matched cut at the even center, center output digit9. Realize each q by high=min(9,q), low=q-high. The predecessor A is positive (leading9) and nonpalindromic (a hole has odd q9). N is nonpalindromic (outer 1,8), and F(A)=N exactly.

## Controlled birth

The second original step Y=F(N) has exact expression
```
Y/11=T−sum_i [
 (1+t1)Q²10^q_i + (1+t0)Q²10^q_i*
 +t0 10^(q_i−1) −(9−t1)10^(q_i*−1)].
```
Proof: the outer 2T reverses to 9T. Each zero hole K inside the nine blanket reverses to 10K at q* because true width is L+1. Boundary defects reflect as single-digit subtractions about axis L. For the basic t0=t1=0 defect pair, D+D* contributes (1+10Q²)(10^q+10^(q*−1)); the additional t0,t1 symmetric boundary corrections contribute eleven times their respective monomials. Combining yields the displayed expression. Untouched outer cap of Y has leading1 and LSD9, so nonpalindromic.

Choose a in {2,4,6,8}, b=10-a, t0=a−1,t1=b−1. The exact quotient is
```
Y/99=R_L−sum_i [
 b R_(2s+1)10^(q_i−1)+a R_(2s+1)10^(q_i*−1)+10^(q_i−1)],
R_j=(10^j−1)/9.
```
Normalize in the all-one baseline: each first block becomes a^(2s+1) followed (high side) by zero; its partner is low digit b+1 then b^(2s), then zero. The stated guards make the blocks disjoint. For one hole the quotient in low-to-high order is
```
1^x a^(y+1) 0 1^z (b+1) b^y 0 1^x,
x=p−1, y=2s, z=L−4s−2p−2.
```
This is a genuine actual ancestral birth of complementary long quotient blocks, not a proof that they renew.

## Simple decoration example

For t0=t1=0, Y=11[T−Q²(S+S*)]+99 sum 10^(q_i*−1). At s=2,L=28,p=6 the exact true original path is
```
9999999999899900000000999999
-> 19999989999899999990000999998
-> 109999890009899999889999999989.
```
All three nonpalindromic. The included literal replay programs check 35 simple and 140 controlled paths, all true original steps, true even antecedent center and safe endpoints, plus normalized quotient blocks in the controlled case. Both programs passed independent root replay. No recursive return or all-time safety proof yet.
