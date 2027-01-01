# Heterogeneous cyclotomic role transfer across a true growth clock

Status: exact four-clock arbitrary-word theorem by elementary block arithmetic, with independent Python integer replay. **No all-time renewal, finite Lychrel seed, or Lean acceptance claimed.** This is distinct from the native divisor-111 palindromic 6/7 island stock (blob dc66ff4ff4c523229c939a4ff7e9627ae14d95f8), which loses the divisor at its fourth step. Here literal divisor 111 is repeatedly lost and regained through different nonpalindromic 12-digit block species and synchronized compensating carries.

## Definitions and theorem

Q=10^12. R(x) reverses exactly twelve padded decimal digits for 0<=x<Q. T(n)=n+reverse10(n) with ordinary canonical decimal reversal (the original Lychrel196.step). A pair (a,b) represents left block a and right block R(b). For a list of m pairs (a_i,b_i) in exterior-to-interior order, the source is the base-Q word

a_0 ... a_(m-1) R(b_(m-1)) ... R(b_0).

The fixed outer pair is (156194078440,219142272173). Each packet type below contributes two consecutive pairs, in the displayed order, with arbitrary packet order:

| i | first pair (a,b) | second pair (a,b) |
|---|---|---|
|0|237930199681,97823056553|113588119900,261989508863|
|1|395584218910,27872005454|148908085152,293857127301|
|2|245920199960,49225138392|157516319023,253992947100|
|3|123701379891,360922374943|203896916661,247983718283|
|4|201471606181,248745693433|339349255140,101256117313|
|5|153189309003,190625927160|327950983851,9794299902|
|6|218591007341,127960622233|278998897752,258379158801|

The packet multiplicities may be any vector

v = (0,0,0,0,2,1,3) + h(2,8,2,15,3,0,1) + k(5,1,8,12,4,1,7),

where h,k are arbitrary nonnegative integers. Packet order is unrestricted, including arbitrary permutations across the mixed neutral groups. Thus m=1+2 sum(v), with unbounded independent h,k and genuinely different nonpal block species.

**Theorem.** For every such finite source, N_t=T^t(N_0), t=0,...,4, has true width 24m for t=0,1,2 and 24m+1 for t=3,4. All five states are nonpalindromic. Their exact residues are

| t | mod 3 | mod 37 | mod 101 |
|---|---:|---:|---:|
|0|0|0|37|
|1|0|13|0|
|2|0|0|79|
|3|0|10|0|
|4|0|0|45|

Also 11 divides N_t for all t>=1, hence the literal alternating multiplier roles on the four original clocks are 111 -> 3333 -> 111 -> 3333 -> 111, where 3333=3*11*101. At odd-index clocks 111 does not divide the actual integer; at even-index clocks 101 does not divide it.

## Exact physical carry proof

For every source pair, compute
p=a+b, q=R(a)+R(b),
u=p+R(q), v=q+R(p),
l=u+R(v), r=v+R(u).
Every listed row (including the cap) satisfies p,q,u,v<Q and Q<=l,r<2Q-1. These finite integer inequalities can be reproduced by the companion certificate. Since R is exact padded block reversal, the first addition has raw base-Q block sums p_i on the left and q_i in reverse order on the right. Every such sum is <Q, so the entering carry is zero in every block, beginning with the actual rightmost block and continuing through the true central seam. This proves the exact first output with blocks (p_i,q_i). The same argument gives the second output (u_i,v_i). The fixed cap gives actual leading digits 1,3,7 respectively; no padding is substituted for true width.

At the third addition, every raw base-Q sum lies in [Q,2Q-2]. For either entering carry 0 or 1 the outgoing carry is exactly 1. The actual rightmost input carry is zero, not one. Consequently the third output is precisely

1 | x_0 ... x_(m-1) y_(m-1) ... y_0,

where x_i=l_i+1-Q, y_i=r_i+1-Q for i>0, and y_0=r_0-Q. The left block x_0 receives one like every other block except the actual rightmost block. This proves the real central seam and all block carries, and exactly one new leading decimal digit. The cap values are x_0=372437283465, y_0=454491743183.

Write W for the 2m padded Q-blocks after that leading 1, and W^R for their padded reversal. Then N_3=Q^(2m)+W and reverse10(N_3)=10 W^R+1, so the fourth original step is exactly Q^(2m)+W+10 W^R+1. No additional carry hypothesis is needed for this numerical identity. Its true leading width is certified below.

## Compensating carry-debt residues

Q is 1 modulo each of 3,37,101, so any padded Q-block word is congruent to the sum of its blocks. For each ordinary pair its contributions at the five clocks are

a+R(b), p+q, u+v, x+y, x+y+10(R(x)+R(y)).

For the cap use its actual y_0 and add 1 at clock 3 and 2 at clock 4 (the true leading 1 and its reversed units 1). The cap gives the residue triples
(0,0,37),(0,13,0),(0,0,79),(0,25,44),(0,16,8).
Every two-pair packet contributes zero in all three coordinates at clocks 0,1,2, and zero mod3 at clocks 3,4. The remaining packet charges in the order (clock3 mod37, clock3 mod101, clock4 mod37, clock4 mod101) are:

0: (0,20,31,0)
1: (2,24,31,89)
2: (3,83,0,6)
3: (25,24,15,6)
4: (24,2,6,2)
5: (12,22,3,69)
6: (12,44,2,89)

Direct modular addition with the fixed prefix vector gives final cap+prefix charges (10,0,0,45). Each of the two independently chosen mixed compensation vectors has zero in all four coordinates. These are heterogeneous compensations, not repetitions of a single 6/7 island or its period-37 charge. This proves the residues for arbitrary multiplicities and arbitrary order, not only sampled sizes.

Every even-width source has T(n) divisible by 11 because 10=-1 mod11 and reversal changes sign at even width. For any width, reversal preserves zero residue mod11 (it multiplies by (-1)^(width-1)); therefore divisibility by 11 is absorbing, and is not itself a role that can be lost/regained. Divisibility by 3 is similarly absorbing. The variable factors 37 and 101 supply the actual role transfer above.

## Nonpalindromicity and true width at every clock

The source has head 1, units 2. At clock 1 the first twelve digits are 375336350613 and the reversal of its final twelve digits is 365337241614 (different); these are the same cap row p and R(q). At clock 2 head 7, units 6. At clock 3 head 1, units 3. At clock 4, the first thirteen digits of N_3 are 1372437283465; the first thirteen digits of reverse10(N_3) lie in [3813471944540,3813471944549]. Addition of the remaining suffix induces exactly zero or one carry into those thirteen positions, so the first thirteen digits of N_4 lie in [5185909228005,5185909228015]. This range neither overflows nor loses a digit and has head 5, whereas its units are 4. All claims use actual width and the actual center, including arbitrary packet orders.

## General carry-debt transition and unresolved renewal

For a length-L canonical digit polynomial A(z), let C(z)=sum_{i=0}^{L-1} c_(i+1) z^i for the actual carries of n+reverse10(n); g=c_L is the growth bit. The output digit polynomial is A(z)+z^(L-1) A(1/z)+(z-10)C(z), with the true extra digit when g=1. Reversing at the actual output width yields the exact identity

T^2(n)=(1+10^g)T(n)-99 D,

D=sum_{i=0}^{L-1} c_(i+1)10^(L+g-2-i),

with the zero terminal term omitted when g=0. (The universal mod99 recurrence is already present in the repository foundations; this is its physical carry-debt form.) After the absorbing 11 factor, write K=T(n)/11. Then T^2(n)/11=(1+10^g)K-9D. A role modulo a prime p coprime to 99 is genuinely regained at the next clock exactly when 99D=(1+10^g)T(n) modulo p; a same-next representative cannot substitute for this actual output condition.

The present construction proves arbitrary-word four-clock safety, not an all-time invariant. At N_4 the true width is odd and its head/tail 5/4 differ from the even-width source cap 1/2. Hence there is no direct reentry into this source class at the fourth clock. An additional variable-time map or new rank-changing packet family must close the physical orbit; switching to a coalescent surrogate without certifying the actual intermediate state is invalid. Congruence role alternation alone is not a sufficient palindrome exclusion.

## Verification

Independent Python integer replay (certificate.py) checks every literal block bound, all modular charges and the five actual clocks for six heterogeneous test words of widths 312,1800,2136,3624,3624,5112. The unbounded-in-space statement is the preceding arithmetic proof, not a finite-horizon existence claim. A local Lean 4.19 executable was not available; no compiled theorem or axiom audit is asserted. No scheduled tasks or paid computation were created.
