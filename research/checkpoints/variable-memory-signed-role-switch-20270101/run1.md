# Run 1 — variable-overlap literal sign switch and short-spill obstruction
2027-01-01. Analytic paper derivation and actual integer checks; Lean draft is NOT compiled. The repository README and current issue search still report P196 unresolved. This is not a Lychrel existence proof.

## A. Anti-coefficient conservation kernel (all lengths)
Let d_i (0<=i<L) be integers in [-18,18], with d_i=-d_(L-1-i). If
  sum_i d_i 10^i = sum_(i=0)^L y_i 10^i, all y_i in [-2,2],
then sum_(i=0)^L y_i=0.
Indeed define signed carry a_i as the prefix sum of (d_j-y_j)10^j, j<i, divided by 10^i. These are integers by the equality (the remaining terms are multiples of 10^i), a_0=0, a_L=y_L, and d_i=y_i+10a_(i+1)-a_i. Inductively |a_i|<=2: the numerator for the next carry has absolute value <=22 and is divisible by 10. Adding reflected equations gives 10(a_(i+1)+a_(L-i))=a_i+a_(L-1-i)-y_i-y_(L-1-i), whose RHS has absolute value <=8. Hence outgoing carries are antisymmetric; sum_(i=1)^L a_i=0. Summing the original equations now gives sum_i y_i + a_L=0, the claimed result.

## B. Exact broad obstruction for literal plus -> plus stride increment
Use original T(n)=n+rev(n). Let R=10^r, n=(R+1)H with H of width r+k, k>=1. In normalization of (R+1)H, carries can start only in the overlap r..r+k-1. Suppose there are t>=0 consecutive spill carries past the overlap, then the carry stops; impose r-k-2t>=2. (This excludes spills reaching the effective middle; it does not bound k.) Put K=k+t, X=10^K, R0=10^(r-t), d=t+1. Let B be the decimal reversal of the K physical outgoing carry bits starting at r, padded to K digits. The nominal width 2r+k is actual since the carry stops. The exact previous recentered transfer gives
  T(n)=(R+1)S-99(R/10^d)B, S=T(H).
A literal new factor 10R+1 requires
  10^d S+11B=j(10R+1).
This is equivalent, not just necessary: multiply the factor congruence by 10^(d+1), use 10R=-1 modulo 10R+1, and cancel 9 (coprime to the target).
Set J0'=(j-11B)/10^d, an integer. Thus S=j R0+J0'. Since 0<S<2*10^(r+k) and 0<=B< X/9, 0<j<2X, -0.123X<J0'<0.2X. Here 0.123 is the exact rational 123/1000.

Write H=A R0+X M+D with A,D padded K-digit caps (A has nonzero high digit), M padded u=r-k-2t digits, u>=2. P0=10^u. Put j0=A+rev_K(D), J0=D+rev_K(A), m=M+rev_u(M). Since S=j0 R0+Xm+J0, m=delta P0+b, delta=j-j0, b=(J0'-J0)/X integral. The displayed bounds and 0<=J0<=2X-2 imply b in {-2,-1,0}. Since 0<=m<=2P0-2, the only possibilities are m=0, P0-2, P0-1, P0, 2P0-2.
The padded reflected sum cannot equal P0 or P0-2 when u>=2: for P0, the low raw sum is 0 or 10; 0 precludes final overflow and 10 forces the carry to remain through all interior zeros, contradicting the high zero. For P0-2, the low raw sum is 8 or 18; 18 precludes the required nongrowth, while 8 cannot start any carry across the intervening 9s and fails the high 9. Therefore m=delta(P0-1), delta in {0,1,2}. For delta=1, all reflected middle pairs sum to 9, so u is even; delta=2 requires M all 9s. In particular J0'=J0-delta X.
Let q_i=a_i+d_(K-1-i), where a,d are digits of caps A,D, so j0=val(q), J0=val(reverse(q)). The congruence becomes
  j0-10^d J0=11B-delta(10^(K+d)+1).
The left is an antisymmetric coefficient word of length K+d, |coefficients|<=18. On the right use binary digits b_i of B: coefficients b_i+b_(i-1), minus delta at the two positions 0,K+d, all in [-2,2]. Part A implies
  number of physical carry bits equal to 1 = delta <=2.
If t>=1, there are at least t+1 ones, so t=1 and delta=2. But then the effective middle is all 9s, including H digit k+t; the supposed terminating carry at position r+k+t instead continues. Contradiction. Hence t=0.
If delta=2 and t=0, the effective middle is all 9s and stopping requires the last overlap bit 0. In A's signed normalization, terminal a_L=-2, hence a_1=2 by antisymmetry. The right coefficient y_0=-2 (B ends 0), so q_0=18. Both the low digit of A and high digit of D are 9; the high digit of A is positive, forcing the last physical overlap carry 1, contradiction.
CONCLUSION: in this whole variable-overlap, short-spill sector, literal plus -> plus stride +1 forces t=0 and at most one actual carry. This excludes genuinely multi-carry same-sign renewal in the sector without any finite grid or bounded overlap. It does NOT exclude a long spill, rank jump other than +1, negative source, or general same-next reembedding.

## C. Constructive plus -> minus stride increment with growing overlap and arbitrary complement middle
Now choose even r,k with k>=4, r>=k+2, and 1<=p<=k/2-1. Define
  R=10^r, X=10^k, P=10^p, J=10^(k-p-1), A=X/10=P J,
  V=(P-1)(J-1)/9.
All cap lists below are LSD first. Let e_i=1 for 1<=i<=p, -1 for k-p<=i<=k-1, 0 otherwise. Define m_0=m_p=1, m_(k-1)=-2, all other m_i=0.
Choose cap digits a_0=8,a_(k-1)=6 and d_i=9+m_i-a_i. For each remaining reflected pair i<j=k-1-i set v=e_i-m_j, a_i=4+max(v,0), a_j=4+max(-v,0). These are valid digits: |v|<=2 and the resulting d_i lie within 0..9. The relation e_i+e_j=m_i+m_j ensures a_i+d_j=9+e_i everywhere (including the terminal pair). Let alpha=val(a), beta=val(d), take ANY padded middle M of r-k digits with reflected digit sums 9 (each pair freely split), and set
  H=alpha R+X M+beta, n=(R+1)H.
In multiplying by R+1 the overlap raw sums are 9+m_i: [10, 9/10..., 7]. Starting with incoming 0, the outgoing carry bits are exactly 1^(k-1)0. There is no spill and the width is exactly 2r+k. The reversed carry mask B=(X-10)/9.
The cap pair raw sums have value X-1-10V; their padded reverse has value X-1+V, because e_i=-e_(k-i) and e_0=0. The complement middle has M+rev_(r-k)(M)=10^(r-k)-1. Consequently
  S=T(H)=10(A-V)R+V-1,
  T(n)=(R+1)S-99(R/10)B
      =N=(10R-1)[(A-V)R-V+1].
This is an actual plus rank r -> minus rank r+1 with k-1 physical carries and an independently adjustable cap packet p. Both k and p may grow, the quotient grows, and there is no fixed bound on the arbitrary complement middle. In particular the e_i payload is genuinely nonzero coefficientwise mod 9; it is not a -9Z correction to the all-9 cap.
The source factor is actually lost: mod R+1 the target N has residue 11(A-1), positive and smaller than R+1. The plus factor 10R+1 is absent too: 10N mod that factor equals 2(A+9V-10), positive and smaller than the modulus.

## D. True physical safety and exact next row; direct same-next return blocked
Write j=k-p-1>=p+1. Let W=rev_(k-1)(V-1), L=W-V. The following are literal padded decimal blocks, high to low, with total width 2r+k:
  N=[10(A-V)-1 | R-(A+9V-10) | V-1] (widths k,r,r).
The first block has digits 8^(p-1) 9 0^(j-p) 1^(p-1) 0 9. The middle has r-k leading 9s then k digits representing 8A+P+J+9. The last is padded to r, ending in 8^p. These follow by writing V-1=( (P-1)/9 -1)J+(J-(P-1)/9-1). Its (k-1)-digit padded reversal W has string 8^p 9^(j-p) 0 1^(p-1). Thus
  90L=70A+20J-79P-20.
Source n has head 6 and units 2, so is nonpalindromic. N is nonpalindromic because its high prefix 8^(p-1)9 differs from reflected low prefix 8^p. The true N outer raw sum is 16 or17; next row grows, head 1, units 6 or7, hence safe.
Using the three exact block reversals gives
  Z=T(N)=z2 R^2+z1 R+z0,
  z2=10(A+L), z1=7A+2(P+J)+18, z0=-L-A/10-2.
In particular
  100Z mod (10R-1) = z2+10z1+100z0 = 99P,
  100Z mod (10R+1) = z2-10z1+100z0 = -140A-40J+59P-360
(where equalities denote congruent representatives, not necessarily least nonnegative residues).
The minus rank r+1 is lost in the very next clock, since 0<99P<10R-1.
Even a same-next representative y of N at PLUS rank r+1 is impossible, uniformly in k,p:
* Z has width w+1 (w=2r+k), head1, units6/7. Any y with T(y)=Z must have width w, because an F addition at width w+1 has leading digit equal to its units or units+1.
* At a fixed true width, symmetric raw pair-sum words q in [0,18] are uniquely determined by their value. For the difference d of two such words, signed prefix carries as in A have endpoints zero and |a_i|<=2. Since d is symmetric, 10(a_(i+1)-a_(w-i))=a_i-a_(w-1-i), so both outgoing and incoming carries are symmetric on their respective indices. This gives a_0=a_1=0 and a_i=a_(i+2), hence all d_i=0.
* In N, the reflected pair at low index r has sum 17 (middle low digit 9 plus reflected digit 8), and q_0>=16. Therefore y has leading digit >=7. If y=(10R+1)G, the nominal product width must be w (any overflow would start 1). G has width r+k-1 and overlap k-2. A spill past that overlap would create a zero at index r+k-1, reflected to r, contradicting pair sum 17. Thus the physical outgoing carry mask B' is binary of width k-2 without spill.
* Recentered transfer gives 100T(y) congruent to 990B' mod 10R+1. But the actual representative for 100Z is -140A-40J+59P-360. Its difference from 990B' is strictly negative and absolute value <156A<10R+1, since B'<A/90, J<=A/10, P<=A/100, A>=1000. Impossible.
So neither literal minus retention nor a plus-rank r+1 same-next repair yields renewal for this family. No claim excludes all higher/lower ranks, unequal clocks, or alternative carry grammars.

## E. Exact evidence and continuation
The companion run1_check.py was actually executed on original integer reversal at four selected symbolic parameter instances (not a grid), including k=80 with 79 overlap carries and arbitrary middle digits. All checks passed. The paper proof is not a Lean-certified result. Lean 4.19.0 and lake were absent; a network attempt to retrieve Lean failed DNS resolution. Companion Run1Arithmetic.lean.txt is a deliberately uncompiled Std-only draft for the carry and congruence kernels, not a proof of the full digit construction.

The constructive family closes a prior gap (actual many-carry literal mixed-sign step with variable overlap, not merely modular rank). It does NOT close all-time renewal. In the next research step, work on a genuine negative-source -> positive-target transfer with signed borrow fronts, or allow long spill reaching the effective center (r-k-2t<=1). In particular seek a multi-clock return from the explicit quadratic Z with new signed cap packet e and changed boundary residual; a return must enforce actual finite terminal carries and a safe prefix, not merely polynomial residue divisibility. The entire short-spill same-sign +1 sector above can now be eliminated. No larger finite grids.
