# Cyclotomic three-block factor, exact carry correction, and rank-upgrade obstruction

This is an arithmetic checkpoint, not a Lean theorem or a proof that any decimal Lychrel exists. Write R for ordinary decimal reversal, R_p for reversal padded to p digits, F(n)=n+R(n), and phi(X)=X^2-X+1.

## Asymmetric triple block and flat continuation

Let Q=10^p, p>=1, Q/10<=A<Q. Define

    N_Q(A)=(A+1)phi(Q)-1+(Q^2-Q)/10.

Its actual literal blocks are A | Q-1-A+Q/10 | A-Q/10, the latter two padded to p digits. The true width is 3p. Reversal of the last block is R_p(A)-1 and reversal of the middle block is Q-R_p(A). Therefore R(N_Q(A))=R_p(A)phi(Q). In particular 10N_Q(A)=(10A+11)phi(Q)-11, and n cannot equal its reversal since phi(Q)>11. Exactly F(N_Q(A))=N_Q(A+R(A)). This is genuine continuation at the same rank whenever A+R(A)<Q. It does not imply closure after overlap.

For the first overflow branch S=A+R(A)=Q+T, 0<=T<Q/10, T units9, the next word is S | Q/10-1-T | 9Q/10+T (the last two p-digit padded blocks). It has width 3p+1, first digit1,last9, hence another true growth. Put Z=T+10R_p(T). Its next exact integer is
    (Q+Z+90)Q^2+(101Q/10-101-Z)Q+(9Q/10+Z+1).
This follows from reversal of each padded block, remembering the leading 1 in S: R_p(T+9Q/10)=R_p(T)+9, R_p(Q/10-1-T)=Q-10-R_p(T). Width is 3p+2 (Z>=9Q and Z<10.1Q); the final digit is zero and the first digit is1. All three rows are nonpalindromic.

## General retained rank, including true carry correction

Extend definition N_Q(A) arithmetically to A=aQ+T, where a is a positive j-digit integer, H=10^j, 1<=j<=p, D=T-Q/10-a >=0, U=D+a<Q-Q/10. Then the literal word is a | D+Q/10 | Q-1-D | U; the last three blocks have p padded digits and the full width is 3p+j. This follows by expanding the defining polynomial. Let v=R_p(U), r=R_p(D), b=R_j(a). In the genuine addition D+a=U let c_i denote the carry *out* of decimal column i (least significant i=0), c_{p-1}=0. Put W=sum_{i=0}^{p-2} c_i 10^(p-2-i). Each digit of W is 0/1 and W< Q/90. Reversing the normalized addition yields v-r=(Q/H)b-99W; the minus sign follows by telescoping reversed weights of c_{i-1}-10c_i.

Reversing the literal word with true width 3p+j gives
    R(N_Q(A))=H v Q^2+H(Q-1-r)Q+H(r+1)+b
              = [H(v+1)+b]phi(Q) - 99H(Q-1)W.
Consequently
    F(N_Q(A))=N_Q(A*)-99H(Q-1)W,
    A*=A+H(v+1)+b.
Every source with W=0 is nonpalindromic by the same mod-phi argument, and keeps this factor affine class at its next clock. Further safe continuation requires the next literal shape/guard; it is not proved indefinitely.

## Exact rank-migration equation

Suppose the actual next number equals N_{KQ}(B) with K=10^r,r>=1 and KQ/10<=B<KQ. Its width is 3(p+r). Since actual addition increases width by zero or one, j=3r (flat) or j=3r-1 (growth). Set C=10A*+11, C'=10B+11. Necessary exact equality:
    C phi(Q) - C' phi(KQ) = 990H(Q-1)W.                       (1)
The correction sign is positive on the right because the actual next equals N_Q(A*) minus the carry correction.

Modulo Q-1, C=phi(K)C'+k(Q-1). Substitute into (1) and divide Q-1:
    k phi(Q) = (K-1)(Q+K)C' + 990H W.
As phi(Q)=1 mod9, k=9h. Put e=(K-1)/9 and Psi=K^2+K+1. Then
    h phi(Q)=e(Q+K)C'+110H W.                                (2)
Modulo Q+K, write 110H W=t(Q+K)+h Psi for an integer t. Therefore
    e C'=h(Q-K-1)-t.                                         (3)
As K divides H and Q, h=Ks. After dividing the previous carry equation by K,
    110(H/K)W=t(Q/K+1)+s Psi.
Reducing modulo 10 gives t+s=0 mod10. Equation (3) gives e C'=-t mod10, but e=C'=1 mod10. Hence s=1 mod10.

## No adjacent one-clock rank promotion (all Q>=10^4)

K=10, H=100 or 1000, C' lies in [10Q+11,100Q+1]. Equation (2) gives 10<h<101: lower bound follows by comparison with 10phi(Q); upper uses W<Q/90, H<=1000, giving numerator <100Q^2+2224Q+10<101phi(Q) for Q>=10^4. But h=10s and s=1 mod10 imply h=10 mod100, impossible in this interval. This does not exclude delayed or same-next-alias rank promotions.

## No smaller macroscopic jump p>=4r+3

For every r>=1 with p>=4r+3, Q>=1000K^4, H=K^3 or K^3/10. Equation (2), C'<11KQ, e<K/9, phi(Q)>Q^2/2 and W<Q/90 give 0<h<5K^2 (bound 44K^2/9+22H/(9Q)). Thus 0<s<5K. Also h Psi<6K^4<Q, so t>=0; from its equation t<2H. Since Q/K divisible 10H/K, b=(t+s Psi)/(10H/K) is an integer and
    11 W=t X+b, X=Q/(10H).
Bounds give 0<b<8K and X>=100K, hence b<X/10. Split W=W_hi X+W_lo (high j carry digits, lower p-j-1). Every carry above the j-digit addend a propagates only if D has digit9 and previous carry1. Thus W_lo is either zero or a leading run of 1's followed by zeros. In the latter case X/10<=W_lo< X/9, so 11W_lo mod X is at least X/10. But 11W mod X=b<X/10. Contradiction. In the zero case b=0 also contradicts positivity. This excludes a literal one-step jump to the disjoint asymmetric class at every r with p>=4r+3. It says nothing about jumps outside these geometries.

## Additional aligned rank boundaries (r>=2)

K>=100. For p=3r or 3r+1 and j=3r or 3r-1, equation (2) gives e<s<=10e. To see the upper bound, subtract 10e from s=h/K and bound the difference by
    2e[10K(K+1)+1]/(KQ)+22H/(9KQ)
    <44/(9K)<1,
using Q>=K^3,H<=Q. Lower bound is immediate from C'>KQ. Write W=u K^2+v K+w. The three blocks u,v,w have digits 0/1, each <=e, and u<K/90 when p=3r. Always s=1 mod10 as above.

* p=3r+1,j=3r: the condition 110K^2 W=t(10K^2+1)+s Psi gives s Psi+11W divisible by 10K^2+1. Writing the positive quotient as a0, expanding coefficients yields
      s+11w-a0=k0 K, s+11v+k0=l0 K, s+11u+l0=10a0,
  where 0<=k0<=2 and l0=1 or2 (from s<=10e, u,v,w<=e, a0<K/3). Elimination modulo11 yields (9l0-10k0)K-9k0-l0=0 mod11. For odd r this becomes k0+l0=0 mod11, impossible. For even r it forces k0=l0. Then s=l0 K-11v-l0 gives v units 8 or7, impossible.

* p=3r,j=3r: K^2+1 divides (s+110v)K+110(w-u). Its positive quotient a0 is <14. Writing k0=(110(w-u)-a0)/K gives s+110v+k0=a0 K, so a0=0 mod10 and a0=10; k0=9 mod10, with -1<=k0<=12 by the binary block bounds. Mod11 only odd r,k0=-1 fits a0=10. It would force v=(10K+1-s)/110, strictly between K/90 and K/10, impossible for a binary digit block (if its high digit is zero v<=K/90; otherwise v>=K/10).

* p=3r,j=3r-1: K^2+1 divides (s+11v)K+11(w-u). The quotient is a positive integer <3. Mod10 it equals w_units-u_units, so equals1. Then k0=(11(w-u)-1)/K is nonnegative (its lower bound is greater than -1), at most1. But s+11v+k0=K, impossible modulo10 as s=1 mod10 and v_units,k0 in {0,1}.

* p=3r+1,j=3r-1: 10K^2+1 divides 10s Psi+11W. Its positive quotient a0 yields
      10s+11w-a0=k0 K, 10s+11v+k0=l0 K, 10s+11u+l0=10a0.
  Here k0=0..13 and l0=1..13: use s<=10e and a0<2K, with a0~s (from the quotient, a0<2s+K/3<10s). Mod10 in the last two equations forces l0 in {9,10}, k0 in {0,9,10}. Elimination modulo11 yields (2-10K)k0-(2K+1)l0=0 mod11. If K=-1 mod11, k0+l0=0 mod11 has no solution in these sets. If K=1 mod11, k0=l0. Then 10s=l0 K-11v-l0. Since s=1 mod10 and K multiple100, 11v+l0=90 mod100. For l0=9 or10, v ends in 71 or80, impossible.

These are exact constraints on literal one-clock rank migration to N_{KQ}(B), not a negative theorem for general reverse-add or all rank migration. The unaligned macroscopic cases, different overlap shape, delayed recovery, same-next or unequal-time alias, actual recursive source remain open. No all-time invariant or finite seed is proved.
