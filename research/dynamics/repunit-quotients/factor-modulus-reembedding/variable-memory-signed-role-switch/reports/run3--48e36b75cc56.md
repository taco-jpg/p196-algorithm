# Run 3 — complete disjoint contact rank barrier and monotone physical overlap cap
2027-01-01. Analytic paper derivation, not Lean checked or all-time existence. Current issue #506 explicitly remains unresolved; Serotine through event 22622 has no accepted existence result, public OEIS A023108/MathWorld likewise list candidates. This extends run 2's deterministic quotient bridge rather than repeating the signed transfer construction.

## 1. All-stride no-safe-amplification theorem, including same-next aliases
Let Q=10^m, m>=1, 1<=K<Q, h=digits(K)<=m, n=(Q-1)(K+1). Canonical actual n is [K | Q-1-K] with block widths h,m. The physical reversal, stripping any leading zeros, satisfies
  T(n)=(Q-1)J, J=K+1+10^h-rev(K).
  n palindrome iff K+rev(K)=10^h-1.
Claim: if both n and T(n) are nonpalindromic, T(n) is divisible by neither 10^s-1 nor 10^s+1 for ANY s>m. This also precludes every higher signed-factor same-next alias y (T(y)=T(n)) irrespective of its true width, not merely literal gain.

Proof: if a factor M=10^s+eta divides T(n), its reduced modulus M/gcd(M,Q-1) divides J. Write d=s-m>0, g=gcd(m,s)<=d, P=10^g. For eta=-1 the gcd is P-1; for eta=+1 it is either 1 or P+1 (the latter iff m/g even and s/g odd). For completeness the minus case follows by Euclidean exponent reduction. In the plus case let a=m/g,b=s/g, gcd(a,b)=1. Modulo the common divisor P^a=1 and P^b=-1; if a odd this forces 2=0, impossible for an odd divisor other than 1. Otherwise a even, b odd, Bezout for a,b gives P=-1; conversely P+1 divides both.

The reduced modulus is >=(10^s-1)/(10^g-1)>=Q for minus, and >=(10^s+1)/(10^g+1)>=10Q/11 for plus (or larger if gcd=1). Since 0<J<2*10^h (K<=10^h-1, rev(K)>=1), h<m is excluded. At exact contact h=m, if d>g the reduced modulus exceeds 2Q. The plus case gcd=1 is also excluded. Thus only d=g divides m; let P=10^d, a=m/d so Q=P^a.

Use the following exact anti-digit conservation lemma (run 1 kernel, specialized): if anti-reflected integers u_i=-u_(m-1-i), |u_i|<=9, satisfy sum u_i10^i=sum y_i10^i, i=0..m on right, |y_i|<=2, then sum y_i=0. Prefix carry c_i=sum_(j<i)(u_j-y_j)10^j/10^i is integral by equality, c_0=0,c_m=y_m. Inductively |c_i|<=1, since numerator <=12 and divisible by 10. u_i=y_i+10c_(i+1)-c_i. Reflected addition forces c_(i+1)+c_(m-i)=0 because RHS magnitude <=6. Sum all equations using sum_(i=1)^m c_i=0 gives sum_(i=0)^m y_i=0. Also evaluation is injective on anti-reflected coefficient tapes in [-9,9]: subtract two equal-value tapes, use same carry argument with |u_i|<=18,y_i=0, |c_i|<=1. Then c_i=-c_(m-1-i), c_(i+1)=-c_(m-i), giving c_0=c_1=0 and c_i=c_(i+2), so all zero.

Minus target: J must be exactly (P^(a+1)-1)/(P-1)=Q+P^(a-1)+...+P+1 (positive, >Q, J<2Q). Hence K-rev(K)=P+...+P^(a-1). Anti-digit conservation implies a-1=0. Thus s=2m, K=rev(K), T(n)=Q^2-1 palindrome, contradicting safety.

Plus target: a even, reduced modulus L=(P^(a+1)+1)/(P+1)=Q-P^(a-1)+...-P+1 lies in (10Q/11,Q); J=L or 2L.
- J=L requires K-rev(K)=-P^(a-1)+P^(a-2)-...-P, coefficient sum -1, impossible by conservation.
- J=2L requires K-rev(K)=2L-Q-1. The explicit m-digit K0=L-1=P(Q-1)/(P+1) has alternating d-digit all-9/all-0 blocks, leading all-9 and trailing all-0, so K0+rev(K0)=Q-1. It realizes 2L-Q-1 exactly. Every coefficient of its digit-difference tape is +9 or -9. Injectivity forces the same anti-difference for K, and these saturated differences force K=K0. Then n is palindrome. Contradiction.

Alias consequence: since T is width-nondecreasing with growth <=1, y sharing next with n has true width <=m+h+1<=2m+1<2s. A positive factor y=(10^s+1)H at this width has H<10^s and disjoint equal blocks, so T(y) divisible by 10^s+1 (reversal of both repeated blocks). A negative factor y=(10^s-1)(K_y+1) at this width has K_y<10^s, since otherwise y>=10^(2s)-1. The same disjoint formula gives retention of 10^s-1, also for K_y=0 (palindrome). Thus either alias would imply forbidden literal divisibility of T(n). This includes cross-width aliases and every sign/exponent, not just +1.

Implication for run 2: after the zero-staircase birth the old factor has exponent m=r+k-1, quotient-minus-one width r+3. No safe larger factor can be obtained literally or via same-next alias before the quotient passes exact contact h=m. First possible overlap h=m+1 needs k-3 actual width growths from that row, unless a palindrome occurs. At contact if K=rev(K) the next is palindrome; if K<rev(K) remain disjoint; if K>rev(K) set D=K-rev(K)>0, and the actual next is (Q-1)(Q+D+1), width 2m+1. No all-time safety implied.

## 2. Physical first-overlap continuation, including true factor loss
Let m>=3 and 1<=D<Q. The exact next from Z=(Q-1)(Q+D+1) is
  T(Z)=11Q^2+(D-10-10 rev_m(D))Q-D+10 rev_m(D-1).
Here rev_m is padded m-digit reversal, used ONLY inside an exact canonical block identity, not as a changed iteration. Z=[1 | D-1 | Q-1-D] (widths 1,m,m), so actual reversal gives the formula directly.
If t=v10(D), then rev_m(D-1)-rev_m(D)=Q-11*10^(m-1-t), by changing the t trailing zeros to nines and decrementing the next digit. Reducing the displayed T(Z) modulo Q-1 gives 11(1-10^(m-t)).
Thus T(Z) retains Q-1 exactly iff t=0: t=1 gives 11(10^(m-1)-1) strictly between Q-1 and 2(Q-1), and t>=2 gives positive magnitude <Q-1. If retained, the exact quotient is
  T(Z)=(Q-1)[11Q+D-10 rev_m(D)].
The condition is physical, not an independent gauge choice: D-1 has a nonzero signed borrow iff t>0. For contact generated by the previous section D=K-rev(K) is divisible by 9, but that alone does not settle the units borrow (both possibilities have actual witnesses).

## 3. Multi-digit borrow-free overlap cap is monotonically growing
Now take 1<=a<Q, k=digits(a)<=m, p=10^k, a<=D<Q, K=aQ+D, n=(Q-1)(K+1). Canonical n=[a | D-a | Q-1-D] of widths k,m,m. Require physical subtraction D-a digitwise borrow-free, i.e. D_i>=a_i for every i<k. This is a restriction on genuine signed normalization, not a free choice of a gauge or a constant reflected payload. Let b=rev_k(a). Then rev_m(D-a)=rev_m(D)-10^(m-k)b. Direct canonical reversal gives
  T(n)=(Q-1)(K'+1),
  K'=(a+p)Q+D-p rev_m(D)-b.
Write L=D mod p, D0=floor(D/p), R0=rev_(m-k)(D0) (R0=0 when k=m). Since p rev_m(D)=Q rev_k(L)+p R0, the new cap and payload (a',D')=divmod(K',Q) satisfy
  a'=a+p-rev_k(L)+floor((D-b-p R0)/Q),
  D'=(D-b-p R0) mod Q.
The floor belongs to {-1,0}: D-b-p R0 <Q, and >-Q since b<=p-1, p R0<=Q-p and D>=0. Therefore a'>=a. Equality forces rev_k(L)=p-1 and floor=-1, i.e. L=p-1. But D' mod p=(D-b) mod p=p-1-b<p-1, since b>0. If the next same-width step also remains borrow-free, equality cannot recur. Consequently a cap of FIXED width k cannot persist indefinitely through this retained borrow-free sector: in at most 2(p-a) consecutive transitions it either grows to width k+1 or the sector fails (nonpalindromicity not automatic). For k=1 there is stronger stock decrement: D' mod10=(D mod10)-a with no wrap, so at most 9 retained one-digit-cap steps before exit/growth. This gives an exact progress potential for unbounded quotient cap growth while a rank is held, independent of the particular payload. It does not assume bounded quotient H, or guarantee a return to a larger rank.

## 4. Next constructive obligation
The zero-payload branch cannot renew via ANY safe disjoint alias, even at exact contact; it must enter real overlap. There the physical map above increases the quotient cap, rather than treating H as fixed. Seek a genuine controlled exit from a multi-digit overlap cap with a changed signed borrow tape, not simply the already-known all-one borrow-front family. Candidate approach: use the low-k residue update D' mod p=(D-rev(a)) mod p and cap increase as a joint resource; when subtraction ceases to be borrow-free, derive the exact full signed reciprocal correction and determine whether it can reembed at m+1 or a larger stride with a valid new cap and nonpalindrome witness. Need a regenerative inequality or concrete recurrence, not only the potential. An alternative is to exploit an alternating borrow tape at even m; do not mistake factor retention or cap monotonicity for all-time nonpalindromicity.

## Evidence
run3_check.py executed in Python 3 on 12 deliberately selected cases (three contact exception cases, three first-overlap cases, five physical multi-cap cases including a tie, one additional actual contact borrow loss). All assertions passed. SHA256 e7be2e1dac5358b492399254e6eab87446f1093ad6a9fd00fff6a3adf49f0872. Not a grid and not proof by sampling. No Lean executable available (command -v lean empty), no formal compilation/axiom audit, no existence claim. Uses actual original reversal throughout.
