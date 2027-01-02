# Arbitrary replica rank: capacity rigidity, overflow exclusion, high-order defect pivot

2027-01-01. Exact paper proof, not Lean-accepted and not Lychrel existence. Original ordinary decimal reversal and addition throughout. Existing coalescence-record-clock-budget and numeric-delayed-skew-coalescence checkpoints and lean/P196/Foundations/LychrelDigitSums.lean were read at 61b10b30b1136d982e6e91a23eaa9ff921cefe14. This result treats arbitrary numbers of copies, arbitrary spacings, and arbitrary unequal-time macro lengths, not a fixed wrapping graph.

## 1. Actual dynamics
Let Q=10^t, t>=1, k>=2, P(k,t)=(Q^k-1)/(Q-1), T(B;k,t)=B P(k,t), 0<B<Q. If w is the true decimal width of B, the true width of T is W=(k-1)t+w. A digit of B at position i is copied at i+jt; reflection in W-1 sends it to (w-1-i)+(k-1-j)t. Thus R(T)=R(B)P(k,t), including trailing zeros and the actual center. Hence F(T)=F(B)P(k,t), a separated train again precisely while F(B)<Q. Palindromicity of T is equivalent to B=R(B).

## 2. Unique padded capacity
Theorem: if B P(k,t)=C P(l,u), with both positive separated block bounds, k,l>=2, then kt=lu. Furthermore the blocks are repetitions of a common padded gcd(t,u)-digit block.

Proof: if t=u, the width formula determines k=l and B=C. Assume t<u. If W<t+u, then l=2 and width(C)<t. Reduction modulo 10^t gives B=C. Comparing widths gives u=(k-1)t, k>=3. The smaller-period train has the entire positive second copy B*10^t below position u, contradicting the larger-period train's low u digits C=B. Hence W>=t+u.

Put N=kt, M=lu, A=(10^u-1)B, D=(10^t-1)C. A,D are positive and less than 10^(t+u), and N,M>=W>=t+u. Clearing denominators gives A(10^N-1)=D(10^M-1). If M>N, A>D and A-D=10^N(A-10^(M-N)D) is a positive multiple of 10^N, impossible. The reverse inequality is symmetric. Thus N=M and A=D. With g=gcd(t,u), Euclid's identity gcd(10^t-1,10^u-1)=10^g-1 and coprimality give B=J(10^t-1)/(10^g-1), C=J(10^u-1)/(10^g-1), 1<=J<=10^g-1. QED.

## 3. Overflow excludes every separated reembedding
Theorem: for all t>=1, k>=2, 0<=b<=Q-2, y=(Q+b)P(k,t) has no separated representation C P(l,u), l>=2. Every actual quotient overflow is included since F(B)<=2Q-2.

Proof: y=Q^k+(b+1)sum_{j=1}^{k-1}Q^j+b, with true width W=kt+1, all displayed lower base-Q blocks bounded by Q-1. Suppose y=C P(l,u). Set N=kt, M=lu>=W>N, u<=N. With A=(Q+b)(10^u-1), D=(Q-1)C, clearing denominators gives 0<A-D=10^N(A-10^(M-N)D). Thus A>=10^N+1. Since A<2*10^(t+u), u>=(k-1)t.

If k>=3, l=2, since otherwise W>=2u+1>kt+1. If u>(k-1)t, width(C)<=t and C=b by reduction modulo Q, but the low u digits contain the whole positive (b+1)Q, contradiction. If u=(k-1)t, the two halves must agree:
C=Q+b+1=b+(b+1)sum_{j=1}^{k-2}Q^j.
For k=3 this forces b Q=1; for k>=4 the right side is >=Q^2 and left <=2Q-1. Both impossible.

For k=2,u=t, width 2t+1 forces l=3, but blocks b and b+1 differ. For k=2,u>t, l=2 and C=b>0 by width and reduction modulo Q. Put j=u-t in [1,t]. Then b(10^j-1)=Q+1. With r=t mod j, 10^j-1 must divide 10^r+1, strictly between 0 and 10^j-1, impossible. QED.

Global consequence: every actual orbit segment staying separated, with completely arbitrary reembedding, has fixed padded capacity by section 2; its first quotient overflow exits the entire class by section 3. No full positive orbit stays in the class, since F(x)>x. An infinite positive-lag coalescence selector F^a(x)=F^b(z), a>b>=0, with both physical prefixes including common output separated, is impossible: all selected roots have one capacity, hence lie in one finite set. A repeated root forces equality between distinct times on its strictly increasing orbit by composing eventual equalities. This excludes unbounded macro lengths as well, but NOT selectors that leave the separated class and subsequently return.

## 4. Signed low-order perturbations
For N=kt<M=lu, assume B P(k,t)+E=C P(l,u)+H, E,H arbitrary signed integers, B,C positive separated blocks. Define K=(10^t-1)(10^u-1), A=(10^u-1)B, D=(10^t-1)C. Then 0<A,D<=K and
10^N(A-10^(M-N)D)=A-D+K(H-E).
The left side cannot vanish: if so A-D is a multiple of K with |A-D|<K, forcing A=D and H=E, then A=10^(M-N)D contradicts D>0. Thus
10^N <= |A-D+K(H-E)| < K(1+|H-E|).
In particular if |H-E|<10^d and t+u+d<=N, no unequal-capacity equality exists. A capacity-changing alias needs |H-E|>10^N/K-1. This is a whole-integer determinant bound, not an assertion about the carry behavior of arbitrary signed perturbations.

## 5. Actual next clock supplies a high-order defect
For y in section 3 let R_t be padded t-digit reversal and r=v_10(b+1), 0<=r<t. From the true width kt+1 and displayed base-Q digits,
R(y)=1+10 R_t(b+1)P(k,t)+10(R_t(b)-R_t(b+1))Q^(k-1).
Incrementing b changes exactly r final nines to zeros and increases the preceding digit by one, giving R_t(b+1)-R_t(b)=11*10^(t-r-1)-Q.
Therefore the next actual integer is
F(y)=(Q+b+10 R_t(b+1))P(k,t)+1+10 Q^k-11*10^(kt-r).
This genuine high-order signed defect is outside the small-error obstruction. It must be transported through nonuniform states in any renewed variable-capacity selector, rather than discarded by changing spacing. Arbitrary b need not be reachable from a real quotient; the known inverse decoder is required for that guard. No all-time safety or recurrent selector is claimed.

Independent Python diagnostics passed 7,749 separated states and 7,749 overflow integers (t=1..3, k=2..8), checking actual reversal, palindrome equivalence, every candidate separated representation, common primitive block, and the exact defect identity. This is only a regression; the proofs are all-parameter arithmetic. No Lean 4.19 or lean4checker executable was available locally. No certified Lean module was modified; no kernel receipt or existence verdict is claimed. No paid run or automation was created.
