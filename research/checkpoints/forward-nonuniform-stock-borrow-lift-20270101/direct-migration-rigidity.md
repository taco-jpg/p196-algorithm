# Direct migration rigidity in the long-borrow regime

This strengthens README.md section 3, including even q. It is an all-parameter necessary-and-sufficient statement for a specified one-clock migration, not an existence proof.

Use the two-chamber assumptions and definitions of section 1: C=aY+c+1, Y=10^q, a has d digits, 1<=d<q, a<=c<Y, U=10^d. Suppose N+R(N)=L(P,q+s), P>=0, 2<=s<=q-2 and s>=d.

**Conclusion.** Necessarily C=a(Y+1)+U v, where a is palindromic, v is a nonzero padded palindrome of width q-d, z=v10(v)=s-d, and P=q-z-1. Conversely these conditions imply the exact migration, genuine growth, and safety as proved in README.md section 2.

Proof. Let M=(Y-1)/9, and let J be the q-digit cyclic rotation of (10^s-1)/9 by P-d modulo q. The borrow congruence gives 11(B-J)=0 mod M. For odd q, 11 is coprime to M and 0<=B,J<M, so B=J.

For even q, M=11K, K=(Y-1)/99=sum_{i=0}^{q/2-1}10^(2i). Then B-J=kK with |k|<=10. B and J are binary words; their signed digit difference has digits in {-1,0,1}. If k>0, reduction modulo 10 forces k in {1,9,10}; the negative possibilities are their negatives. Signed digit representations with digits {-1,0,1} are unique (the highest differing digit dominates all lower differences). For k=1, the difference is +1 on all even positions; for k=10, +1 on all odd positions; for k=9, -1 on even and +1 on odd positions, using 9*10^(2i)=10^(2i+1)-10^(2i). Negative k reverses the signs. Any nonzero possibility forces J to contain an entire parity class, or miss an entire parity class. A cyclic contiguous interval of length 2<=s<=q-2 can do neither: both it and its complement contain two adjacent positions. Thus k=0 and B=J also for even q.

Since B has zero top digit (b_0=b_q=0), this rotated interval is nonwrapping. Let j_0 be the first borrow index; its last index is j_0+s-1<=q-1. Necessarily j_0<=d because no new borrow can start above the digits of a. Put E=d+q-j_0-s. Then B=10^(q-j_0-s)(10^s-1)/9, and P=E mod q. Because s>=d, 0<=E<q. P>=0 and physical width growth at most one gives P+s<=q+d-1 (the target width is P+q+s+2). P>=E+q would give P+s>=2q+d-j_0>q+d-1, impossible. Therefore P=E.

The borrow correction is exactly 11*10^P(10^s-1). Cancelling it from the literal successor formula forces C_eff=11*10^(P+s)=11*10^(d-j_0)Y. But
C_eff=(a+U-R_d(u))Y + U(v-R_{q-d}(v)) + u+1-R_d(a).
Reduction modulo U and the bound -U<u+1-R_d(a)<U force u=R_d(a)-1. Now the difference v-R(v) has magnitude strictly below Y/U; reduction modulo Y forces v=R(v). Since the units of R_d(a) are the leading digit of a, subtracting one requires no borrow, so R_d(u)=a-10^(d-1). Thus a+U-R_d(u)=11*10^(d-1) and j_0=1.

The borrow run starts at the units and lasts at least d. Write a_i for the digits of a from low to high. Since u=R_d(a)-1, starting the borrow implies a_(d-1)<=a_0; for each 1<=i<d, continued borrow implies a_(d-1-i)<=a_i. For d>=2, i=d-1 gives the opposite endpoint inequality, and paired interior inequalities imply equality. For d=1 the palindrome condition is immediate. Therefore a=R_d(a), u=a-1. Also c>=a implies v>0. The borrow through the lower block and initial zeros of v is exactly of length d+v10(v), hence z=s-d and P=q-z-1 as asserted.

This eliminates nonpalindromic quotient coefficients as direct long-borrow replenishment sources within this chamber setting. The short-borrow regime, extreme s=1 or q-1, cross-rank aliases, and earlier/later paths remain outside the theorem. In particular no global return from L(P,q+s) has been demonstrated.
