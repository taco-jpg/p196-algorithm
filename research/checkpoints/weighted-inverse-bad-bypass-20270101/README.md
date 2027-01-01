# Weighted inverse-cover: exact three-Bad bypass and rank purification

Agent 1037, 2027-01-01. Analytic draft; NOT a Lean-checked result or an existence proof. Distinct from strict GF compiler and bounded-root criterion (ceede47a79d315e040e775a8b9370c020f30eb01). No finite scan is used.

## 1. Rank purification (arbitrary clocks)
T is original numeric decimal reverse-add, ell true width, cost(n,k) counts actual palindrome visits at clocks 0,...,k-1. Suppose C_0,...,C_B are subsets of positive integers, some unbounded, and each sufficiently large target y in C_r has y=T^k(x), x in C_s, ell(x)<ell(y), s+cost(x,k)<=r. Width grows by at most one per clock.
Choose least unbounded rank r*. Lower ranks contain finitely many integers. If clocks bounded by K, all sufficiently long targets in C_r* have predecessors in the same rank, hence cost zero. For arbitrary clocks, either infinitely many targets have chosen lower-rank predecessors, in which case one fixed positive root x has arbitrarily long actual prefixes of cost <= B and hence a Lychrel suffix, or only finitely many do, leaving the same-rank strict-safe cover on all sufficiently large targets. Thus bounded-rank exception edges cannot be the asymptotic width-recharge mechanism. The unbounded-clock exceptional case is already a solution by the existing bounded-root co-Buchi theorem.

## 2. Symmetric raw uniqueness
At fixed width L, raw symmetric digit sums Q_i (0<=Q_i<=18) determine T(n) injectively as a raw word (not as a seed). If two symmetric profiles differ by D_i, with equal numerical evaluations, reduce modulo 10 to see D_0 is a multiple of 10. Symmetry gives D_(L-1)=D_0. The lower-column absolute contribution is at most 2(10^(L-1)-1), strictly less than 10*10^(L-1), so D_0=0. Remove matching boundary columns and divide by 10; induction proves equality. This covers trailing zeros in the source by using true padded reversal.

## 3. Growth palindrome exact carry description
Use LSD-first indices 0,...,m-1 for source width m; raw Q_i=Q_(m-1-i), carry c_0=0,c_m=1. Target width m+1 and digits d_i=Q_i+c_i-10c_(i+1), d_m=1. If target is a palindrome, Q_0=11 and c_1=1. Let Delta_i=sum_{j=1}^i(c_(m-j)-c_j). Subtract adjacent reflected output equations and telescope:
d_i=-9-9 Delta_(i-1)+c_(m-i)+10c_i for 1<=i<m.
Starting Delta_0=0 and 0<=d_i<=9 forces Delta_(i-1)=c_i-1, Delta_i=c_(m-i)-1, and c_(i+1)=c_(m-i), by induction. Therefore carry c is symmetric on positions 1,...,m, d_i=c_i+c_(i+1) with c_(m+1)=0, and Q_i=11c_(i+1). For odd source width the central raw coefficient must be even, so its corresponding carry is zero. Conversely every such symmetric binary mask, boundary carries 1 and admissible center, is realized by these raw coefficients and ordinary normalization. The known growth-palindrome characterization is included for self-contained derivation.

## 4. Complete same-growth palindrome fiber selector
For a growth palindrome p with these carries, consider a different growth output q of the same width and T(q)=T(p). By symmetric raw uniqueness on the output width, its digit differences a_i=q_i-p_i are antisymmetric. The two output heads are both 1, so a_0=a_m=0. Since p_i<=2, |a_i|<=2. Write b_i=c'_i-c_i for the true carry difference of the two additions (b_0=b_(m+1)=0). Symmetry of source coefficients implies
a_i+a_(i+1)=10(b_(m-i)-b_(i+1))+b_i-b_(m-1-i).
The left side has magnitude <=4, the last difference <=2, so b_(m-i)=b_(i+1). Then a_i=b_i-b_(i+1), inductively from the boundary. The alternate raw word is exactly Q'_i=2c_(i+1)+9c'_(i+1). Conversely any symmetric c' with c'_1=c'_m=1, even central coefficient if needed, and whenever c_j=0,c'_j=1 also c'_(j-1)=1, realizes such an alias. The latter rule is precisely the carry requirement on raw 9; symmetry requires the other neighbor too. Any nonzero alteration gives a nonpalindromic alias. Dropping any nonboundary mirrored original 1 pair works. If m even >=4 and all interior carries are zero, filling the whole interior works; odd m with only boundary carries 1 is rigid (central zero cannot be filled), as is m=2. This is a complete selector for this restricted fiber, not for arbitrary clocks.

## 5. Actual variable-time three-Bad bypass, every width
For a in {1,2,4}, choose a genuine width-m source x_a with raw Q_i^(a)=(9+2a)c_(i+1). Raw values 11,13,17 are <=18 and boundary raw is odd; choose digit pairs with positive leading digit. For even m no central restriction; for odd m the original central zero remains zero. Normalization yields the SAME true carry c at every column because ((9+2a)v+u)/10=v for binary u,v. Its growth output u_a has digits u_(a,i)=c_i+(2a-1)c_(i+1) including actual overflow digit 1. The paired output sums are 2a(c_i+c_(i+1)). Consequently T(u_a)=2a*p as exact integer equality. In particular x_1 -> p -> 2p -> 4p -> 8p (GFFF) and x_4 -> u_4 -> 8p (GF) are genuine coalescence. p,2p,4p are palindromes (digits <=2,4,8 respectively); 8p still has width m+1, since p <= (11/9)*10^m + O(1) (more simply leading 1 and all other digits <=2 imply p< (11/9)*10^m). x_4 is nonpal because outer sum 17 is odd; u_4 is nonpal because head 1 and last digit 7. If c contains adjacent 1s then p has a 2, so doubling 4p makes a carry. A same-width palindrome output of an actual addition requires all carries zero: reflected output difference c_i-c_j-10(c_(i+1)-c_(j+1))=0 forces both differences zero, then c_0=c_m=0 and both reflection symmetries force every carry zero. Hence 8p is nonpal.

Explicit mixed stock family: m=4k, k>=2, c=(1001)^k. Digit mass S(p)=2 sum c=4k, S(2p)=8k. S(8p)=8S(p)-9(k-1)=23k+9 because exactly k-1 adjacent 11 pairs generate carries in 8p. Thus even the safe target class has unbounded digit mass. For all k, width m+1 target 8p has a strictly shorter width-m predecessor via actual two safe clocks, bypassing three actual Bad visits. One can realize x_4 with digits (8,9) at each mirrored active pair, zeros elsewhere, without padded leading zeros. No arbitrary word or virtual center substituted.

## 6. Exact immediate reentry obstruction
For any F (no width growth) output, reflected digit differences are 0,+/-1,+/-9: they equal a difference of binary carries minus ten times another binary carry difference, bounded by 9. In particular even mirrored digit sums throughout imply actual palindrome. Thus a nongrowth predecessor cannot produce a safe same-width alias of a palindromic value; the preceding growth is essential.

For p above, let d_i=c_i+c_(i+1). In 8p, the multiplication carry out is 1 exactly if d_i=2; the next digit is e_i=8d_i+h_i-10h_(i+1). Its reflected raw sum is 0 when d_i=0, 16 or 17 when d_i=1, and 12,13,14 when d_i=2. In the mixed family d_i=2 occurs. Thus 8p cannot directly serve as another source with only raw {0,17}. This explicitly blocks the naive recursively closed rank language, and the shorter x_4 ancestry has not been supplied. A more complicated variable-time return with new stock symbols is needed; not established here.

## 7. Lean status
No Lean executable or elan toolchain is installed in this executor. The following *uncompiled local arithmetic source* is provided as a starting point only; it is not an original orbit bridge or an accepted endpoint.

```lean
import Lean
namespace Fusion196.WeightedInverseBypassDraft
set_option autoImplicit false
set_option warningAsError true

theorem scaledColumn (a u v : Nat)
    (ha : a = 1 ∨ a = 2 ∨ a = 4)
    (hu : u ≤ 1) (hv : v ≤ 1) :
    ((9 + 2*a)*v + u) / 10 = v ∧
    ((9 + 2*a)*v + u) % 10 = u + (2*a-1)*v := by
  rcases ha with h|h|h <;> subst a <;> omega

theorem mirroredPair (a u v : Nat)
    (ha : a = 1 ∨ a = 2 ∨ a = 4) :
    (u + (2*a-1)*v) + (v + (2*a-1)*u) = 2*a*(u+v) := by
  rcases ha with h|h|h <;> subst a <;> omega

#print axioms scaledColumn
#print axioms mirroredPair
end Fusion196.WeightedInverseBypassDraft
```

Strict original numeric formalization and kernel replay remain outstanding. No claim of existence or of a rank-closed bounded-root selector. Serotine checkpoint events 22434, 22435.
