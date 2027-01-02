# Complete adaptive valuation gates and irreversible borrow locking

2027-01-01. Exact paper proof, independent Python checks. Lean arithmetic draft is uncompiled. No infinite seed is asserted. This strengthens README sections 2 and 3; in particular neither a strict new-cap bound nor nonzero middle packets are needed for gate necessity.

Keep the definitions in README. Permit nonmonotone shifts 0<=k_j<=K, k_0=0,k_d=K, k_j+k_(d-j)=K, provided the new positions are still separated by gaps larger than the actual new cap width. Allow K=a, m=0, M=1, with R_0(0)=0. For any physically admissible reblock, the new cap has a'=a+g-K, where g in {0,1} is the actual width increment and a'>=1. Its signed coefficients have magnitude at most P'=10^a'=10^g M, including equality cases.

## 1. Borrow-pair locking is irreversible

Set s_(d+1)=0. The defining symmetry gives s_(d-j)=s_(j+1) for 0<=j<=d. Therefore
 u_j=t_j+R_a(t_(d-j))+s_j-P s_(j+1).
Let v_j=u_j/10^k_j be integers, and define the fresh ordinary borrow recursively by e'_0=0 and e'_(j+1)=1 iff v_j-e'_j<0.

If s_(j+1)=0, then u_j>=0; equality forces s_j=0. If s_(j+1)=2, then u_j<=0; equality forces s_j=2 (since both padded residues are at most P-1). By induction on j:
  s_j=0 implies e'_j=0;
  s_j=2 implies e'_j=1.
For the first implication, a positive v_(j-1) resets the borrow to zero; a zero v_(j-1) has s_(j-1)=0 and the induction hypothesis gives the same. For the second, a negative predecessor forces borrow one; a zero has s_(j-1)=2 and inherits borrow one. Base e'_0=s_0=0.

In particular a mirrored pair (e_j,e_(d-j+1)) which has agreed at any clock agrees with the *same value* at every later clock in this separated class, regardless of shifts or calendar. Opposite pairs may swap orientation or lock; they cannot unlock. The number of opposite pairs is nonincreasing. At fixed degree the entire s word therefore stabilizes after finitely many changes even for a nonperiodic clock calendar.

There is an all-time necessary outer guard in every bounded-cap infinite separated trajectory. If the outer pair agrees (s_1=s_d=0 or 2), it remains locked. Then c_0 and its reflection contribution q_0 have the same weak sign and q_0 is strictly nonzero. In the zero case e_1=e_d=0, q_0=R_a(t_d)>0; in the one case e_1=e_d=1, q_0=R_a(t_d)-P<0. The constant position never shifts, so |c_0| increases by at least one each ordinary clock. Uniformly bounded caps make this impossible. Thus all clocks of any such infinite family necessarily have s_d=1, which by README section 1 excludes palindromes exactly. More generally locked pairs force strict signed drift of each preceding packet whenever its reflected coefficient is nonzero; in bounded caps each such packet needs unbounded cumulative exponent shifts if it experiences infinitely many strict increments.

## 2. Exact reflected valuation defect

For j and i=d-j, use the window split from README. Let Q_j=10^k_j and suppose all Q_j divide u_j. Write
 L_j+R_k_j(H_i)+s_j=lambda_j Q_j,
 eta_j=H_i+R_k_j(L_j)-(Q_j-1)s_j.
Then lambda_j lies in {0,1,2}; the complete ungated formula is
 v_i=W_i+R_m(W_j)+lambda_i-M s_j+M eta_j.       (D)
The gate holds iff lambda_j=s_j, in which case eta_j=0. For k_j=0 the gate is automatic. For s_j=1 the gate is automatic. For k_j>0 there are only two possible exceptions:

* s_j=0, lambda_j=1: put x=L_j, y=R_k_j(H_i); x+y=Q_j with 0<x<Q_j. Let r=k_j-1-v10(x). Then eta_j=11*10^r-1 >=10.
* s_j=2, lambda_j=1: x+y=Q_j-2, with 0<=x<=Q_j-2. Put r=k_j-1-v10(x+1). Then eta_j=1-11*10^r <=-10.

Proof of the exact defect: for any 0<z<Q=10^k, if t=v10(z), decrementing z changes its last t zeros to nines and reduces the next digit by one. Therefore
 R_k(z)-R_k(z-1)=10^(k-1-t)-9 sum_(l=0)^(t-1)10^(k-1-l)
                =11*10^(k-1-t)-Q.
When x+y=Q, y=(Q-1)-(x-1); when x+y=Q-2, y=(Q-1)-(x+1). Padded reversal preserves the digitwise complement in Q-1. Substitution gives the two defect formulas. Identity (D) follows directly from the three-window expansion, with high coefficient H_i+R(L_j)-Q_j s_j=eta_j-s_j.

## 3. Physical necessity of every gate, including boundary coefficients

Assume the result of reblocking has a valid signed normalization at its true width a'=m+g>=1, with 0<=g<=1. In particular |v_i|<=P'<=10M.

If s_j=0 and lambda_j=1, (D) gives v_i>=10M. Equality is the only possible physical case, requiring g=1, eta_j=10, W_i=W_j=0, lambda_i=0. Thus s_i=0. But normalization at P'=10M allows v_i=P' only if e'_i=1 (and e'_(i+1)=0). Section 1 forces e'_i=0 because s_i=0. Contradiction.

If s_j=2 and lambda_j=1, (D) gives v_i<=-10M. Equality requires g=1, eta_j=-10, W_i=W_j=M-1, lambda_i=2, so s_i=2. Normalization at P'=10M allows v_i=-P' only if e'_i=0 (and e'_(i+1)=1). Section 1 forces e'_i=1. Contradiction.

Consequently every physical valuation reblock in this class necessarily satisfies every gate, even at true growth and with zero or boundary packets. Together with the sufficiency identity in README, this is an exact classification: complementary/zero/nine digit windows, crop update, and fresh normalization at actual cap width. No residue-only approximation is involved. It applies to nonuniform nonmonotone shift vectors as well as monotone ones. The original literal width and safety requirements remain.

## 4. Nonmonotone stock constraint

For cubic d=3, a unit gain K=1 permits shifts (0,0,1,1) or (0,1,0,1). The first grows the central gap by one; the second reduces that gap by one and grows both flank gaps by one. The lower central coefficient's strict drift requires infinitely many of the second kind if both central coefficients stay nonzero and caps remain bounded. A nondepleting central gap requires the count of second-kind shifts to exceed the count of first-kind shifts by at most the initial finite gap stock (minus the minimum required gap). Thus nonmonotone shifts avoid the simple unit-gain obstruction only via genuinely balanced spatial stock. This is a necessary condition, not a return construction.

The explicit cubic seed from README was followed through its actual admissible cap transitions, including nonmonotone choices. Three cap states were reached and no further reblock was possible before the separated representation failed. This is a failed candidate, not an exclusion of the whole class.

## 5. Independent evidence and scope

defect_check.py checks all 22,212 low-window defect sums for k=1..4, 13,648 literal whole-number adaptive transitions with possibly nonmonotone gains, 6,048 deliberately injected valuation defects, 4,990 valid fresh normalizations, and 2,478 zero-containing outputs. All 6,048 injected defects were rejected by physical cap normalization, in agreement with the theorem. It also checks irreversible locks before normalization. Local Python run passed. These checks are evidence for the stated finite identities, not for infinite avoidance.

Remaining gap: an actual closed cap orbit with the gates, allowed orientation changes at opposite pairs, a nondepleting physical gap stock, and indefinitely recurring multi-digit gains or balanced nonmonotone unit gains. No such cap orbit or finite Lychrel witness has been established. No scheduled task was created or changed.
