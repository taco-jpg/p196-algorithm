# Adaptive signed multi-packet reblocking, arbitrary degree and spacing

2027-01-01. **Exact paper algebra; independent literal checker; Lean draft not kernel-checked. OPEN: no Lychrel seed or recurrent cap orbit is established.** Distinct from fixed degree-two sign-switch calendars. Read main README and searched "separated degree" and "anti-palindromic borrow"; direct issue #962 was unavailable (404). The following is an arbitrary-degree, nonuniform-exponent development from the supplied degree-two update, not a claim of exhaustive repository novelty.

## 1. Exact original reversal

Let d>=3, a>=1, P=10^a, and 0=p_0<...<p_d=D with p_j+p_(d-j)=D and gaps g_j=p_(j+1)-p_j>a. Choose e_0=e_(d+1)=0, e_j in {0,1}, and 0<=t_j<P, with P/10<=t_d<P. Define signed c_j=t_j+e_j-P e_(j+1) and N=sum c_j 10^p_j.

Actual canonical decimal blocks, from low to high, are B_j=t_j+(10^g_j-P)e_(j+1) for j<d, followed by t_d. Indeed c_j=B_j+e_j-10^g_j e_(j+1), and all borrow terms telescope. Thus N>0 has exactly D+a digits. This includes the true center, whether it falls in a packet or its intervening gap; the entire decimal word is accounted for.

Let R_a be decimal reversal padded to a digits. Because the upper g_j-a digits of B_j are all e_(j+1)*9,
P R_g_j(B_j)=10^g_j (R_a(t_j)+e_(j+1))-P e_(j+1).
Reflect the canonical blocks in the actual length D+a, then regroup by the symmetric positions. The literal decimal reversal (with leading zeros dropped if applicable) is
 R(N)=sum_j q_j 10^p_j,
 q_j=R_a(t_(d-j))+e_(d-j+1)-P e_(d-j).
The original reverse-add update is
 u_j=c_j+q_j=t_j+R_a(t_(d-j))+s_j-P s_(d-j),
 s_j=e_j+e_(d-j+1) in {0,1,2}.
This is an identity for every permitted gap, not an empirical extrapolation.

All c and q are in [-P,P]. Since each gap has base at least 10P>2P, the lowest nonzero difference cannot be canceled by higher terms (or is the sole highest term). Consequently palindrome iff c_j=q_j for all j. In particular s_d=e_d+e_1=1 excludes a palindrome: if e_1=0 then c_0>=0 and q_0<0; if e_1=1 then c_0<0 and q_0>=0. This remains valid for zero units digits. Other sign patterns can be tested by the exact coefficient equality, not a heuristic.

## 2. Adaptive crop with independently shifted packet positions

Choose a nondecreasing integer increment vector 0=k_0<=...<=k_d=K<a, with k_j+k_(d-j)=K. Set m=a-K, M=10^m, Q_j=10^k_j. Each t_j has a unique split
 t_j=(H_j M+W_j)Q_j+L_j,
 0<=H_j<Q_(d-j), 0<=W_j<M, 0<=L_j<Q_j.
For j, i=d-j, impose the exact gate
 L_j+R_k_j(H_i)=(Q_j-1)s_j.                        (G)
This allows three possibilities: both windows zero when s_j=0, digit complements when s_j=1, and both windows all nine when s_j=2. Zero-width windows work with R_0(0)=0. For s_j=1, the gate follows automatically from Q_j | u_j: the low sum plus 1 lies strictly between 0 and 2Q_j.

The partner gate at i implies H_j+R_k_i(L_i)=(Q_i-1)s_i, by the zero/complement/nine alternatives (padded reversal preserves complement). Expanding R_a(t_i) across the three windows and substituting both gates gives the exact identity
 u_j=Q_j v_j,
 v_j=W_j+R_m(W_i)+s_j-M s_i.                      (C)
Hence N+R(N)=sum v_j 10^(p_j+k_j). The new positions are symmetric with leading exponent D+K, and their gaps are not decreased. All window choices in different gates are independent; each gate involves a distinct low and high window (even when i=j).

The converse holds for strict no-growth contraction: if all Q_j divide u_j and |u_j/Q_j|<M for every j, then all gates hold. Indeed write L_j+R_k_j(H_i)+s_j=lambda_j Q_j, lambda_j in {0,1,2}. If s_j=1 then lambda_j=1. If s_j=0 but lambda_j=1, the two low-window operands cannot both be zero. Thus H_i+R_k_j(L_j)>=1, and the partner coefficient after division is at least M. If s_j=2 but lambda_j=1, the two operands cannot both be maximal, so H_i+R_k_j(L_j)<=2Q_j-3 and the partner after division is at most -3M+(2M-2)+2=-M. Both contradict strict contraction. For Q_j=1 the gate is automatic. The converse does not assert necessity when the new leading cap grows by one digit or a boundary coefficient equals +/-M.

For a forward recurrence, re-normalize v with fresh borrow bits and the actual new leading width a'. If that width is m+g, g=0 or 1, this is a genuine original width D+a+g. Require the new residues to fit 10^a', the new high residue to be canonical, the gaps to exceed a', and a genuine safety test at every original clock. The algebra alone does not imply those hypotheses persist.

## 3. Odd-degree lower-central monotonicity (global obstruction to unit resets)

For odd d=2h+1 and nonzero c_h, c_(h+1), the reflection contribution at h is q_h=R_a(t_(h+1))+e_(h+2)-P e_(h+1). If c_h>0 then e_(h+1)=0 (from its normalization), hence q_h>=0. Equality would force t_(h+1)=0 and e_(h+2)=0, making c_(h+1)=0. If c_h<0 then e_(h+1)=1 and q_h<=0. Equality would force t_(h+1)=P-1 and e_(h+2)=1, again making c_(h+1)=0. Therefore q_h has the same strict sign as c_h. The lower-central coefficient never changes sign in this nonzero sector, and |u_h|>=|c_h|+1 on every original clock. After reblocking, 10^k_h |v_h|>=|c_h|+1.

Suppose all caps a are uniformly bounded, both central coefficients remain nonzero, and every shift vector is nonnegative, monotone, and symmetric as above. An infinite trajectory must have infinitely many resets with k_h>=1. Otherwise, from the last such reset onward, the lower-central magnitude increases by at least one at every clock while remaining <=10^A for a fixed bound A, a contradiction. Symmetry and monotonicity give K=k_h+k_(h+1)>=2k_h, so infinitely many resets must gain at least two leading exponent digits. For even d the exact midpoint already forces K even. Thus single-digit-only rank-reset schemes cannot close a bounded-cap nonzero family in any fixed degree >=3. This is independent of the calendar and holds for arbitrarily spaced packets. It does not exclude multi-digit resets, changing degree, zero central packets, unbounded caps, or nonmonotone redistribution.

## 4. Explicit physical cubic multi-digit gain

a=6, d=3, p=(0,8,16,24), e=(0,0,1,1,0), t=(47612,999561,881999,843259). Signed c=(47612,-439,-118000,843260). Use k=(0,1,3,4), m=2, W=(12,56,81,84). The gates hold with s=(0,1,2,1); output v=(-40,-125,48,106), positions (0,9,19,28). The actual arithmetic is

843259998819999999956100047612 -> 1060000000479999999874999999960

Widths 30 -> 31; both endpoints nonpalindromic. The new normalized leading cap has three digits, not two (a real growth, not a relabelled clock). The new sign bits are (0,1,1,0,0) and hence the outer safety guard still holds. This is a concrete cubic reset with unequal increments and nonzero middle coefficients, not a self-renewing family.

## 5. Evidence and blocker

Python check.py tests literal whole-number decimal reversal, canonical width, coefficient update, palindrome equivalence, the central inequality, and crop lifts. Local run: PASS 1800 literal general transitions and 1800 gate lifts, plus the explicit cubic example. These are cross-checks of the algebra, not a proof of an infinite trajectory. Lean draft isolates algebraic monotonicity and the literal witness in the repository's original definitions; local environment has no Lean executable and cannot access a compiler. No checked Lean claim.

The outstanding construction is a genuinely closed variable-calendar forward orbit of the cap residues, with infinitely many multi-digit shifts and all-clock exact safety. A sequence of larger preloaded windows is not a finite seed. No schedule/automation was created or modified.
