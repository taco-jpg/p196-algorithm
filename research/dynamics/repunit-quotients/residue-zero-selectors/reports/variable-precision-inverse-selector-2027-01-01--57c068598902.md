# Quotient99 variable-precision inverse selector and second-layer obstruction

Status: PAPER PROOF / COMPUTED (Python); not Lean-verified. No decimal Lychrel seed or all-time closure is established. This is an exact whole-integer inverse construction, not a periodic cap search.

## 1. Exact canonical-width lift

Let K>0 have m decimal digits q_i, indexed little-endian and extended by zero outside 0<=i<m. Set W=m+2. Normalize N=99K=(100-1)K at padded width W:
```
b_0=0; b_(i+1)=[q_i+b_i>q_(i-2)]
d_i=q_(i-2)-q_i-b_i+10b_(i+1)       (0<=i<W)
b_W=0
B=sum_(i=1)^(W-1) b_i 10^(W-1-i).
```
The terminal borrow is zero because the nonnegative product fits W digits. Telescoping the reflected borrow terms and reflecting the shifted quotient terms gives
`rev_W(99K)=99(B-rev_m(K))`.
The actual width is w=W-e with e in {0,1}. Padding adds a trailing zero to the reversal when e=1. The exact original next quotient T satisfies
```
10^e T = B + X - rev_L(X),   X=10^e K,   L=m+e.
```
There is no external growth clock. The e=1 case occurs exactly for
`K < C_m=ceil(10^(m+1)/99)` among m-digit K; otherwise e=0. All divisions in the identity are exact. The physical palindrome test is T=2K.

## 2. Complete inverse selector for a fixed ledger

Given T,m,e and the binary borrow ledger b, let A=10^e T-B. Decode the unique antisymmetric signed digit tape a of length L with values in [-9,9] and value A, or reject. At L>=2, a_0 is congruent to A mod 10. The only candidates are r and r-10 for r=A mod 10 (omit -10 if r=0). Its interior has value
`(A-a_0(1-10^(L-1)))/10`
and absolute value <=10^(L-2)-1. At most one candidate meets this bound, because the candidates differ by ten and the two corresponding intervals are disjoint. Recurse at L-2; L=0 or 1 requires value zero. This is constructive decoding, consistent with the existing antisymmetric uniqueness theorem.

Now impose the following integer difference constraints on the unknown q_i, treating each out-of-range q_i as a single zero node:
* 0<=q_i<=9; q_(m-1)>=1.
* q_(i-e)-q_(L-1-i-e)=a_i for 0<=i<L.
* If b_(i+1)=1, q_(i-2)-q_i<=b_i-1; otherwise q_i-q_(i-2)<=-b_i.

These constraints are necessary and sufficient before the true-width test, by deterministic multiplication normalization and the reflected identity. Each inequality q_v-q_u<=c is a directed edge u->v of weight c. All nodes are mutually reachable with the zero node z using digit bounds. A negative cycle excludes feasibility. Otherwise shortest-path potentials dist(z,i) and -dist(i,z) give the simultaneous coordinatewise maximum and minimum feasible integer tapes, respectively: the triangle inequalities establish feasibility and every feasible tape lies between them. This handles arbitrary nonperiodic quotient words without enumeration of q.

For e=0 choose the maximum and test K>=C_m; for e=1 choose the minimum and test K<C_m. If this fails, no width-correct solution exists. If the selected tape is palindromic as a physical source (T=2K), branch over a single coordinate strictly below the maximum or strictly above the minimum, respectively, and repeat the preferred-extreme calculation. These m branches exhaust all other tapes because the original preferred tape is a componentwise extremum. Any valid alternative is nonpalindromic since only K=T/2 can be palindromic. Thus selection for fixed m,e,b is complete, including actual canonical width, carries, and safety, with polynomially many shortest-path runs. The binary ledger itself is not selected by this theorem.

## 3. A two-clock obstruction to either extremal genealogy

The exact fibre T=65,m=2,e=0,b=(0,1,1,0,0) consists of K=16,27,38,49. Its physical values are 1584,2673,3762,4851, all mapping to 6435. Both simultaneous extrema, K=16 and K=49, have NO actual reverse-add predecessor (even outside the quotient99 sector). Yet the interior K=38 has the safe predecessor K=30:
`2970 -> 3762 -> 6435`.
For 4851, a width-3 predecessor cannot produce a value above 1998. For a width-4 predecessor the outer pair sum is 1 or 11 from the units digit, while the thousands digit 4 and zero final carry require that sum plus a bit to equal 4: impossible. For 1584, a width-4 predecessor has outer sum >=4, incompatible with leading digit 1. A width-3 predecessor must have final carry 1; units 4 and hundreds 5 force outer sum 14 and both internal carries 1, giving center raw sum 17 from the tens digit 8, impossible since a true odd center contributes twice one digit. Shorter predecessors cannot reach either value. Thus choosing either extremum irreversibly discards the extending branch. This is an exact obstruction to a proposed greedy bounded-root selector, not to arbitrary inverse selection.

## 4. Exact second-layer constraints (varying physical reflection)

Keep the preceding fixed ledger and anti tape. Extend alpha_i=q_i-q_(m-e-1-i) by zero outside -e<=i<m; alpha_i=a_(i+e) on that interval. Let the physical predecessor of N=99K have width v=w-g, g in {0,1}, with addition carries c_0=0,c_v=g, each a bit. Its pair sums must be s_i=d_i+10c_(i+1)-c_i, 0<=i<v. For j=v-1-i put D_ij=b_j-b_i+10(b_(i+1)-b_(j+1)). Substituting the exact reflected quotient tape yields:
```
g=0: d_i-d_j = 2(q_(i-2)-q_i)+alpha_i-alpha_(i-2)+D_ij.
g=1: d_i-d_j = q_(i-2)+q_(i-1)-q_i-q_(i+1)
                  +alpha_(i+1)-alpha_(i-1)+D_ij.
```
Proof: in the first case q_(j-2)=q_i-alpha_i and q_j=q_(i-2)-alpha_(i-2); in the second q_(j-2)=q_(i+1)-alpha_(i+1) and q_j=q_(i-1)-alpha_(i-1). Subtract the two normalization equations. In both cases the exact mirror condition is d_i-d_j+10(c_(i+1)-c_(j+1))-c_i+c_j=0. Nongrowth is therefore another difference-equality system in q; growth is a difference system in adjacent sums u_i=q_i+q_(i-1), coupled to q. This is a genuine change in precision and reflection, not a padded or imposed clock.

To realize a previous physical integer, additionally require 0<=s_i<=18, s_0>=1, even s_center for odd v, and d_v=1 when g=1. These conditions and mirror symmetry suffice to choose actual predecessor digits: each pair has low digit in [max(0,s_i-9),min(9,s_i)] and complementary high digit, with outer upper bound tightened to s_0-1. For odd v the predecessor is automatically divisible by 99 since R_v(P)=P mod 99 and 2 is invertible. For even v, mod 9 is automatic; its mod-11 alternating digit sum ranges over a step-2 integer interval obtained by summing the pair intervals (-1)^i(2p_i-s_i). Require an available multiple of 11. To force a safe predecessor, require an unequal pair by splitting that pair's low interval below or above s_i/2; test the interval again. No false center or overflow can pass these tests. The joint multi-clock selector still needs to retain all compatible non-extremal quotient branches and choose the unknown ledgers.

## 5. Exact bounded-root obligation

A sufficient target is an unbounded set C of positive quotients and constant M such that every T in C with T>M has some K in C, K<T, whose genuine original step is T and whose physical source is nonpalindromic. Descending the chosen predecessors reaches K<=M. Since each physical step satisfies N+R(N)<11N, unbounded endpoints require arbitrarily long safe paths from the finite root set. Determinism and the finite pigeonhole principle then give a finite positive root with all-time avoidance. This is a sufficient existence criterion; the missing input is an actual C and selector satisfying it. Neither the fixed-ledger algorithm nor the two-layer equations assert that C exists.

## Reproduction scope

Independent Python exact-integer checks performed on 2027-01-01:
* 5,000 actual quotient99 steps for the width and reflected-ledger identity.
* 6,672 exhaustive fixed-ledger queries (m=1,2, both padding cases, all binary ledgers with zero endpoints, T=1..2*10^m-1, with/without source safety).
* 1,486 observed fibres, including one case where a palindromic preferred extreme had to be excluded.
* 5,000 actual two-clock paths for both second-layer identities: 3,316 nongrowth and 1,684 growth, including 170 short middle-width cases.
* Literal fibre and non-extremal two-step counterexample above.

The exhaustive query scope is finite testing of an independently derived arbitrary-width algorithm, not a proposed bound on the orbit. Lean 4.19.0 was not installed in the execution environment. No compilation, official checker, imported axiom audit, accepted registry change or existence result is claimed. Further work: construct an unbounded C with joint ledger selection or a different actual finite-seed invariant; do not increase a stationary cap grid.

## 6. Two-ledger rigidity: unique middle quotient, both actual width cases

The second-layer identities in section 4 imply an exact stronger selector. Fix T,m,e,b and the preceding physical addition ledger c, including its actual growth bit g. Let E_i denote all the known terms of the mirror condition, excluding the displayed q differences. The unknown middle quotient K is unique if it exists.

* Nongrowth: 2(q_(i-2)-q_i)+E_i=0, so q_i=q_(i-2)+E_i/2, starting with q_(-2)=q_(-1)=0. All m digits are determined; nonintegral or out-of-range digits reject.
* Growth: q_(i+1)=q_(i-2)+q_(i-1)-q_i+E_i. Start with zero negative indices and a free q_0=x. Two solutions with initial difference t have difference h_i=(-1)^i(floor(i/2)+1)t, by the homogeneous recurrence (verify the even and odd cases). The equations are available through i=m-1 since v=m+1-e>=m. Therefore the zero-extended boundary q_m=0 determines x uniquely: if f_m is the recurrence value for x=0, solve x=-f_m/[(-1)^m(floor(m/2)+1)], rejecting nonintegrality. The coefficient is nonzero for every m>=1. This uses the actual upper quotient boundary, not an artificially fixed cap.

Replay the resulting q against the full borrow ledger, true width, target, and all physical predecessor pair sums and center/overflow constraints; then apply the pair-interval sector/safety checks in section 4. The reconstruction is linear in digit recurrences once the anti tape and ledgers are fixed, apart from exact integer arithmetic. It chooses the nonextremal K=38 in section 3 from c=(0,0,1,1,0), without enumerating its fibre.

Python reconstruction was checked independently on 5,000 genuine two-clock paths (3,316 nongrowth, 1,684 growth), recovering the exact middle quotient in all cases. This is not a global selector for the unknown ledgers, nor proof of bounded roots. The latter remains the essential existence obligation. Source: variable_precision_inverse_selector.py. Lean verification unavailable.
