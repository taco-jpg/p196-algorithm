# Chronological rank, inverse port normal forms, and a critical-calendar obstruction

2026-12-31. Analytic checkpoint; **not** a decimal Lychrel existence proof. Original reverse-and-add is unchanged. No Lean kernel verification is claimed. This note concerns the true folded raw domain used by the five-ancestor port-cover checkpoint (source 24515c6f02c7f85bf5229ebae1ba3cac2fbdb9c0), rather than a relaxed infinite tape.

## 1. Exact folded semantics

Write the decimal width as L, the ordinary folded raw pair sums as Q=(q_0,...,q_{m-1}), m=floor(L/2), and the center c as absent for even L or an even integer in [0,18] for odd L. Every ordinary q_i belongs to [0,18], with q_0>0 when m>0. Each such row is realizable by actual digits: split each q_i into two digits and choose the leading digit positive; the center digit is c/2. Every realization has the same next integer. The digit-sum residue is sum(Q)+c/2 (omit absent c), and doubles modulo 9 each true clock. Thus a predecessor of a residue-zero row is residue zero.

The low and high carries at a cut are l_i and h_i. Start l_0=0, let g=h_0, and use
l_{i+1}=floor((q_i+l_i)/10), h_i=floor((q_i+h_{i+1})/10).
At the true center require h_m=l_m (even L), or h_m=floor((c+l_m)/10) (odd L).
Write r_i=q_i+l_i-10*l_{i+1}, d_i=q_i+h_{i+1}-10*h_i.
If g=0 (F), the next ordinary q'_i=r_i+d_i; an odd center becomes 2*((c+l_m) mod 10).
If g=1 (G), set d_{-1}=1, and q'_i=r_i+d_{i-1}. An even source ends in an odd target center 2*d_{m-1}; an odd source ends with one extra pair ((c+l_m) mod 10)+d_{m-1} and no center. These formulas follow by ordinary addition with the actual extra leading digit 1 on G. The initial one-digit case can be treated directly.

## 2. A strictly increasing integer rank

For L>=2 put p(q)=floor(log_2 q), R(Q,c)=4L+p(q_0). If L=1 use q_0=c (positive). For an ordinary head the carry b=h_1 is 0 or 1. Exact head update:
- F: q_0+b<=9, q'_0=2q_0+b, L'=L. Hence p(q'_0)=p(q_0)+1.
- G: q_0+b>=10, q'_0=1+(q_0 mod 10), L'=L+1. For q_0=9 the logarithmic potential does not decrease; for q_0=10,...,15 it decreases by at most 3; for q_0=16,...,18 by at most 2. The decrease equals 3 only for q_0=10.

For L=1, F directly doubles the center coefficient; G produces head 1+(c mod 10). Thus R increases by at least 1 at EVERY true clock, with equality exactly on F or G at head 10. For any t-step history x->T^t(x),
R(x)<=R(T^t(x))-t, and 4(L_t-L_0)>=t-4.
In particular width tends to infinity.

Let D be the forward-invariant admissible residue-zero domain, I_t=T^t(D). Assuming D nonempty, every I_t is nonempty and I_{t+1} is a subset of I_t. Each inclusion is strict: take a row of minimal R in I_t; if it belonged to I_{t+1}, it would have a predecessor in I_t with smaller R. Also the intersection of all I_t on finite rows is empty by the rank bound. This does NOT contradict five-ancestor invariance and does NOT imply that the bad basin exhausts D. It rules out globally stabilizing the exact image chain, and distinguishes an all-depth characterization from a purported nonempty finite-row limit.

## 3. Exact inverse F normal form (four ports, one exceptional letter)

Fix an output coefficient y=q'_i and incoming physical state (a,s)=(l_i,h_i). The outgoing state is (u,b)=(l_{i+1},h_{i+1}).

If y=2d, parity forces the two normalized digits equal: their difference is in {-9,-1,0,1,9}. Therefore a=b, u=s, q=d+10s-a. The unique inverse edge is
(a,s) -> (s,a), q=d+10s-a,
provided 0<=q<=18.

If y=2d+1, the normalized digits normally differ by one. This gives q=d+10s, and
(a,s) -> (s,1-a), q=d+10s.
This edge is always in range for 0<=d<=8. The only alternative is the wraparound pair 9,0 when y=9: q=9, opposite incoming carries, and (a,s)->(a,s) when a!=s. No other edges exist.

Thus for inverse F the even letters act by the swap S(a,s)=(s,a), the odd letters by the quarter-turn J(a,s)=(s,1-a), and only y=9 allows an extra identity edge. S^2=J^4=1 and SJS=J^{-1}; ignoring the endpoint exclusions this is a dihedral action. At y=0 or 18 reject an out-of-range q. The head must start at (0,0) and have q_0>0. Even terminal: l_m=h_m. Odd terminal with target center c': the only possible source center is c=c'/2+10h_m-l_m, which must be even and in [0,18]. This enforces the actual center, not an unconstrained port. In particular a 9-free target has at most one F predecessor, including its center. This is an exact all-width inverse rule, not a carry relaxation.

## 4. Exact inverse G normal form (alternating prefix, four ports)

For G let x_i=d_{i-1}-h_i-10l_i and rho_i=x_i mod 11 in [0,10]. Initial rho_0=0 because d_{-1}=1, h_0=1, l_0=0. Subtract the two carry equations to obtain the exact identity
x_{i+1}+x_i=q'_i-11(l_i+h_i).
Consequently rho_{i+1}=(q'_i-rho_i) mod 11. The residue sequence is completely determined by the target prefix. For each cut state (a,s)=(l_i,h_i), the previous high digit is the unique representative
d_{i-1}=(rho_i+s-a) mod 11
in [0,9]; representative 10 is inadmissible.

For a candidate next state (u,b), compute d_i=(rho_{i+1}+b-u) mod 11 and q=q'_i-d_{i-1}-a+10u. Accept exactly when d_i<=9, 0<=q'_i-d_{i-1}<=9, 0<=q<=18, and q+b=d_i+10s. Require positive head q_0 and start (0,1). These are necessary and sufficient by the original low/high carry equations; the last integer equality cannot be replaced by a congruence alone.

True terminal:
- Odd target (even source): consume its m ordinary target coefficients; require l_m=h_m and target center c'=2*d_{m-1}.
- Even target (odd source): consume all but its final ordinary coefficient y. The source center is c=y-d_{m-1}-l_m+10h_m; require c even in [0,18] and y-d_{m-1} in [0,9].
Handle one-digit source directly. No width padding or fictitious terminal is permitted.

For a given target the varying previous high digit is eliminated as a free search variable: only four physical cut states remain, controlled by the known alternating prefix residues. This is an algebraic normal form of the exact growth inverse, not a claim of a new all-depth closed language.

Together sections 2-4 give an exact recursive arbitrary-depth ancestry test: apply the two inverse relations with true terminals, discarding ranks below the minimum allowed rank. Every inverse path is realizable by actual integers, because the next integer depends only on the folded row and every accepted row has a digit realization. No arbitrary-depth nonempty finite-row intersection is possible.

## 5. Bounded-root construction at the critical rate

Define slack of a clock as R(next)-R(now)-1, a nonnegative integer. Suppose there exist arbitrarily long genuine safe t-clock histories with R(target)-t<=C for one fixed C. Here safe means the integer outputs are nonpalindromic at every clock. Then R(root)<=C, so there are finitely many possible positive integer roots (width bounded), and one root has arbitrarily long safe histories. Determinism implies its entire forward orbit after its first step is nonpalindromic. Taking that first output as seed also avoids any ambiguity about whether the initial number itself must be nonpalindromic. This is an unconditional implication, NOT a demonstration of its premise.

More specifically bounded total slack on an infinite path forces only finitely many positive-slack clocks. The only G equality edge is 10->1; F strictly increases the head. The only cycle in the equality-edge graph is
1 -> 2 -> 5 -> 10 -> 1
with calendar F,F,F,G and required high carries 0,1,0,* respectively. Hence bounded rank surplus is equivalent to an eventual critical calendar. An actual centered, all-time nonpalindromic realization of this calendar would settle existence; prefix feasibility alone does not.

## 6. A concrete safe critical subcalendar is impossible

For a full critical macro starting at head 1, let z=q_1. The exact possible second-column macro transitions, allowing the as-yet-unknown high carry after column 1, are:
4 -> {10}
5 -> {1,2,3,4,5,6,7,8}
6 -> {0,1,2,3,4,5,6,7,9}
7 -> {8,9,10}
all other z -> empty.
For an infinite critical calendar, every phase-1 macro start therefore has z in {5,6}. The four possible recurrent second-column traces (inclusive of the next macro start) are
5,11,2,4,5
5,11,2,5,6
6,13,6,13,5
6,13,7,14,6.

The cross-only traces 5->6 and 6->5 alternate. If they existed indefinitely, every row would have an odd ordinary folded coefficient: at phase A the head is 1; at B the second coefficient is 11 or 13; at C the head is 5; at D the second coefficient is 5 or 13. A palindromic integer has every folded pair sum even, so this would be a genuine safety witness, not merely a head calendar.

However exact fourth-column constraints disprove that subcalendar. For four ordinary columns (true width >=8) impose the eight phases
H=(1,2,5,10,1,2,5,10), X=(5,11,2,5,6,13,6,13).
At each clock choose the actual unknown high carry b after the represented prefix, recompute both carry directions, and output the represented prefix using section 1. This is an overapproximation of actual centered histories, so an impossibility here is rigorous.

The third-column 8-clock macro relation, unrestricted at its end, is:
9 -> {3,4,9,10,11,12}
12 -> {3,4,9,10,11,12}
13 -> {3,4,5,6,7,8,9,10,11,12}
14 -> {3,4,5,6,7,8,9,10,11,12}
all other start values -> empty.
Any internal macro boundary in a repeated history has third coefficient in {9,12}. For macros joining such boundaries, the possible third coefficients in each phase are
({9,12},{4,9},{9},{9},{14},{8},{17,18},{14,17}).
Now include fourth coefficient d. The entire fourth-column macro relation joining internal boundaries, written as (third,fourth), is
(9,12) -> (12,8)
(12,2) -> (12,8)
and nothing else. In particular there is no second macro out of (12,8). Four consecutive 8-clock cross macros at widths >=8 are impossible, since the two interior macros would have to compose. This is independent of the true terminal and rules out indefinite alternating 5/6 safety. It does not rule out critical calendars with diagonal transitions or a different growth rate.

Exact finite-table verifier (no orbit survival or SAT):
```python
from itertools import product
def step(Q,b):
    n=len(Q); l=[0]*(n+1); h=[0]*(n+1); h[n]=b
    for i,q in enumerate(Q): l[i+1]=(q+l[i])//10
    for i in range(n-1,-1,-1): h[i]=(Q[i]+h[i+1])//10
    g=h[0]
    return tuple((q+l[i])%10 + (
        (1 if i==0 else (Q[i-1]+h[i])%10) if g
        else (q+h[i+1])%10) for i,q in enumerate(Q))
def macro(S,H,X=None,Z=None):
    for i in range(len(H)):
        j=(i+1)%len(H)
        S={v for Q in S for b in (0,1)
           if (v:=step(Q,b))[0]==H[j]
           and (X is None or v[1]==X[j])
           and (Z is None or v[2] in Z[j])}
    return S
h=(1,2,5,10)
M={z:sorted(v[1] for v in macro({(1,z)},h)) for z in range(19)}
assert {z:v for z,v in M.items() if v}=={
    4:[10],5:list(range(1,9)),6:list(range(8))+[9],7:[8,9,10]}
H=h+h; X=(5,11,2,5,6,13,6,13)
M={z:sorted(v[2] for v in macro({(1,5,z)},H,X)) for z in range(19)}
assert {z:v for z,v in M.items() if v}=={
    9:[3,4,9,10,11,12],12:[3,4,9,10,11,12],
    13:[3,4,5,6,7,8,9,10,11,12],14:[3,4,5,6,7,8,9,10,11,12]}
Z=({9,12},{4,9},{9},{9},{14},{8},{17,18},{14,17})
# Every 3-column trace joining {9,12} uses only the listed phase sets.
paths=[((1,5,z),[z]) for z in Z[0]]
for i in range(8):
    j=(i+1)%8
    paths=[(v,P+[v[2]]) for Q,P in paths for b in (0,1)
           if (v:=step(Q,b))[:2]==(H[j],X[j])]
paths=[P for Q,P in paths if Q[2] in Z[0]]
assert tuple({P[i] for P in paths} for i in range(8))==Z
M={(z,d):sorted(v[2:] for v in macro({(1,5,z,d)},H,X,Z))
   for z in Z[0] for d in range(19)}
assert {u:v for u,v in M.items() if v}=={
    (9,12):[(12,8)],(12,2):[(12,8)]}
print("exact critical cross obstruction")
```

The rank and local inverse rules were independently checked by exhaustive enumeration over the finite port/letter alphabet. These checks validate the local algebra, not an infinite orbit. The critical cross obstruction follows by composing the explicit finite tables above. No kernel-checked theorem or finite Lychrel seed is asserted.

## 7. Remaining constructive target

The global image chain has no finite-row limit; its exact exclusions remain useful at finite chronological age. The new rank gives a precise bounded-root target and eliminates pure cross-only critical safety. Next useful direction is an actual full-centered safe critical calendar with diagonal 5->5 or 6->6 transitions and nonpalindromic witnesses deeper in the row, or a different rank adapted to a faster genuinely realizable calendar. Neither has been constructed here. No all-time safety or existence claim is warranted.
